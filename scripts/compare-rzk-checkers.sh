#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 5 ]]; then
  echo "Usage: $0 RELEASE_RZK POSTFIX_RZK FORMALIZATIONS SHOTT OUTPUT_DIR" >&2
  exit 2
fi

release=$(realpath "$1")
postfix=$(realpath "$2")
formalizations=$(realpath "$3")
shott=$(realpath "$4")
output=$(realpath -m "$5")
postfix_loader=$(printenv RZK_POSTFIX_LOADER || true)
postfix_libraries=$(printenv RZK_POSTFIX_LIBRARY_PATH || true)
upstream_source=$(printenv RZK_POSTFIX_SOURCE || true)
rstt_mode=$(printenv RZK_COMPARISON_RSTT_MODE || true)
plain_limit=$(printenv RZK_COMPARISON_PLAIN_LIMIT_SECONDS || true)

release_revision=fbd8b2676c1aeabdad4ec3fc4df8b0948218584a
postfix_revision=575d5954fec92e539f05511b2c7c1c9c3bc1ddf1
formalizations_revision=d171b847b3e968dcc04bd3b42903b78b03f4ca1d
dependency_revision=f3176d918c293faa42efbdda729963aba05bbf7e
shott_revision=76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae

fail() {
  echo "$*" >&2
  exit 2
}

require_pin() {
  local checkout=$1 revision=$2
  local actual top
  actual=$(git -C "$checkout" rev-parse HEAD)
  top=$(git -C "$checkout" rev-parse --show-toplevel)
  [[ $(realpath "$top") == $(realpath "$checkout") ]] ||
    fail "Expected a checkout root at $checkout, got $top"
  [[ $actual == "$revision" ]] ||
    fail "Expected $revision at $checkout, got $actual"
  [[ -z $(GIT_OPTIONAL_LOCKS=0 git -C "$checkout" status --porcelain --untracked-files=all) ]] ||
    fail "Expected a clean checkout at $checkout"
}

[[ -x $release && -x $postfix ]] || fail "Both Rzk binaries must be executable"
if [[ -n $postfix_loader || -n $postfix_libraries ]]; then
  [[ -x $postfix_loader && -d $postfix_libraries ]] ||
    fail "Supply both the optional postfix loader and library path"
  postfix_loader=$(realpath "$postfix_loader")
  postfix_libraries=$(realpath "$postfix_libraries")
fi
case "$rstt_mode" in
  ""|warn|error) ;;
  *) fail "Additional RSTT mode must be warn or error" ;;
esac
if [[ -n $plain_limit ]]; then
  [[ $plain_limit =~ ^[1-9][0-9]*$ ]] || fail "Plain check limit must be a positive whole number of seconds"
  command -v timeout >/dev/null || fail "A plain check limit requires GNU timeout"
fi
require_pin "$formalizations" "$formalizations_revision"
require_pin "$formalizations/dependencies/sHoTT" "$dependency_revision"
require_pin "$shott" "$shott_revision"
if [[ -n $upstream_source ]]; then
  upstream_source=$(realpath "$upstream_source")
  require_pin "$upstream_source" "$postfix_revision"
fi
for input in "$formalizations" "$shott" "$upstream_source"; do
  [[ -z $input || ( $output != "$input" && $output != "$input/"* ) ]] ||
    fail "The output directory must be outside the read-only inputs"
done
[[ ! -e $output ]] || fail "Choose a new output directory: $output"
mkdir -p "$output"

run_checker() {
  local checker=$1 limit=$2
  shift 2
  local -a command
  if [[ $checker == release ]]; then
    command=("$release")
  elif [[ -n $postfix_loader ]]; then
    command=("$postfix_loader" --library-path "$postfix_libraries" "$postfix")
  else
    command=("$postfix")
  fi
  if [[ -n $limit ]]; then
    command=(timeout --signal=TERM --kill-after=10s "${limit}s" "${command[@]}")
  fi
  "${command[@]}" "$@"
}

capture() {
  local checker=$1 checkout=$2 destination=$3 limit=$4
  shift 4
  local status started
  started=$SECONDS
  if (cd "$checkout" && run_checker "$checker" "$limit" "$@") > "$destination.stdout" 2> "$destination.stderr"; then
    status=0
  else
    status=$?
  fi
  printf '%s\n' "$status" > "$destination.exit"
  printf '%s\n' "$((SECONDS - started))" > "$destination.seconds"
}

compare() {
  local checker=$1 corpus=$2 checkout=$3
  local destination="$output/$checker-$corpus"
  local status
  capture "$checker" "$checkout" "$destination.plain" "$plain_limit" typecheck
  status=$(< "$destination.plain.exit")
  if [[ -n $plain_limit && ( $status == 124 || $status == 137 ) ]]; then
    return
  fi
  capture "$checker" "$checkout" "$destination.json" "" typecheck --json
  if [[ -n $rstt_mode ]]; then
    capture "$checker" "$checkout" "$destination.rstt-$rstt_mode" "" typecheck --rstt-safe="$rstt_mode" --json
  fi
}

{
  printf 'expected_release_source\t%s\nexpected_postfix_source\t%s\n' "$release_revision" "$postfix_revision"
  printf 'formalizations_revision\t%s\ndependency_revision\t%s\nshott_revision\t%s\n' \
    "$formalizations_revision" "$dependency_revision" "$shott_revision"
  printf 'formalizations_checkout\t%s\nshott_checkout\t%s\n' "$formalizations" "$shott"
  printf 'postfix_loader\t%s\npostfix_library_path\t%s\n' "$postfix_loader" "$postfix_libraries"
  printf 'release_version\t%s\npostfix_version\t%s\n' \
    "$(run_checker release "" version)" "$(run_checker postfix "" version)"
  printf 'plain_flags\ttypecheck\njson_flags\ttypecheck --json\nrstt_mode\t%s\n' "$rstt_mode"
  printf 'plain_limit_seconds\t%s\n' "$plain_limit"
  uname -srm
  sha256sum "$release" "$postfix"
} > "$output/metadata.txt"
run_checker release "" version --json > "$output/release-version.json"
run_checker postfix "" version --json > "$output/postfix-version.json"

compare release formalizations "$formalizations" &
release_formalizations_pid=$!
compare release shott "$shott" &
release_shott_pid=$!
compare postfix formalizations "$formalizations" &
postfix_formalizations_pid=$!
compare postfix shott "$shott" &
postfix_shott_pid=$!
wait "$release_formalizations_pid"
wait "$release_shott_pid"
wait "$postfix_formalizations_pid"
wait "$postfix_shott_pid"

if [[ -n $upstream_source ]]; then
  mkdir "$output/controls"
  for name in ill-variance-all-equal ill-modal-sharp-disjunction-coverage; do
    path="rzk/test/typecheck/cases/$name.rzk"
    git -C "$upstream_source" show "$postfix_revision:$path" > "$output/controls/$name.rzk"
    for checker in release postfix; do
      capture "$checker" "$output/controls" "$output/controls/$checker-$name" "" typecheck --json "$name.rzk"
    done
  done
fi

python3 - "$output" <<'PY'
import json
from pathlib import Path
import sys

output = Path(sys.argv[1])


def diagnostics(path):
    try:
        data = json.loads(path.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return None
    return data if isinstance(data, list) else None


matrix = {}
for checker in ("release", "postfix"):
    for corpus in ("formalizations", "shott"):
        key = f"{checker}-{corpus}"
        diag = diagnostics(output / f"{key}.json.stdout")
        trace = (output / f"{key}.plain.stderr").read_text().splitlines()
        stdout = (output / f"{key}.plain.stdout").read_text().splitlines()
        plain = int((output / f"{key}.plain.exit").read_text())
        duration = int((output / f"{key}.plain.seconds").read_text())
        json_exit = output / f"{key}.json.exit"
        structured = int(json_exit.read_text()) if json_exit.exists() else None
        errors = [entry for entry in diag or [] if entry["severity"] == "error"]
        notices = [line for line in trace if line.startswith("Warning: ")]
        matrix[key] = {
            "plain_exit": plain,
            "plain_elapsed_seconds": duration,
            "json_exit": structured,
            "modules_entered": [line.removeprefix("Checking module from ") for line in trace
                                if line.startswith("Checking module from ")],
            "diagnostics_available": diag is not None,
            "first_structured_error": errors[0] if errors else None,
            "structured_errors": errors,
            "structured_warnings": [entry for entry in diag or [] if entry["severity"] == "warning"],
            "plain_stderr_warnings": notices,
            "plain_stdout_warnings": [line for line in stdout if line.startswith("Warning: ")],
        }
        record = matrix[key]
        summary = (f"{len(errors)} structured errors, {len(record['structured_warnings'])} structured warnings"
                   if diag is not None else "structured diagnostics unavailable")
        print(f"{key}: exit {plain}, entered {len(record['modules_entered'])} modules, "
              f"{len(notices)} plain stderr warnings, {summary}")

controls = {}
for status in sorted((output / "controls").glob("*.exit")):
    name = status.stem
    controls[name] = {"exit": int(status.read_text()),
                      "diagnostics": diagnostics(status.with_suffix(".stdout"))}

(output / "comparison.json").write_text(json.dumps({"matrix": matrix, "controls": controls},
                                                      ensure_ascii=False, indent=2) + "\n")
PY
