"""Replay the Rzk 0.11.4 diagnostic regressions using only the standard library."""

import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(directory, file, expected, exit_code=0, mode=None):
    command = ["rzk", "typecheck", "--json"]
    if mode:
        command.append(f"--rstt-safe={mode}")
    if file:
        command.append(file)
    result = subprocess.run(command, cwd=directory, capture_output=True, text=True)
    try:
        actual = json.loads(result.stdout)
    except json.JSONDecodeError:
        raise SystemExit(f"{command}: expected Rzk JSON\n{result.stderr[-1000:]}") from None

    def matches(spec, diagnostic):
        location = diagnostic["location"]
        return (diagnostic["code"] == spec["code"]
                and location["line"] == spec["line"]
                and (directory / location["file"]).resolve() == directory / spec.get("file", file)
                and spec.get("contains", "") in diagnostic["message"])

    if (result.returncode != exit_code or len(actual) != len(expected)
            or not all(map(matches, expected, actual))):
        raise SystemExit(f"{command}: expected exit {exit_code}, {expected}\n"
                         f"got exit {result.returncode}, {actual}")
    print(f"PASS {file or 'project'} ({mode or 'default'})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", action="store_true",
                        help="also check the full project and its four upstream warnings")
    args = parser.parse_args()
    version = subprocess.check_output(["rzk", "version"], text=True).strip()
    if version != "0.11.4":
        raise SystemExit(f"expected Rzk 0.11.4, found {version}")

    for name in ("meta-prefix", "tope-domain"):
        directory = HERE / name
        for case in json.loads((directory / "cases.json").read_text(encoding="utf-8")):
            check(directory, case["file"], case["diagnostics"], case["exit"], case.get("mode"))
    if args.project:
        check(ROOT, None, [
            {"code": "TopeFamilyDomainWarning", "line": line,
             "file": f"dependencies/sHoTT/src/simplicial-hott/{module}.rzk.md"}
            for module, lines in [("02-simplicial-type-theory", (70, 74)),
                                  ("07-discrete", (410, 420))]
            for line in lines
        ])


if __name__ == "__main__":
    main()
