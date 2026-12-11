# Compare the two pinned Rzk checkers

Run the comparison from a checkout containing the script. Its two corpus inputs are clean, read-only checkouts at the pinned revisions. The output directory must be new and outside the inputs. The command stores the plain and JSON outputs and exit states for each checker and corpus. Use the `.plain` files for the default `rzk typecheck` results. The `.json` files repeat the check with structured diagnostics and enable holes in the pinned CLI. The module trace records entry into each module. The plain exit status determines whether the check reached the end. An optional `RZK_COMPARISON_RSTT_MODE=warn` or `error` writes additional diagnostics to separate files.

```sh
RZK_POSTFIX_SOURCE=/path/to/rzk-at-575d5954 \
  scripts/compare-rzk-checkers.sh /path/to/release/rzk /path/to/postfix/rzk \
    /path/to/rzk-formalizations /path/to/rzk-shott /tmp/rzk-comparison
```

The optional upstream input enables the two upstream negative controls. The script takes their exact Git blobs. For a postfix binary built against a newer glibc, use `RZK_POSTFIX_LOADER` and `RZK_POSTFIX_LIBRARY_PATH` to supply a matching user-space loader and extracted libraries.

Set `RZK_COMPARISON_PLAIN_LIMIT_SECONDS=1800` to reproduce the comparison window. GNU timeout wraps the same plain checker command. A limited check records its partial output and skips additional diagnostic passes for that cell. GNU timeout normally records exit `124` at the limit. The recorded runs used an external supervisor to send TERM, recorded as exit `143`.

## Provenance

| Input | Full revision |
| --- | --- |
| Rzk release v0.11.4 | `fbd8b2676c1aeabdad4ec3fc4df8b0948218584a` |
| Rzk after the conversion and modal fixes | `575d5954fec92e539f05511b2c7c1c9c3bc1ddf1` |
| rzk-formalizations | `d171b847b3e968dcc04bd3b42903b78b03f4ca1d` |
| Its upstream sHoTT submodule | `f3176d918c293faa42efbdda729963aba05bbf7e` |
| The separate organizational rzk-shott checkout | `76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae` |

The recorded run used the upstream Linux x86-64 release binary with SHA-256 `bf1462d69945e8ad6062422692d472fed590397ff671b55a8fe743769056a2a3`. The release workflow builds through Stack with `--pedantic` and `--force-dirty` and copies the executable found by `stack exec -- which rzk`. [Release](https://github.com/rzk-lang/rzk/releases/tag/v0.11.4) · [Release workflow at the pin](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/.github/workflows/release.yml)

The postfix binary has SHA-256 `abfedcca60bb534fa4302b95ceb896a1335023c4f24d5ad874b2220a7d87c0d1`. It came from artifact 15310087042 of Ubuntu x86-64 job 141340181925. The Linux job at the requested merge was canceled. The successful job ran at head `3e8ac4d98e4e17e7d355c09978a5ce1e7180de51` and checked out PR merge `30cfdb17ecf0988c5eedab52e2e0af681e499998`. Both commits have the requested Git tree `ccc2e1ed019fbdae969fc6258c8d27ffa9b4d84f`. The retained `version --json` stamp is `ecaf55060c5b2c93cd18fa5b867c6e1970e6c7dc-dirty`. That commit also has the requested tree. The job log shows a restored Stack cache and dirty generated files `hie.yaml` and `rzk/rzk.cabal`. It ran `stack build --test --fast --pedantic` and archived the executable found by `stack exec -- which rzk`. The Cloud Linux run invoked that binary with the loader and libraries extracted from Debian libc6 2.43-9. [CI job](https://github.com/rzk-lang/rzk/actions/runs/46260924252/job/141340181925) · [Build workflow](https://github.com/rzk-lang/rzk/blob/3e8ac4d98e4e17e7d355c09978a5ce1e7180de51/.github/workflows/ghc.yml#L28-L83)
## Matched optimized builds

The release workflow disables `--fast` for a release build. The CI artifact above used `--fast`. Build the supplied source revisions with the same optimized Stack command for comparison. This recorded run used Stack 3.11.1, GHC 9.10.3, the pinned `lts-24.34` snapshot, and the default `+lsp` flag on Debian 13, Linux 6.18.64 x86-64 with host glibc 2.41. The optimized executables ran directly on the host. [Release build options](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/.github/workflows/release.yml#L59-L68)

```sh
stack --no-terminal --jobs 2 --local-bin-path /path/to/output/bin \
  build --pedantic --force-dirty --copy-bins
```

| Optimized source | Executable SHA-256 |
| --- | --- |
| Release `fbd8b2676c1aeabdad4ec3fc4df8b0948218584a`, rebuilt with one Stack job | `da8571642141344c768d32e25a6df7f0854a3d521b7fe12ea7d3c932ab56a166` |
| [Intermediate `0fb6ad33a45d2e155fe06f6f9a6d148267f8ed72`](https://github.com/rzk-lang/rzk/commit/0fb6ad33a45d2e155fe06f6f9a6d148267f8ed72) | `c264b65c0553ea43e6d039b32b3e3169afcf8d51c276a598fd6995efd305fe37` |
| Postfix `575d5954fec92e539f05511b2c7c1c9c3bc1ddf1` | `69b8db1e5859803b5825396301626a3c02adc0147dc99d82dd477f692bb04456` |

The locally built postfix executable reports the expected commit with a `-dirty` stamp. The tracked build changes were a generated hpack version comment and reordering within two pairs of listed fixture filenames. The release and intermediate executables report their exact commits.

The local release build passed the entire formalizations corpus in 60 seconds with stdout and stderr identical to the published release's plain run. The plain release comparison took 102 seconds on formalizations and 23 seconds on the separate Shott corpus. The optimized postfix Shott run took 153 seconds while other checks were running. Its ordered module trace, warnings and final output were byte-identical to the release (33 modules, three strict-only meta-prefix warnings and three tope-domain warnings, with 108 unstructured shadow notices). The timings describe these runs with concurrent checks.

## Default check results

| Corpus | Release v0.11.4 | Optimized postfix |
| --- | --- | --- |
| rzk-formalizations with the pinned vendored sHoTT | Exit 0, all 243 modules, 102 seconds | Stopped at 1,800 seconds while checking module 115. An independent run stopped at the same definition after 1,801 seconds. |
| Separate rzk-shott, including the seven triangulated files | Exit 0, all 33 modules, 23 seconds | Exit 0, all 33 modules, 153 seconds. The independent run completed in 166 seconds. |

Release formalizations emits six `MetaPrefixWarning` diagnostics (#547) and four `TopeFamilyDomainWarning` diagnostics (#548), with 87 shadow notices on stderr. The two optimized postfix formalizations runs share the release trace through entry into the same declaration, with 75 shadow notices at that point. No checker error had been emitted at the cutoff. Acceptance and final warning counts beyond that point remain undetermined. Both unoptimized CI-artifact trials stopped at the same definition after an hour. These are default results with no additional RSTT settings. [Meta-prefix warnings](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/547) · [Tope family warnings](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/548)

The release accepts both upstream controls. Optimized postfix rejects all-equal with `TypeErrorUnifyTerms` at 6:6 and sharp disjunction coverage with `TypeErrorTopeNotSatisfied` at 6:13. The intermediate revision rejects all-equal at 6:6 and accepts sharp disjunction coverage. These outcomes confirm that the comparison exercises both fixes. The optimized intermediate also remained at module 115 and the same proof after 20 minutes. The matched release finished all 243 files in one minute under the same build options, placing the slowdown by the invariant-comparison merge. [Invariant comparison fix](https://github.com/rzk-lang/rzk/pull/377) · [Modal and sharp coverage fix](https://github.com/rzk-lang/rzk/pull/378)

## Isolate the lifted-diagonal check

Use the matched release trace to supply the exact module prefix through `85-inner-horn-fillers-from-lifted-diagonals.rzk.md`. This retains its full proof and all preceding declarations, with the vendored sHoTT modules in their original order. Run from the pinned formalizations checkout.

```bash
mapfile -t files < <(awk '/^Checking module from / {
  sub(/^Checking module from /, "")
  print
  if ($0 ~ /\/85-inner-horn-fillers-from-lifted-diagonals\.rzk\.md$/) exit
}' /path/to/release-formalizations.plain.stderr)
test "${#files[@]}" -eq 114 || exit 2
/path/to/rzk typecheck "${files[@]}"
```

The expensive declaration in that prefix is `is-contr-inner-horn-fillers-from-lifted-diagonals`. The next expensive declaration in the full corpus is `is-contr-inner-horn-fillers-if-diagonal-chart-evaluation-has-sections`. Its direct consumer is `is-equiv-restrict-to-horn-if-diagonal-chart-evaluation-has-sections` in the same module. [First declaration](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/85-inner-horn-fillers-from-lifted-diagonals.rzk.md#L163) · [Second declaration and its consumer](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/86-diagonal-charts-for-inner-horn-fillers.rzk.md#L188-L226)

Both optimized builds accepted the 114-module prefix with byte-identical output. The matched release took 39 seconds and postfix took 215 seconds. Keep CI on v0.11.4 while profiling the slowdown and validating a corrected optimized release on both full corpora. [Performance follow-up](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/760)

## Explicit retraction law

The postfix checker accepts the original proof through the pointwise retraction, the extension retraction, and the definition of the map back to the horn fillers. The slow portion follows those steps and contains the retraction equation and final contractibility argument. The revised proof states how evaluating the forward map agrees with the forward map of the extension retraction. It applies the retraction to that equation and composes with the extension retraction's law.

To check the revised proof, run the optimized postfix and matched release binaries from this checkout after initializing the pinned `dependencies/sHoTT` submodule. Both commands use the default `rzk.yaml` module order.

```sh
/path/to/postfix/rzk typecheck
/path/to/release/rzk typecheck
```

The published v0.11.4 binary passed all 243 modules on the revised proof in 87 seconds. Its default stdout and stderr matched the original corpus run byte for byte. The focused optimized postfix run used the original 114-module prefix followed by module 115 through the revised declaration, and passed in 343 seconds with `+RTS -N2 -RTS`. The prefix runtime includes concurrent verification jobs.
