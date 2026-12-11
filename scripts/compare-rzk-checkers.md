# Compare the two pinned Rzk checkers

Run the comparison from a checkout containing the script. Its two corpus inputs are clean, read-only checkouts at the pinned revisions. The output directory must be new and outside the inputs. The command stores the plain and JSON outputs and exit states for each checker and corpus. Use the `.plain` files for the default `rzk typecheck` results. The `.json` files repeat the check with structured diagnostics. An optional `RZK_COMPARISON_RSTT_MODE=warn` or `error` writes additional diagnostics to separate files.

```sh
RZK_POSTFIX_SOURCE=/path/to/rzk-at-575d5954 \
  scripts/compare-rzk-checkers.sh /path/to/release/rzk /path/to/postfix/rzk \
    /path/to/rzk-formalizations /path/to/rzk-shott /tmp/rzk-comparison
```

The optional upstream input enables the two upstream negative controls. The script takes their exact Git blobs. For a postfix binary built against a newer glibc, use `RZK_POSTFIX_LOADER` and `RZK_POSTFIX_LIBRARY_PATH` to supply a matching user-space loader and extracted libraries.

## Provenance

| Input | Full revision |
| --- | --- |
| Rzk release v0.11.4 | `fbd8b2676c1aeabdad4ec3fc4df8b0948218584a` |
| Rzk after the conversion and modal fixes | `575d5954fec92e539f05511b2c7c1c9c3bc1ddf1` |
| rzk-formalizations | `d171b847b3e968dcc04bd3b42903b78b03f4ca1d` |
| Its upstream sHoTT submodule | `f3176d918c293faa42efbdda729963aba05bbf7e` |
| The separate organizational rzk-shott checkout | `76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae` |

The recorded run used the upstream Linux x86-64 release binary with SHA-256 `bf1462d69945e8ad6062422692d472fed590397ff671b55a8fe743769056a2a3`. The release workflow builds through Stack with `--pedantic` and `--force-dirty` and copies the executable found by `stack exec -- which rzk`. [Release](https://github.com/rzk-lang/rzk/releases/tag/v0.11.4) · [Release workflow at the pin](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/.github/workflows/release.yml)

The postfix binary has SHA-256 `abfedcca60bb534fa4302b95ceb896a1335023c4f24d5ad874b2220a7d87c0d1`. It is the Ubuntu x86-64 Stack build from run 46260924252, artifact 15310087042. The Linux job at the requested merge was canceled. The successful artifact is from `3e8ac4d98e4e17e7d355c09978a5ce1e7180de51`, with the same Git tree `ccc2e1ed019fbdae969fc6258c8d27ffa9b4d84f` as the requested merge. The workflow copies `stack exec -- which rzk` before archiving. The Cloud Linux run invoked the postfix binary with the loader and libraries extracted from Debian libc6 2.43-9. [Successful run](https://github.com/rzk-lang/rzk/actions/runs/46260924252) · [Build workflow at the artifact revision](https://github.com/rzk-lang/rzk/blob/3e8ac4d98e4e17e7d355c09978a5ce1e7180de51/.github/workflows/ghc.yml#L28-L83)
