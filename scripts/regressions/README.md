# Schematic arguments and restricted domains

Use Python 3 and Rzk 0.11.4 from the repository root with the pinned
submodule initialized. The fixtures live outside the project include globs.

```sh
python3 scripts/regressions/check.py
python3 scripts/regressions/check.py --project
rzk typecheck
```

The first command checks exit status and ordered JSON diagnostics at the
intended source locations for 12 cases. The second also checks the full
project, including the exact four upstream domain warnings.

* [Six schematic argument uses](meta-prefix/README.md) concern four
  proofs. Passing the witnesses directly in schematic positions preserves
  the choice of test type and the entire extension schema. The four
  statement headers, including their `uses` clauses, are unchanged.
* [Four domain intersections](tope-domain/README.md) in the pinned
  `rzk-lang/sHoTT` dependency select the intended faces. The guards
  alone admit additional points. The positive and negative tests
  distinguish these interpretations. No upstream change is needed.

## Reproduce the historical comparison

The [release checker](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/docs/docs/en/reference/commands/options.rzk.md#warn-meta-prefix)
uses strict prefix checking by default. To compare it with the explicit
option, use temporary copies of the historical project and dependency.
The second copy takes only the two proof files from this checkout.

```bash
set -euo pipefail
root=$(mktemp -d)
base=24d0e67a39ff9b563d7a3781865e32fce617a157
dep=f3176d918c293faa42efbdda729963aba05bbf7e
test "$(git rev-parse "$base:dependencies/sHoTT")" = "$dep"
mkdir "$root/base"
git archive "$base" | tar -x -C "$root/base"
git -C dependencies/sHoTT archive "$dep" | tar -x -C "$root/base/dependencies/sHoTT"
(cd "$root/base" && rzk typecheck --json > ../default.json)
(cd "$root/base" && rzk typecheck --rstt-safe=warn --json > ../rstt.json)
cp -R "$root/base" "$root/fixed"
cp src/categories/{18-*,99zp-*} "$root/fixed/src/categories/"
for variant in base fixed; do
  (
    cd "$root/$variant"
    sed -i '/^#lang rzk-1$/a #set-option "warn-meta-prefix" = "strict"' src/categories/{18-*,99zp-*}
    rzk typecheck --json > "../$variant.json" 2> "../$variant.log"
  )
done
```

| Historical project, 241 modules | MetaPrefixWarning | TopeFamilyDomainWarning | Other JSON diagnostics |
| --- | ---: | ---: | ---: |
| Default | 6 | 4 | 0 |
| Explicit strict | 6 | 4 | 0 |
| Explicit strict with the two proof changes | 0 | 4 | 0 |
| Original with RSTT-safe warnings | 6 | 4 | 1,151 |

The explicit option shifts the reported definition lines by one.
The two strict runs have identical upstream diagnostics. The separate
stderr messages about shadowed names are also identical (87 on this
historical tree). Those messages belong to the respective library
modules and are independent of prefix saturation.

RSTT-safe mode adds checks outside this audit. The historical run reports
757 inductive, 182 schematic, 85 syntax, 64 binder, 42 modal and 21 shape
dependency warnings. None of those additional diagnostics point to the two
proof files. They concern the scope of the release RSTT fragment in
`rzk-formalizations` and its upstream dependency. The broader verifier work
continues in [Hub #530](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/530).
The standalone schematic controls also exercise RSTT-safe error mode.
