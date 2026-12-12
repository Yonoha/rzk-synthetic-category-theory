# Four restricted tope families in Rzk 0.11.4

The successful CI baseline checked `higher-category-formalization/rzk-formalizations` at `24d0e67a39ff9b563d7a3781865e32fce617a157`. Its project file loads the HoTT and simplicial HoTT modules from `dependencies/sHoTT` before the local sources. The submodule URL and gitlink select `rzk-lang/sHoTT` at `f3176d918c293faa42efbdda729963aba05bbf7e`, which owns all four warning sites below. The organization's separate fork is `higher-category-formalization/rzk-shott`. [CI run](https://github.com/higher-category-formalization/rzk-formalizations/actions/runs/48756248237/job/149884332779) · [Module list](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/rzk.yaml) · [Submodule URL](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/.gitmodules) · [Gitlink](https://github.com/higher-category-formalization/rzk-formalizations/tree/24d0e67a39ff9b563d7a3781865e32fce617a157/dependencies) · [Organizational fork](https://github.com/higher-category-formalization/rzk-shott)

At the baseline, `rzk typecheck --json` reports `TopeFamilyDomainWarning` at the following four lambdas. For a family over domain `D` with body `φ`, Rzk inserts `D ∧ φ` when `φ` alone fails to entail `D` in the ambient cube. [Checker rule](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L1053-L1082)

## Tetrahedral horns

Write `((x,y),z) = ((t₁,t₂),t₃)` in `(2 × 2) × 2`, with simplex domain `D = (z ≤ y ∧ y ≤ x)`.

| Upstream declaration | Written guard φ | Intended union of triangle faces |
| --- | --- | --- |
| [Λ³₁, line 70](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/02-simplicial-type-theory.rzk.md#L62-L70) | `z ≡ 0₂ ∨ y ≡ z ∨ x ≡ 1₂` | Faces 3, 2 and 0 |
| [Λ³₂, line 74](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/02-simplicial-type-theory.rzk.md#L62-L74) | `z ≡ 0₂ ∨ x ≡ y ∨ x ≡ 1₂` | Faces 3, 1 and 0 |

For `a ≤ b`, the four faces have points `((b,a),0₂)` (3), `((b,a),a)` (2), `((b,b),a)` (1), and `((1₂,b),a)` (0). Each point satisfies both `D` and its face equation. Conversely, `D` supplies the order on the two free coordinates and each disjunct of `φ` supplies the displayed form. This gives both entailments for each union. The cube point `((0₂,1₂),0₂)` satisfies both raw guards but violates `y ≤ x`. In each dependent horn filler, a boundary section at that point would require evaluating the simplex-indexed base map outside its domain. [Both downstream fillers](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/25-cartesian-and-cocartesian-composition.rzk.md#L14-L40)

## Endpoints of the two horn legs

In `(t,s) : 2 × 2`, put `H = (s ≡ 0₂ ∨ t ≡ 1₂)`. Both declarations select the corner `C = (t ≡ 1₂ ∧ s ≡ 0₂)` where the legs meet. The warning is on the guard passed to the anodyne predicate. [Horn](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/02-simplicial-type-theory.rzk.md#L50-L57) · [Leg definitions](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/02-simplicial-type-theory.rzk.md#L690-L698)

| Upstream declaration | Leg domain D | Written guard φ | Satisfies φ outside D |
| --- | --- | --- | --- |
| [is-left-anodyne-1-right-leg-of-Λ, line 410](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/07-discrete.rzk.md#L408-L416) | `H ∧ t ≡ 1₂` | `s ≡ 0₂` | `(0₂,0₂)` |
| [is-right-anodyne-1-left-leg-of-Λ, line 420](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/07-discrete.rzk.md#L418-L426) | `H ∧ s ≡ 0₂` | `t ≡ 1₂` | `(1₂,1₂)` |

In each row, projecting the leg equation from `D` and adjoining `φ` gives `C`. Conversely, the two equations of `C` imply `H`, the leg equation and `φ`. The proofs explicitly use `C` in the shape isomorphisms identifying this corner with the start of the right interval and the end of the left interval, respectively. All four intersections are intentional. The intended faces and theorem hypotheses require no correction in either repository.

## Replay

From the repository root with Rzk 0.11.4 on `PATH`, run `python3 scripts/regressions/check.py`. The positive fixture checks both directions for each face by applying sections at a variable point after passing the restricted families to full-cube parameters. Four negative fixtures evaluate sections at the separating points above. A fifth uses `(1₂,1₂)` on the right leg to check that the start-point guard also matters *inside* the domain. Each negative expects `TypeErrorTopeNotSatisfied` at the application. [Positive fixture](faces.rzk) · [Expected diagnostics](cases.json)
