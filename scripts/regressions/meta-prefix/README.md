# Schematic arguments in cofinality and square exactness

Rzk v0.11.4 reports six `MetaPrefixWarning` diagnostics on formalizations
`24d0e67` with sHoTT `f3176d9`. Each diagnostic points to the start of the
enclosing definition. The source links below identify the relevant expressions.
The prefix length counts all arguments through the last schematic parameter,
including earlier ordinary arguments. [Issue #547](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/547) · [Rzk v0.11.4 option definitions](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/docs/docs/en/reference/commands/options.rzk.md#warn-meta-prefix)

## Cofinality

For every type `K`, weak contractibility takes an arbitrary test type `S : U`
and evidence `discrete-S : is-discrete S`. The instance proves that the
constant map `S → (K → S)` is an equivalence. In the four applications below,
`S` completes the schematic prefix. The following argument `discrete-S`
selects the ordinary conclusion. [Definition of weak contractibility](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/05-quillen-theorem-a.rzk.md#L35-L43)

| Proof and reported prefix | Instance at the caller's test type | Pinned expression |
| --- | --- | --- |
| Initial, comma-over (8/9) | Apply `is-weakly-contractible-comma-over-is-initial-functor` to `funext extext A B segal-B g initial-g b S discrete-S`. Here `K = comma-over A B g b`, whose points include an arrow `g a → b`. | [Line 163](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/18-cofinality-of-total-types.rzk.md#L163) |
| Initial, equivalence (5/6) | For `j = (a,u)`, the cartesian lift of `u` ending at `y` supplies `x`. Apply `is-weakly-contractible-from-equivalence` to `funext`, `Q j`, `slice (P (g a)) x`, the inverse of the displayed equivalence, the weakness proof from the final identity arrow, then `S discrete-S`. | [Lines 164–174](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/18-cofinality-of-total-types.rzk.md#L164-L174) |
| Final, comma-under (8/9) | Apply `is-weakly-contractible-comma-under-is-final-functor` to `funext extext A B segal-B g final-g b S discrete-S`. Here `K = comma-under A B g b`, whose points include an arrow `b → g a`. | [Line 193](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/18-cofinality-of-total-types.rzk.md#L193) |
| Final, equivalence (5/6) | For `j = (a,u)`, the cocartesian lift of `u` starting at `y` supplies `x`. Apply `is-weakly-contractible-from-equivalence` to `funext`, `Q j`, `coslice (P (g a)) x`, the inverse of the displayed equivalence, the weakness proof from the initial identity arrow, then `S discrete-S`. | [Lines 194–203](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/18-cofinality-of-total-types.rzk.md#L194-L203) |

The outer transport of weakness from the total type of `Q` to the comma
type also uses `is-weakly-contractible-from-equivalence`. There it supplies a
schematic argument to the named Quillen A lemma. The object-position warning
in each proof concerns the inner fiber transport. Inlining the base and fiber
proofs into the schematic parameters of
`is-weakly-contractible-total-from-base-and-fibers` delegates the two
applications to that lemma. In the complete Quillen A proof for an arbitrary
family `T` on the target total type, the instance at `(b,y)` uses
`S = T (b,y)`. Covariance supplies its discreteness for initiality and
contravariance supplies it for finality. [Initial and final Quillen A applications](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/05-quillen-theorem-a.rzk.md#L132-L185)

## Square exactness

The schematic input `extext : ExtExt` has four parameters in order,
`I : CUBE`, `ψ : I → TOPE`, `ϕ : ψ → TOPE`, and `D : ψ → U`. For each
tuple, the ordinary suffix takes boundary data `a : (t : ϕ) → D t` and
two extensions `f,g` and proves that the extension homotopy map on their
identity type is an equivalence. [Pinned ExtExt definition](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/03-extension-types.rzk.md#L668-L681)

| Proof and reported prefix | Instance supplied to the comparison | Pinned expression |
| --- | --- | --- |
| Right square exactness (0/4) | `iff-square-exact-preserves-pushouts-segal-map` takes `A B seg-A seg-B F`, the extension schema, and `stable-A stable-B`. For each tuple requested by this pushout comparison, supply `extext I ψ ϕ D`. | [Line 62](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/99zp-left-and-right-exact.rzk.md#L62) |
| Left square exactness (0/4) | `iff-square-exact-preserves-pullbacks-segal-map` takes `A B seg-A seg-B F`, the extension schema, and `stable-A stable-B`. For each tuple requested by this pullback comparison, supply `extext I ψ ϕ D`. | [Line 83](https://github.com/higher-category-formalization/rzk-formalizations/blob/24d0e67a39ff9b563d7a3781865e32fce617a157/src/categories/99zp-left-and-right-exact.rzk.md#L83) |

Both receivers need the whole schema. Using the comparison at its projection
passes `extext` directly to its schematic parameter and leaves the choice of
shape and type family to that receiver. All six uses
can be expressed by schematic parameters and explicit instantiation under
the existing theorem hypotheses.

## Release and verifier regressions

Run `python3 scripts/regressions/check.py` from the repository root with
Rzk 0.11.4 on the path. The four standalone files also work with
`rzk typecheck --json FILE` and `rzk typecheck --rstt-safe=error --json FILE`.
The cofinality pair reduces the proof suffix to `S → K → S`, preserving the
last universe parameter and the two ways of getting a witness (a comma
lemma and transport). The `extensionality` pair keeps the four dependent
parameters and reduces the ordinary suffix to an endomap of a fiber.
The comparison returns a pair whose second component mentions a property
of the section's `X`, `x` and schema. The negative control let-binds the
comparison and then projects its second component. The positive control
takes the same projection directly. Their single differing line reproduces
the square-exactness diagnostic and its removal. In both, the property
instantiates the interval with the full domain, empty boundary and constant
family `X`, and compares the image of `x : X` with `x`.
The manifest records the expected codes, location and exit status.

The following independent input exercises `RzkCore.SchemaInstance.check` for
the 8/9 and 5/6 sites. Its ordinary arguments are placeholders of kind
`.term` and its closed unit judgment holds the scope check fixed. It checks
the kinds and length of the prefix at a single valuation. Type checking the
categorical premises remains the job of the full library run. The existing
core regression already checks the 0/4 case, including a named schema in a
function-kind parameter and a concrete interval instance. [Core instantiation checker and ExtExt controls](https://github.com/higher-category-formalization/rzk-lean-core/blob/7e2f276a332ee1c0143093b88d0a88925006771e/RzkCore/Instantiation.lean)

Set `RZK_LEAN_CORE` to a built `rzk-lean-core` checkout at `7e2f276` with
Lean 4.35.0. Run the following commands from this directory.

```sh
awk '/^```lean$/ { copy=1; next } /^```$/ { copy=0 } copy' README.md > /tmp/MetaPrefix547.lean
(cd "$RZK_LEAN_CORE" && lake env lean -DwarningAsError=true /tmp/MetaPrefix547.lean)
```

```lean
import RzkCore.Instantiation

open RzkCore

private def family := SchemaKind.function .term .objectType
private def funextKind := SchemaKind.function .objectType (.function family .term)
private def weakKind := SchemaKind.function .objectType .term
private def extextKind := [
  SchemaKind.cube, .function .cubePoint .tope, .function .cubePoint .tope,
  .function .cubePoint .objectType].foldr SchemaKind.function .term

-- Ordered named arguments for funext, extext, initiality/finality, and weakness.
private def env := [funextKind, extextKind, .function family .term, weakKind]
private def commaSig : SchemaSignature := ⟨0, [], [],
  [funextKind, extextKind, .objectType, .objectType, .term, .term,
   .function family .term, .term, .objectType]⟩
private def equivSig : SchemaSignature := ⟨0, [], [],
  [funextKind, .objectType, .objectType, .term, weakKind, .objectType]⟩
private def K := SchemaArg.objectType .unitType
private def t := SchemaArg.term .unit
private def commaArgs := [SchemaArg.decl 0, .decl 1, K, K, t, t, .decl 2, t]
private def equivArgs := [SchemaArg.decl 0, K, K, t, .decl 3]

private def check (sig : SchemaSignature) (args : List SchemaArg) :=
  (⟨[], 2, args, .hasType ⟨[], [], []⟩ .unit .unitType⟩ : SchemaInstance).check env sig

example : check commaSig commaArgs = false := rfl
example : check commaSig (commaArgs ++ [K]) = true := rfl
example : check equivSig equivArgs = false := rfl
example : check equivSig (equivArgs ++ [K]) = true := rfl
example : check equivSig (equivArgs ++ [t]) = false := rfl
```
