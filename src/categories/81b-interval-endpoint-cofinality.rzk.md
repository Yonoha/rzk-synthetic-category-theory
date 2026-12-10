# Cofinality of the realised interval endpoints

For a covariant family on the realised interval, section evaluation at
the start is an equivalence. For a contravariant family, the corresponding
evaluation is at the end. These give the left cofinality of the start
inclusion and the right cofinality of the end inclusion, in the
orientation of [Kerodon Definition 7.2.1.1 and Example 7.2.1.4](https://kerodon.net/tag/02N0).

The proof evaluates dependent sections on the interval constructor and
identifies the fibers of endpoint evaluation with the existing types of
lifts with fixed source or fixed target. The opposite cofinality claims
require counterexamples to section restriction. Those negative tests
remain unformalised here.

```rzk
#lang rzk-1

#def is-equiv-restrict-realised-interval-sections-at-endpoint
  ( funext : FunExt)
  ( P : realised-interval → U)
  ( e : Δ¹)
  ( lifts : (x : P (realised-interval-point e)) →
      is-contr ((t : Δ¹) → P (realised-interval-point t) [t ≡ e ↦ x]))
  : is-equiv ((i : realised-interval) → P i) (Unit → P (realised-interval-point e))
      (restrict-sections Unit realised-interval (\ _ → realised-interval-point e) P)
  :=
    let I := realised-interval in
    let p := realised-interval-point in
    let Q : Δ¹ → U := \ t → P (p t) in
    let Sections : U := (i : I) → P i in
    let ShapeSections : U := (t : Δ¹) → Q t in
    let Endpoint : U := Q e in
    let restrict : Sections → ShapeSections := \ h t → h (p t) in
    let extend : ShapeSections → Sections := \ h → ind-realised-shape 2 Δ¹ P h in
    let restriction : Equiv Sections ShapeSections :=
      ( restrict
      , ( (extend , \ h → eq-htpy funext I P (extend (restrict h)) h
            (ind-realised-shape 2 Δ¹ (\ i → extend (restrict h) i = h i) (\ _ → refl)))
        , (extend , \ _ → refl))) in
    let evaluate : ShapeSections → Endpoint := \ h → h e in
    let evaluation : Equiv ShapeSections Endpoint :=
      ( evaluate
      , is-equiv-is-contr-map ShapeSections Endpoint evaluate
          (\ x → is-contr-equiv-is-contr
            ((t : Δ¹) → Q t [t ≡ e ↦ x]) (fib ShapeSections Endpoint evaluate x)
            (equiv-endpoint-extension-and-fiber-of-evaluation e Q x) (lifts x))) in
    second (equiv-triple-comp Sections ShapeSections Endpoint (Unit → Endpoint)
      restriction evaluation
      (constant Unit Endpoint , is-equiv-constant-is-contr-domain funext Unit Endpoint is-contr-Unit))

#def is-initial-functor-realised-interval-start
  ( funext : FunExt)
  : is-initial-functor Unit realised-interval realised-interval-start
  :=
    \ P cov-P →
      let p := realised-interval-point in
      is-equiv-restrict-realised-interval-sections-at-endpoint funext P 0₂
        (has-unique-fixed-domain-lifts-is-covariant realised-interval P cov-P (p 0₂) (p 1₂) p)

#def is-final-functor-realised-interval-end
  ( funext : FunExt)
  : is-final-functor Unit realised-interval realised-interval-end
  :=
    \ P contra-P →
      let p := realised-interval-point in
      is-equiv-restrict-realised-interval-sections-at-endpoint funext P 1₂
        (has-unique-fixed-codomain-lifts-is-contravariant realised-interval P contra-P (p 0₂) (p 1₂) p)
```

## Dependencies and verification

The proof uses function extensionality and the fixed-source and
fixed-target lifting equivalences in pinned sHoTT. The realised interval
and the equivalence between endpoint extensions and fibers of evaluation
are in [the interval module](81-realised-interval-and-horn-pushout.rzk.md).
The [cofinality definitions](05-quillen-theorem-a.rzk.md) use restriction of
sections over covariant and contravariant families.

For the negative directions, the required witnesses would be a
contravariant family with an inhabited start fiber and no section, and a
covariant family with an inhabited end fiber and no section. The analogous
simplicial-set obstruction is given by the [start inclusion example in
Kerodon 4.2.4.6](https://kerodon.net/tag/014Y) and its dual.

Verification used public base `d81b5ea6dd696f017f3c244e84e9f8c6261cf2eb`
and preceding work-branch commit `c9784af6fb9633770347ff02703ad5dad9e6ab81`,
with Rzk v0.11.4 and sHoTT `f3176d918c293faa42efbdda729963aba05bbf7e`.
Run `rzk typecheck` from the repository root. The full check passed for
147 modules.
