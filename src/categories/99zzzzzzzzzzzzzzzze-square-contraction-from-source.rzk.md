# Source-preserving contraction of a directed square

```rzk
#lang rzk-1

#def directed-square-with-fixed-source
  ( A : U)
  ( x : A)
  : U
  :=
    ((t , s) : Δ¹×Δ¹) → A[t ≡ 0₂ ∧ s ≡ 0₂ ↦ x]

#def directed-square-constant-at-source
  ( A : U)
  ( x : A)
  : directed-square-with-fixed-source A x
  := \ _ → x

#def directed-square-from-constant-source
  ( A : U)
  ( x : A)
  ( q : directed-square-with-fixed-source A x)
  : hom (directed-square-with-fixed-source A x) (directed-square-constant-at-source A x) q
  :=
    \ u (t , s) →
      recOR
        ( t ≤ u ∧ s ≤ u ↦ q (t , s)
        , t ≤ u ∧ u ≤ s ↦ q (t , u)
        , u ≤ t ∧ s ≤ u ↦ q (u , s)
        , u ≤ t ∧ u ≤ s ↦ q (u , u))

#def extend-covariant-square-family-from-constant
  ( A : U)
  ( x : A)
  ( C : directed-square-with-fixed-source A x → U)
  ( covariant-C : is-covariant (directed-square-with-fixed-source A x) C)
  ( c : C (directed-square-constant-at-source A x))
  ( q : directed-square-with-fixed-source A x)
  : C q
  :=
    let S := directed-square-with-fixed-source A x in
    let const := directed-square-constant-at-source A x in
    let edge := directed-square-from-constant-source A x q in
    let (lift , _) := has-unique-fixed-domain-lifts-is-covariant S C covariant-C const q edge c in
    lift 1₂
```
