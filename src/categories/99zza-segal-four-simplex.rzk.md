# A four-simplex on a Segal spine

Four composable arrows determine three consecutive squares in the
arrow type. The Segal tetrahedron in that arrow type evaluates on
the middle shuffle of the four-simplex into the tetrahedron times
the interval. Along the four consecutive edges it restricts to
the supplied arrows. This provides the tetrahedral faces used in
associativity coherence for horizontal pasting.

The construction uses Riehl–Shulman, *A type theory for synthetic
∞-categories*, Corollary 5.6(ii) and Proposition 5.9. For the
pasting application see Cnossen, *Stable Homotopy Theory and
Higher Algebra*, Exercise 1.7.17 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def Δ⁴
  : (2 × 2 × 2 × 2) → TOPE
  := \ (((u , v) , w) , x) → x ≤ w ∧ w ≤ v ∧ v ≤ u

#def four-simplices-on-spine
  ( A : U)
  ( a b c d e : A)
  ( f : hom A a b)
  ( g : hom A b c)
  ( h : hom A c d)
  ( k : hom A d e)
  : U
  :=
    ((((u , v) , w) , x) : Δ⁴) → A
      [ v ≡ 0₂ ∧ w ≡ 0₂ ∧ x ≡ 0₂ ↦ f u
      , u ≡ 1₂ ∧ w ≡ 0₂ ∧ x ≡ 0₂ ↦ g v
      , u ≡ 1₂ ∧ v ≡ 1₂ ∧ x ≡ 0₂ ↦ h w
      , u ≡ 1₂ ∧ v ≡ 1₂ ∧ w ≡ 1₂ ↦ k x
      ]

#def four-simplex-on-spine-is-segal
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( a b c d e : A)
  ( f : hom A a b)
  ( g : hom A b c)
  ( h : hom A c d)
  ( k : hom A d e)
  : four-simplices-on-spine A a b c d e f g h k
  :=
    let shift-fg := arr-in-arr-is-segal A seg-A a b c f g in
    let shift-gh := arr-in-arr-is-segal A seg-A b c d g h in
    let shift-hk := arr-in-arr-is-segal A seg-A c d e h k in
    let prism : tetrahedra-on-spine (arr A) f g h k shift-fg shift-gh shift-hk :=
      \ p → tetrahedron-associative-is-segal extext (arr A) (is-segal-arr extext A seg-A)
        f g h k shift-fg shift-gh shift-hk p in
    \ (((u , v) , w) , x) → prism ((u , v) , x) w
```
