# Factorization through a cocartesian lift

Fix a triangle in the base and an arrow over its diagonal. The type
of factorizations over the two sides has a distinguished point: take
a cocartesian lift of the first side and factor the given arrow
through it. This point admits a directed arrow to any factorization.
The comparison prism is assembled from a tetrahedron that compares
the middle vertices and two degenerate tetrahedra.

The resulting weak contractibility is the factorization test used
for cocartesian projections in
[Lurie, Higher Algebra, Example B.3.4 and Remark B.3.9](https://www.math.ias.edu/~lurie/papers/HA.pdf).
Here the test is expressed with dependent edges and triangles.

```rzk
#lang rzk-1

#section factorizations-of-dependent-arrow

#variable B : U
#variable P : B → U
#variables a b c : B
#variable u : hom B a b
#variable v : hom B b c
#variable w : hom B a c
#variable base : hom2 B a b c u v w
#variable x : P a
#variable z : P c
#variable h : dhom B a c w P x z

#def dependent-arrow-factorizations uses (B P a b c u v w base x z h)
  : U
  :=
    Σ (y : P b) , Σ (f : dhom B a b u P x y) , Σ (g : dhom B b c v P y z) ,
      dhom2 B a b c u v w base P x y z f g h

#variable l : cocartesian-lift B a b u P x

#def factorization-through-chosen-cocartesian-arrow uses (B P a b c u v w base x z h l)
  : dependent-arrow-factorizations
  :=
    let (y , (f , cart)) := l in
    (y , (f , first (cart c v w base z h)))

#def arrow-from-factorization-through-chosen-cocartesian-arrow
  uses (B P a b c u v w base x z h l)
  ( extext : ExtExt)
  ( inner-P : is-inner-family B P)
  ( j : dependent-arrow-factorizations)
  : hom dependent-arrow-factorizations factorization-through-chosen-cocartesian-arrow j
  :=
    let (y0 , (f0 , cart)) := l in
    let (y1 , (f1 , (g1 , T1))) := j in
    let with-first : U :=
      Σ (g : dhom B b c v P y0 z) , dhom2 B a b c u v w base P x y0 z f0 g h in
    let center : with-first := first (cart c v w base z h) in
    let (g0 , T0) := center in
    let (m , F) := first (cart b (id-hom B b) u (\ (t , _) → u t) y1 f1) in
    let (g' , G) := first (is-contr-dependent-composites-over-triangle B P inner-P
      b b c (id-hom B b) v v (\ (_ , r) → v r) y0 y1 z m g1) in
    let tetra-base : Δ³ → B := \ ((t , _) , r) → base (t , r) in
    let inner-horn : (p : Λ³₂) → P (tetra-base p) := \ ((t , s) , r) → recOR
      ( r ≡ 0₂ ↦ F (t , s)
      , t ≡ s ↦ T1 (t , r)
      , t ≡ 1₂ ↦ G (s , r)) in
    let tetra : (p : Δ³) → P (tetra-base p) [Λ³₂ p ↦ inner-horn p] :=
      first (is-contr-fill-dependent-second-inner-horn extext B P inner-P tetra-base inner-horn) in
    let source-face : with-first := (g' , \ (t , s) → tetra ((t , s) , s)) in
    let fixed-faces : Δ³ → TOPE := \ ((t , s) , r) → Δ³ ((t , s) , r) ∧ (r ≡ 0₂ ∨ t ≡ s ∨ s ≡ r) in
    let tetra-fiber : with-first → U := \ (_ , T) →
      let boundary : (p : (2 × 2 × 2) | Δ³ p ∧ fixed-faces p) → P (tetra-base p) :=
        \ ((t , s) , r) → recOR (r ≡ 0₂ ↦ F (t , s), t ≡ s ↦ T1 (t , r), s ≡ r ↦ T (t , s)) in
      (p : Δ³) → P (tetra-base p) [fixed-faces p ↦ boundary p] in
    let full : tetra-fiber center := transport with-first tetra-fiber source-face center
      (all-elements-equal-is-contr with-first (cart c v w base z h) source-face center) (\ p → tetra p) in
    let prism : (i : Δ¹) → ((t , s) : Δ²) → P (base (t , s))
      [i ≡ 0₂ ↦ T0 (t , s), i ≡ 1₂ ↦ T1 (t , s), t ≡ s ↦ h t] :=
      \ i (t , s) → recOR
        ( i ≤ s ↦ T0 (t , s)
        , s ≤ i ∧ i ≤ t ↦ full ((t , i) , s)
        , t ≤ i ↦ T1 (t , s)) in
    \ i → (prism i (1₂ , 0₂) , (\ t → prism i (t , 0₂) ,
      (\ s → prism i (1₂ , s) , \ p → prism i p)))

#def is-weakly-contractible-factorizations-of-cocartesian-family
  uses (B P a b c u v w base x z h l)
  ( funext : FunExt)
  ( extext : ExtExt)
  ( inner-P : is-inner-family B P)
  : is-weakly-contractible dependent-arrow-factorizations
  :=
    let F : U := dependent-arrow-factorizations in
    let center : F := factorization-through-chosen-cocartesian-arrow in
    \ S discrete-S →
      let evaluate : (F → S) → S := \ f → f center in
      let eta : (f : F → S) → constant F S (evaluate f) = f :=
        \ f → eq-htpy funext F (\ _ → S) (constant F S (f center)) f
          (\ j → path-from-arrow-in-discrete S discrete-S (f center) (f j)
            (\ i → f (arrow-from-factorization-through-chosen-cocartesian-arrow extext inner-P j i))) in
      is-equiv-has-inverse S (F → S) (constant F S) (evaluate , ((\ _ → refl) , eta))

#end factorizations-of-dependent-arrow
```
