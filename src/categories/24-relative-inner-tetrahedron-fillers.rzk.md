# Relative fillers for the three-dimensional inner horns

A dependent inner horn over a specified base tetrahedron has a
contractible type of extensions when both the base and the total type
are Segal. The ordinary horn fillers in base and total types are
contractible, and a dependent filler is a fiber of the projection
between them.

For the second inner horn we give the dual of the pushout-product
retract used for the first inner horn in sHoTT. Its diagonal uses
the last two coordinates of the tetrahedron.

```rzk
#lang rzk-1

#def second-inner-horn-pushout-product
  : (Δ³×Δ²) → TOPE
  := shape-pushout-prod (2 × 2 × 2) (2 × 2) Δ³ Λ³₂ Δ² Λ²₁

#section second-inner-horn-retraction

#variable A : U
#variable boundary : Λ³₂ → A

#def extend-second-inner-horn-boundary
  : second-inner-horn-pushout-product → A
  :=
    \ (((t1 , t2) , t3) , (s1 , s2)) →
      recOR
        ( t3 ≤ s2 ∧ s1 ≤ t2 ↦ boundary ((t1 , t2) , t3)
        , s2 ≤ t3 ∧ s1 ≤ t2 ↦ boundary ((t1 , t2) , s2)
        , t3 ≤ s2 ∧ t2 ≤ s1 ∧ s1 ≤ t1 ↦ boundary ((t1 , s1) , t3)
        , s2 ≤ t3 ∧ t2 ≤ s1 ∧ s1 ≤ t1 ↦ boundary ((t1 , s1) , s2)
        , t3 ≤ s2 ∧ t1 ≤ s1 ↦ boundary ((s1 , s1) , t3)
        , s2 ≤ t3 ∧ t1 ≤ s1 ↦ boundary ((s1 , s1) , s2))

#def second-inner-horn-pushout-product-retract
  uses (A boundary)
  : is-retract-of
      ((t : Δ³) → A[Λ³₂ t ↦ boundary t])
      ((t : Δ³×Δ²) → A[second-inner-horn-pushout-product t ↦ extend-second-inner-horn-boundary t])
  :=
    ( \ f (((t1 , t2) , t3) , (s1 , s2)) →
        recOR
          ( t3 ≤ s2 ∧ s1 ≤ t2 ↦ f ((t1 , t2) , t3)
          , s2 ≤ t3 ∧ s1 ≤ t2 ↦ f ((t1 , t2) , s2)
          , t3 ≤ s2 ∧ t2 ≤ s1 ∧ s1 ≤ t1 ↦ f ((t1 , s1) , t3)
          , s2 ≤ t3 ∧ t2 ≤ s1 ∧ s1 ≤ t1 ↦ f ((t1 , s1) , s2)
          , t3 ≤ s2 ∧ t1 ≤ s1 ↦ f ((s1 , s1) , t3)
          , s2 ≤ t3 ∧ t1 ≤ s1 ↦ f ((s1 , s1) , s2))
    , ( \ g ((t1 , t2) , t3) → g (((t1 , t2) , t3) , (t2 , t3))
      , \ _ → refl))

#end second-inner-horn-retraction

#def is-contr-fill-second-inner-horn-is-segal
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( boundary : Λ³₂ → A)
  : is-contr ((t : Δ³) → A[Λ³₂ t ↦ boundary t])
  :=
    is-contr-is-retract-of-is-contr
      ((t : Δ³) → A[Λ³₂ t ↦ boundary t])
      ((t : Δ³×Δ²) → A[second-inner-horn-pushout-product t ↦ extend-second-inner-horn-boundary A boundary t])
      (second-inner-horn-pushout-product-retract A boundary)
      (is-weak-inner-anodyne-pushout-product-right-is-weak-inner-anodyne
        (weakextext-extext extext) (2 × 2 × 2) (2 × 2) Δ³ Λ³₂ Δ² Λ²₁
        is-weak-inner-anodyne-Λ²₁ A seg-A (extend-second-inner-horn-boundary A boundary))

#def is-contr-fill-dependent-inner-horn
  ( B : U)
  ( P : B → U)
  ( face : Δ³ → TOPE)
  ( fill-base : (h : face → B) → is-contr ((t : Δ³) → B[face t ↦ h t]))
  ( fill-total : (h : face → total-type B P) →
    is-contr ((t : Δ³) → total-type B P[face t ↦ h t]))
  ( sigma : Δ³ → B)
  ( h : (t : face) → P (sigma t))
  : is-contr ((t : Δ³) → P (sigma t)[face t ↦ h t])
  :=
    let base : U := (t : Δ³) → B[face t ↦ sigma t] in
    let E : U := total-type B P in
    let total : U := (t : Δ³) → E[face t ↦ (sigma t , h t)] in
    let fibers : base → U := \ b → (t : Δ³) → P (b t)[face t ↦ h t] in
    let split : total → (Σ (b : base) , fibers b) :=
      \ f → (\ t → first (f t) , \ t → second (f t)) in
    let join : (Σ (b : base) , fibers b) → total :=
      \ (b , p) t → (b t , p t) in
    let sum-contr : is-contr (Σ (b : base) , fibers b) :=
      is-contr-equiv-is-contr total (Σ (b : base) , fibers b)
        (split , ((join , \ _ → refl) , (join , \ _ → refl)))
        (fill-total (\ t → (sigma t , h t))) in
    contractible-fibers-is-equiv-projection base fibers
      (is-equiv-are-contr (Σ (b : base) , fibers b) base sum-contr (fill-base (\ t → sigma t))
        (projection-total-type base fibers)) sigma
```
