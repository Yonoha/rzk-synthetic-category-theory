# Fiberwise functor types and exponentiability

For a family `P : B → U` the fiber of the mapping family at `b`
is the function type `P b → S`. If its dependent inner horns fill
uniquely for every Segal `S`, its total type is Segal. With Rezk base
and Rezk target the total type is Rezk by completeness of dependent
sums. The inner-horn condition is preserved under substitution.
This is the fixed-target test in
[Bardomiano Martínez, Theorem 4.1(4) and Corollary 4.5(4)](https://doi.org/10.1017/S0960129525100339).

```rzk
#lang rzk-1

#def has-unique-inner-horn-extensions-in-family
  ( B : U)
  ( P : B → U)
  : U
  :=
    (base : Δ² → B) → (boundary : (p : Λ) → P (base p)) →
      is-contr ((p : Δ²) → P (base p) [Λ p ↦ boundary p])

#def is-segal-total-type-from-relative-inner-horn-filling
  ( B : U)
  ( P : B → U)
  ( seg-B : is-segal B)
  ( relative-filling : has-unique-inner-horn-extensions-in-family B P)
  : is-segal (total-type B P)
  :=
    is-segal-has-unique-inner-extensions (total-type B P)
      (\ boundary →
        let base-boundary : Λ → B := \ t → first (boundary t) in
        let base-extensions : U := (t : Δ²) → B [Λ t ↦ base-boundary t] in
        let lifts : base-extensions → U := \ base →
          (t : Δ²) → P (base t) [Λ t ↦ second (boundary t)] in
        is-contr-equiv-is-contr' ((t : Δ²) → total-type B P [Λ t ↦ boundary t])
          (Σ (base : base-extensions) , lifts base)
          (axiom-choice (2 × 2) Δ² (\ t → Λ t) (\ _ → B) (\ _ → P) base-boundary (\ t → second (boundary t)))
          (is-contr-sum-of-contractible-fibers base-extensions lifts
            (has-unique-inner-extensions-is-segal B seg-B base-boundary)
            (\ base → relative-filling base (\ t → second (boundary t)))))

#def relative-inner-horn-filling-from-segal-total-type
  ( B : U)
  ( P : B → U)
  ( seg-B : is-segal B)
  ( seg-E : is-segal (total-type B P))
  : has-unique-inner-horn-extensions-in-family B P
  :=
    \ base boundary →
      let E : U := total-type B P in
      let base-boundary : Λ → B := \ t → base t in
      let base-extensions : U := (t : Δ²) → B [Λ t ↦ base-boundary t] in
      let lifts : base-extensions → U := \ q →
        (t : Δ²) → P (q t) [Λ t ↦ boundary t] in
      let total-extensions : U := (t : Δ²) → E [Λ t ↦ (base-boundary t , boundary t)] in
      let split := axiom-choice (2 × 2) Δ² (\ t → Λ t) (\ _ → B) (\ _ → P) base-boundary boundary in
      let all : U := Σ (q : base-extensions) , lifts q in
      let contr-all : is-contr all :=
        is-contr-equiv-is-contr total-extensions all split
          (has-unique-inner-extensions-is-segal E seg-E (\ t → (base-boundary t , boundary t))) in
      contractible-fibers-is-equiv-projection base-extensions lifts
        (is-equiv-are-contr all base-extensions contr-all
          (has-unique-inner-extensions-is-segal B seg-B base-boundary)
          (projection-total-type base-extensions lifts)) base

#def is-segal-exponentiable-family
  ( B : U)
  ( P : B → U)
  : U
  :=
    (S : U) → is-segal S →
      has-unique-inner-horn-extensions-in-family B (\ b → P b → S)

#def is-segal-exponentiable-family-substitution
  ( B C : U)
  ( P : B → U)
  ( exponentiable-P : is-segal-exponentiable-family B P)
  ( g : C → B)
  : is-segal-exponentiable-family C (\ c → P (g c))
  := \ S seg-S base boundary → exponentiable-P S seg-S (\ t → g (base t)) boundary

#def is-rezk-fiberwise-functor-total-from-segal
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( rezk-S : is-rezk S)
  ( seg-total : is-segal (total-type B (\ b → P b → S)))
  : is-rezk (total-type B (\ b → P b → S))
  :=
    is-rezk-total-type-from-segal extext B (\ b → P b → S) rezk-B seg-total
      (\ b → is-rezk-function-type funext extext (P b) (\ _ → S) (\ _ → rezk-S))

#def is-rezk-fiberwise-functor-total-from-exponentiability
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( rezk-S : is-rezk S)
  ( exponentiable-P : is-segal-exponentiable-family B P)
  : is-rezk (total-type B (\ b → P b → S))
  :=
    is-rezk-fiberwise-functor-total-from-segal funext extext B S P rezk-B rezk-S
      (is-segal-total-type-from-relative-inner-horn-filling B (\ b → P b → S)
        (first rezk-B) (exponentiable-P S (first rezk-S)))
```

## Families with split transitions

If the fibers over a base triangle are retracts of one fixed type, the
mapping family over the triangle is a retract of a constant functor
type. Extension types preserve such retracts. A retraction of each
cocartesian transport lets us use the last fiber as the fixed type. A
section of each transport lets us use the first fiber. Over a discrete
base, transport along paths gives the required retracts for any family.

```rzk
#def triangle-arrow-to-last-vertex
  ( B : U)
  ( base : Δ² → B)
  ( p : Δ²)
  : hom B (base p) (base (1₂ , 1₂))
  :=
    let (t , s) := p in
    \ r → recOR
      ( r ≤ s ↦ base (t , s)
      , s ≤ r ∧ r ≤ t ↦ base (t , r)
      , t ≤ r ↦ base (r , r))

#def is-segal-exponentiable-family-from-triangle-retracts
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( V : (Δ² → B) → U)
  ( retract : (base : Δ² → B) → (p : Δ²) → is-retract-of (P (base p)) (V base))
  : is-segal-exponentiable-family B P
  :=
    \ S seg-S base boundary →
      let F : U := V base in
      let C : U := F → S in
      let Q : Δ² → U := \ p → P (base p) → S in
      let maps-retract : (p : Δ²) → is-retract-of (Q p) C := \ p →
        let A : U := P (base p) in
        let (i , (r , law)) := retract base p in
        ( \ f x → f (r x)
        , ( \ f x → f (i x)
          , \ f → eq-htpy funext A (\ _ → S) (\ x → f (r (i x))) f
            (\ x → ap A S (r (i x)) x f (law x)))) in
      let seg-C : is-segal C := is-segal-function-type funext F (\ _ → S) (\ _ → seg-S) in
      let boundary-C : Λ → C := \ p → first (maps-retract p) (boundary p) in
      is-contr-is-retract-of-is-contr ((p : Δ²) → Q p [Λ p ↦ boundary p])
        ((p : Δ²) → C [Λ p ↦ boundary-C p])
        (is-retract-of-extensions-are-retract-of extext (2 × 2) Δ² (\ t → Λ t) Q (\ _ → C) maps-retract boundary)
        (has-unique-inner-extensions-is-segal C seg-C boundary-C)

#def cocartesian-transport-in-family
  ( B : U)
  ( P : B → U)
  ( lifts : has-cocartesian-lifts B P)
  ( a b : B)
  ( u : hom B a b)
  : P a → P b
  := \ x → first (lifts a b u x)

#def has-retractions-of-cocartesian-transports
  ( B : U)
  ( P : B → U)
  ( lifts : has-cocartesian-lifts B P)
  : U
  := (a b : B) → (u : hom B a b) →
    has-retraction (P a) (P b) (cocartesian-transport-in-family B P lifts a b u)

#def is-segal-exponentiable-family-from-retractions-of-cocartesian-transports
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( lifts : has-cocartesian-lifts B P)
  ( retractions : has-retractions-of-cocartesian-transports B P lifts)
  : is-segal-exponentiable-family B P
  :=
    is-segal-exponentiable-family-from-triangle-retracts funext extext B P (\ base → P (base (1₂ , 1₂)))
      (\ base p →
        let u := triangle-arrow-to-last-vertex B base p in
        (cocartesian-transport-in-family B P lifts (base p) (base (1₂ , 1₂)) u ,
          retractions (base p) (base (1₂ , 1₂)) u))

#def triangle-arrow-from-first-vertex
  ( B : U)
  ( base : Δ² → B)
  ( p : Δ²)
  : hom B (base (0₂ , 0₂)) (base p)
  :=
    let (t , s) := p in
    \ r → recOR
      ( r ≤ s ↦ base (r , r)
      , s ≤ r ∧ r ≤ t ↦ base (r , s)
      , t ≤ r ↦ base (t , s))

#def is-segal-exponentiable-family-from-sections-of-cocartesian-transports
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( lifts : has-cocartesian-lifts B P)
  ( sections : (a b : B) → (u : hom B a b) →
    has-section (P a) (P b) (cocartesian-transport-in-family B P lifts a b u))
  : is-segal-exponentiable-family B P
  :=
    is-segal-exponentiable-family-from-triangle-retracts funext extext B P (\ base → P (base (0₂ , 0₂)))
      (\ base p →
        let u := triangle-arrow-from-first-vertex B base p in
        let (i , law) := sections (base (0₂ , 0₂)) (base p) u in
        (i , (cocartesian-transport-in-family B P lifts (base (0₂ , 0₂)) (base p) u , law)))

#def is-segal-exponentiable-family-over-discrete-base
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( discrete-B : is-discrete B)
  ( P : B → U)
  : is-segal-exponentiable-family B P
  :=
    is-segal-exponentiable-family-from-triangle-retracts funext extext B P (\ base → P (base (1₂ , 1₂)))
      (\ base p →
        let x : B := base p in
        let y : B := base (1₂ , 1₂) in
        let path : x = y := path-from-arrow-in-discrete B discrete-B x y
          (triangle-arrow-to-last-vertex B base p) in
        ind-path B x (\ z _ → is-retract-of (P x) (P z)) ((\ v → v) , ((\ v → v) , \ _ → refl)) y path)
```
