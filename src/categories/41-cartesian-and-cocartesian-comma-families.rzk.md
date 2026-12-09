# Lifting properties of the relative comma transitions

For a relative slice, the postcomposition square is cocartesian;
for a relative coslice, the precomposition square is cartesian.
Splitting a dependent triangle into the source triangle and the
family of arrows in the target gives a prism. The source triangle
factors through an identity and has contractible choices. Its
degenerate representative gives the prism whose contractibility
was proved in the preceding module.

```rzk
#lang rzk-1

#def push-comma-over-arrow-is-cocartesian
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( Ufun : A → B)
  ( b d : B)
  ( u : hom B b d)
  ( X : comma-over A B Ufun b)
  : is-cocartesian-arrow B b d u (comma-over A B Ufun)
      X (push-comma-over A B seg-B Ufun b d u X)
      (push-comma-over-arrow A B seg-B Ufun b d u X)
  :=
    let P : B → U := comma-over A B Ufun in
    let Y := push-comma-over A B seg-B Ufun b d u X in
    let lift := push-comma-over-arrow A B seg-B Ufun b d u X in
    \ e v w sigma Z H →
      let (a0 , f) := X in
      let (a1 , h) := Z in
      let g : hom A a0 a1 := \ t → first (H t) in
      let base : U := Σ (k : hom A a0 a1) , hom2 A a0 a0 a1 (id-hom A a0) k g in
      let K : U := dhom B d e v P Y Z in
      let J : K → U := \ G → dhom2 B b d e u v w sigma P X Y Z lift G H in
      let whole : U := total-type K J in
      let prisms : base → U := \ (_, T) →
        (((t , s) , r) : Δ²×Δ¹) → B
          [ r ≡ 0₂ ↦ Ufun (T (t , s))
          , r ≡ 1₂ ↦ sigma (t , s)
          , s ≡ 0₂ ↦ second (lift t) r
          , t ≡ s ↦ second (H t) r] in
      let split : whole → total-type base prisms := \ (G , T) →
        ((\ t → first (G t) , \ ts → first (T ts)) , \ (ts , r) → second (T ts) r) in
      let join : total-type base prisms → whole := \ ((k , T) , S) →
        ( \ t → (k t , \ r → S ((1₂ , t) , r))
        , \ ts → (T ts , \ r → S (ts , r))) in
      let point : base := (g , \ (t , s) → g s) in
      let base-contr := is-contr-factorization-through-source-identity A seg-A a0 a1 g in
      let smaller : U := prisms point in
      let triangle : hom2 B (Ufun a0) b d f u (second Y) :=
        witness-comp-is-segal B seg-B (Ufun a0) b d f u in
      let source-prism : U := (((t , s) , r) : Δ²×Δ¹) → B
        [ r ≡ 0₂ ↦ Ufun (g s), r ≡ 1₂ ↦ sigma (t , s)
        , s ≡ 0₂ ∧ t ≤ r ↦ triangle (r , t), s ≡ 0₂ ∧ r ≤ t ↦ second Y r
        , t ≡ s ↦ second (H t) r] in
      let middle-contr :=
        is-contr-postcomposition-prism extext B seg-B (Ufun a0) (Ufun a1) b d e
          u v w sigma f (second Y) triangle h
          (\ t → Ufun (g t)) (\ (t , r) → second (H t) r) in
      is-contr-equiv-is-contr' whole smaller
        (equiv-comp whole (total-type base prisms) smaller
          (split , ((join , \ _ → refl) , (join , \ _ → refl)))
          (transport-equiv-center-fiber-total-type-is-contr-base base base-contr prisms point))
        (is-contr-is-retract-of-is-contr smaller source-prism
          ((\ T p → T p) ,
            ((\ T ((t , s) , r) → recOR (t ≤ r ↦ T ((t , s) , r), r ≤ t ↦ T ((t , s) , r))) , \ _ → refl))
          middle-contr)

#def has-cocartesian-lifts-relative-comma-over
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( f : A → B)
  : has-cocartesian-lifts B (comma-over A B f)
  :=
    \ b c u x →
      ( push-comma-over A B seg-B f b c u x
      , ( push-comma-over-arrow A B seg-B f b c u x
        , push-comma-over-arrow-is-cocartesian extext A B seg-A seg-B f b c u x))

#def pull-comma-under-arrow-is-cartesian
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( Ufun : A → B)
  ( d e : B)
  ( v : hom B d e)
  ( Z : comma-under A B Ufun e)
  : is-cartesian-arrow B d e v (comma-under A B Ufun)
      (pull-comma-under A B seg-B Ufun d e v Z) Z
      (pull-comma-under-arrow A B seg-B Ufun d e v Z)
  :=
    let P : B → U := comma-under A B Ufun in
    let Y := pull-comma-under A B seg-B Ufun d e v Z in
    let lift := pull-comma-under-arrow A B seg-B Ufun d e v Z in
    \ b u w sigma X H →
      let (a0 , f) := X in
      let (a1 , h) := Z in
      let g : hom A a0 a1 := \ t → first (H t) in
      let base : U := Σ (k : hom A a0 a1) , hom2 A a0 a1 a1 k (id-hom A a1) g in
      let K : U := dhom B b d u P X Y in
      let J : K → U := \ G → dhom2 B b d e u v w sigma P X Y Z G lift H in
      let whole : U := total-type K J in
      let prisms : base → U := \ (_, T) →
        (((t , s) , r) : Δ²×Δ¹) → B
          [ r ≡ 0₂ ↦ sigma (t , s)
          , r ≡ 1₂ ↦ Ufun (T (t , s))
          , t ≡ 1₂ ↦ second (lift s) r
          , t ≡ s ↦ second (H t) r] in
      let split : whole → total-type base prisms := \ (G , T) →
        ((\ t → first (G t) , \ ts → first (T ts)) , \ (ts , r) → second (T ts) r) in
      let join : total-type base prisms → whole := \ ((k , T) , S) →
        ( \ t → (k t , \ r → S ((t , 0₂) , r))
        , \ ts → (T ts , \ r → S (ts , r))) in
      let point : base := (g , \ (t , s) → g t) in
      let base-contr := is-contr-factorization-through-target-identity A seg-A a0 a1 g in
      let smaller : U := prisms point in
      let triangle : hom2 B d e (Ufun a1) v h (second Y) :=
        witness-comp-is-segal B seg-B d e (Ufun a1) v h in
      let source-prism : U := (((t , s) , r) : Δ²×Δ¹) → B
        [ r ≡ 0₂ ↦ sigma (t , s), r ≡ 1₂ ↦ Ufun (g t)
        , t ≡ 1₂ ∧ r ≤ s ↦ triangle (s , r), t ≡ 1₂ ∧ s ≤ r ↦ second Y r
        , t ≡ s ↦ second (H t) r] in
      let middle-contr :=
        is-contr-precomposition-prism extext B seg-B (Ufun a0) (Ufun a1) b d e
          u v w sigma f h (second Y) triangle
          (\ t → Ufun (g t)) (\ (t , r) → second (H t) r) in
      is-contr-equiv-is-contr' whole smaller
        (equiv-comp whole (total-type base prisms) smaller
          (split , ((join , \ _ → refl) , (join , \ _ → refl)))
          (transport-equiv-center-fiber-total-type-is-contr-base base base-contr prisms point))
        (is-contr-is-retract-of-is-contr smaller source-prism
          ((\ T p → T p) ,
            ((\ T ((t , s) , r) → recOR (s ≤ r ↦ T ((t , s) , r), r ≤ s ↦ T ((t , s) , r))) , \ _ → refl))
          middle-contr)

#def has-cartesian-lifts-relative-comma-under
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( f : A → B)
  : has-cartesian-lifts B (comma-under A B f)
  :=
    \ b c u x →
      ( pull-comma-under A B seg-B f b c u x
      , ( pull-comma-under-arrow A B seg-B f b c u x
        , pull-comma-under-arrow-is-cartesian extext A B seg-A seg-B f b c u x))

```
