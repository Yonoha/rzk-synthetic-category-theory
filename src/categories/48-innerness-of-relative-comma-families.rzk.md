# Segalness and naturality of the relative comma families

A family of arrows between two maps of a Segal type into a Segal
type is inner. Given a base composition triangle, a dependent
composition is a filling of the prism obtained by the pushout
product of the inner two-dimensional horn with the boundary of
an interval. This gives the Segal proofs for the fibers and
total types of the relative slices and coslices.

The relative transitions also commute with applying a map of
Segal targets. This uses preservation of composition and thus
applies to the comparison maps in base change.

```rzk
#lang rzk-1

#def is-inner-family-of-arrows-between-maps
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( f g : A → B)
  : is-inner-family A (\ a → hom B (f a) (g a))
  :=
    let P : A → U := \ a → hom B (f a) (g a) in
    let E : U := total-type A P in
    let seg-E : is-segal E := \ (a , x) (b , y) (c , z) h k →
      let u : hom A a b := \ t → first (h t) in
      let v : hom A b c := \ t → first (k t) in
      let F : dhom A a b u P x y := \ t → second (h t) in
      let G : dhom A b c v P y z := \ t → second (k t) in
      let W : U := Σ (w : hom A a c) , hom2 A a b c u v w in
      let deps : W → U := \ (w , sigma) →
        Σ (r : dhom A a c w P x z) , dhom2 A a b c u v w sigma P x y z F G r in
      let whole : U := Σ (r : hom E (a , x) (c , z)) , hom2 E (a , x) (b , y) (c , z) h k r in
      let dep-contr : (j : W) → is-contr (deps j) := \ (w , sigma) →
        let shape : Δ²×Δ¹ → TOPE := shape-pushout-prod (2 × 2) 2 Δ² Λ²₁ Δ¹ ∂Δ¹ in
        let boundary : shape → B := \ ((t , s) , r) →
          recOR
            ( r ≡ 0₂ ↦ f (sigma (t , s))
            , r ≡ 1₂ ↦ g (sigma (t , s))
            , s ≡ 0₂ ↦ F t r
            , t ≡ 1₂ ↦ G s r) in
        let prism : U := (q : Δ²×Δ¹) → B[shape q ↦ boundary q] in
        let pack : deps (w , sigma) → prism := \ (_ , T) (ts , r) → T ts r in
        let unpack : prism → deps (w , sigma) :=
          \ T → (\ t r → T ((t , t) , r) , \ ts r → T (ts , r)) in
        is-contr-equiv-is-contr' (deps (w , sigma)) prism
          (pack , ((unpack , \ _ → refl) , (unpack , \ _ → refl)))
          (is-weak-inner-anodyne-pushout-product-left-is-weak-inner-anodyne (weakextext-extext extext)
            (2 × 2) 2 Δ² Λ²₁ is-weak-inner-anodyne-Λ²₁ Δ¹ ∂Δ¹ B seg-B boundary) in
      is-contr-equiv-is-contr' whole (total-type W deps)
        (equiv-total-composites-to-dependent-composites A P a b c u v x y z F G)
        (is-contr-sum-of-contractible-fibers W deps (seg-A a b c u v) dep-contr) in
    ((seg-A , seg-E) , \ a → is-segal-is-discrete extext (P a) (is-discrete-hom-is-segal B seg-B (f a) (g a)))

#def is-inner-family-relative-comma-over
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( f : A → B)
  : is-inner-family B (comma-over A B f)
  :=
    let Base : U := product B A in
    let seg-Base := is-segal-total-type-is-inner B (\ _ → A) (is-inner-product-projection B A seg-B seg-A) in
    let Q : Base → U := \ (b , a) → hom B (f a) b in
    let E : U := total-type Base Q in
    let F : U := total-type B (comma-over A B f) in
    let seg-E : is-segal E := is-segal-total-type-is-inner Base Q
      (is-inner-family-of-arrows-between-maps extext Base B seg-Base seg-B (\ p → f (second p)) (\ p → first p)) in
    let pack : F → E := \ (b , (a , h)) → ((b , a) , h) in
    let unpack : E → F := \ ((b , a) , h) → (b , (a , h)) in
    ( (seg-B , \ a b c f1 f2 →
        let from : U := Σ (k : hom F a c) , hom2 F a b c f1 f2 k in
        let A' : E := pack a in
        let B' : E := pack b in
        let C' : E := pack c in
        let g1 : hom E A' B' := \ t → pack (f1 t) in
        let g2 : hom E B' C' := \ t → pack (f2 t) in
        let to : U := Σ (k : hom E A' C') , hom2 E A' B' C' g1 g2 k in
        let map : from → to := \ (k , T) → (\ t → pack (k t) , \ ts → pack (T ts)) in
        let back : to → from := \ (k , T) → (\ t → unpack (k t) , \ ts → unpack (T ts)) in
        is-contr-equiv-is-contr' from to (map , ((back , \ _ → refl) , (back , \ _ → refl)))
          (seg-E A' B' C' g1 g2))
    , \ b → is-segal-total-type-is-inner A (\ a → hom B (f a) b)
      (is-inner-family-of-arrows-between-maps extext A B seg-A seg-B f (\ _ → b)))

#def push-comma-over-target-change
  ( funext : FunExt)
  ( A B D : U)
  ( seg-B : is-segal B)
  ( seg-D : is-segal D)
  ( f : A → B)
  ( g : B → D)
  ( b c : B)
  ( u : hom B b c)
  : (\ (a , h) → push-comma-over A D seg-D (\ a' → g (f a')) (g b) (g c) (\ t → g (u t))
       (a , \ t → g (h t)))
    =_{comma-over A B f b → comma-over A D (\ a → g (f a)) (g c)}
    (\ x →
      let (a , h) := push-comma-over A B seg-B f b c u x in (a , \ t → g (h t)))
  :=
    let X : U := comma-over A B f b in
    let Y : U := comma-over A D (\ a → g (f a)) (g c) in
    eq-htpy funext X (\ _ → Y)
      (\ (a , h) → push-comma-over A D seg-D (\ a' → g (f a')) (g b) (g c) (\ t → g (u t)) (a , \ t → g (h t)))
      (\ x → let (a , h) := push-comma-over A B seg-B f b c u x in (a , \ t → g (h t)))
      (\ (a , h) →
        ap (hom D (g (f a)) (g c)) Y
          (comp-is-segal D seg-D (g (f a)) (g b) (g c) (\ t → g (h t)) (\ t → g (u t)))
          (\ t → g (comp-is-segal B seg-B (f a) b c h u t))
          (\ k → (a , k)) (functors-pres-comp B D seg-B seg-D g (f a) b c h u))

#def is-inner-family-relative-comma-under
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( f : A → B)
  : is-inner-family B (comma-under A B f)
  :=
    let Base : U := product B A in
    let seg-Base := is-segal-total-type-is-inner B (\ _ → A) (is-inner-product-projection B A seg-B seg-A) in
    let Q : Base → U := \ (b , a) → hom B b (f a) in
    let E : U := total-type Base Q in
    let F : U := total-type B (comma-under A B f) in
    let seg-E : is-segal E := is-segal-total-type-is-inner Base Q
      (is-inner-family-of-arrows-between-maps extext Base B seg-Base seg-B (\ p → first p) (\ p → f (second p))) in
    let pack : F → E := \ (b , (a , h)) → ((b , a) , h) in
    let unpack : E → F := \ ((b , a) , h) → (b , (a , h)) in
    ( (seg-B , \ a b c f1 f2 →
        let from : U := Σ (k : hom F a c) , hom2 F a b c f1 f2 k in
        let A' : E := pack a in
        let B' : E := pack b in
        let C' : E := pack c in
        let g1 : hom E A' B' := \ t → pack (f1 t) in
        let g2 : hom E B' C' := \ t → pack (f2 t) in
        let to : U := Σ (k : hom E A' C') , hom2 E A' B' C' g1 g2 k in
        let map : from → to := \ (k , T) → (\ t → pack (k t) , \ ts → pack (T ts)) in
        let back : to → from := \ (k , T) → (\ t → unpack (k t) , \ ts → unpack (T ts)) in
        is-contr-equiv-is-contr' from to (map , ((back , \ _ → refl) , (back , \ _ → refl)))
          (seg-E A' B' C' g1 g2))
    , \ b → is-segal-total-type-is-inner A (\ a → hom B b (f a))
      (is-inner-family-of-arrows-between-maps extext A B seg-A seg-B (\ _ → b) f))

#def pull-comma-under-target-change
  ( funext : FunExt)
  ( A B D : U)
  ( seg-B : is-segal B)
  ( seg-D : is-segal D)
  ( f : A → B)
  ( g : B → D)
  ( b c : B)
  ( u : hom B b c)
  : (\ (a , h) → pull-comma-under A D seg-D (\ a' → g (f a')) (g b) (g c) (\ t → g (u t))
       (a , \ t → g (h t)))
    =_{comma-under A B f c → comma-under A D (\ a → g (f a)) (g b)}
    (\ x →
      let (a , h) := pull-comma-under A B seg-B f b c u x in (a , \ t → g (h t)))
  :=
    let X : U := comma-under A B f c in
    let Y : U := comma-under A D (\ a → g (f a)) (g b) in
    eq-htpy funext X (\ _ → Y)
      (\ (a , h) → pull-comma-under A D seg-D (\ a' → g (f a')) (g b) (g c) (\ t → g (u t)) (a , \ t → g (h t)))
      (\ x → let (a , h) := pull-comma-under A B seg-B f b c u x in (a , \ t → g (h t)))
      (\ (a , h) →
        ap (hom D (g b) (g (f a))) Y
          (comp-is-segal D seg-D (g b) (g c) (g (f a)) (\ t → g (u t)) (\ t → g (h t)))
          (\ t → g (comp-is-segal B seg-B b c (f a) u h t))
          (\ k → (a , k)) (functors-pres-comp B D seg-B seg-D g b c (f a) u h))

```
