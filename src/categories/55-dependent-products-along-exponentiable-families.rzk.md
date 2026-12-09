# Dependent products along exponentiable families

Let `P` be an exponentiable family over `B`, and let `Q` be a
family on its total type. A horn of dependent functions can be viewed
as a horn of maps into the total type of `Q` over a prescribed horn
of maps into the total type of `P`. The extension type upstairs
splits into the extension of the base map and its dependent lift. The
two ordinary extension types are contractible by exponentiability,
so the desired dependent extension type is contractible.

This is the dependent-product criterion in
[Bardomiano Martínez, Theorem 4.1(3) and Corollary 4.5(3)](https://doi.org/10.1017/S0960129525100339).
For Rezk types it gives the dependent product along `P` as a Rezk
family. The section equivalence is dependent currying and commutes
with substitution of the base map.

```rzk
#lang rzk-1

#def dependent-product-along-family
  ( B : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  : B → U
  := \ b → (x : P b) → Q (b , x)

#def relative-inner-horn-filling-for-dependent-product
  ( B : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  ( seg-E : is-segal (total-type B P))
  ( seg-F : is-segal (total-type (total-type B P) Q))
  ( exponentiable-P : is-segal-exponentiable-family B P)
  : has-unique-inner-horn-extensions-in-family B (dependent-product-along-family B P Q)
  :=
    \ base boundary →
      let E : U := total-type B P in
      let F : U := total-type E Q in
      let A : Δ² → U := \ p → P (base p) → E in
      let sections : Δ² → U := \ p → P (base p) → F in
      let over : (p : Δ²) → A p → U := \ p k → (x : P (base p)) → Q (k x) in
      let inclusion : (p : Δ²) → A p := \ p x → (base p , x) in
      let base-horn : (p : Λ) → A p := \ p → inclusion p in
      let total-horn : (p : Λ) → sections p := \ p x → ((base p , x) , boundary p x) in
      let product-horn : (p : Λ) → Σ (k : A p) , over p k := \ p → (base-horn p , boundary p) in
      let by-point : (p : Δ²) → Equiv (sections p) (Σ (k : A p) , over p k) :=
        \ p →
          let split : sections p → (Σ (k : A p) , over p k) :=
            \ f → (\ x → first (f x) , \ x → second (f x)) in
          let join : (Σ (k : A p) , over p k) → sections p :=
            \ (k , t) x → (k x , t x) in
          (split , ((join , \ _ → refl) , (join , \ _ → refl))) in
      let upper : U := (p : Δ²) → sections p [Λ p ↦ total-horn p] in
      let products : U := (p : Δ²) → (Σ (k : A p) , over p k) [Λ p ↦ product-horn p] in
      let lower : U := (p : Δ²) → A p [Λ p ↦ base-horn p] in
      let extensions : lower → U := \ k → (p : Δ²) → over p (k p) [Λ p ↦ boundary p] in
      let split : upper → products := \ f p → first (by-point p) (f p) in
      let join : products → upper := \ f p x → (first (f p) x , second (f p) x) in
      let split-equiv : Equiv upper products := (split , ((join , \ _ → refl) , (join , \ _ → refl))) in
      let all : U := Σ (k : lower) , extensions k in
      let split-all : Equiv upper all := equiv-comp upper products all split-equiv
        (axiom-choice (2 × 2) Δ² (\ p → Λ p) A over base-horn boundary) in
      let contr-all : is-contr all :=
        is-contr-equiv-is-contr upper all split-all (exponentiable-P F seg-F base total-horn) in
      contractible-fibers-is-equiv-projection lower extensions
        (is-equiv-are-contr all lower contr-all (exponentiable-P E seg-E base base-horn)
          (projection-total-type lower extensions)) inclusion

#def is-inner-dependent-product-along-exponentiable-family
  ( funext : FunExt)
  ( B : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  ( seg-B : is-segal B)
  ( inner-Q : is-inner-family (total-type B P) Q)
  ( exponentiable-P : is-segal-exponentiable-family B P)
  : is-inner-family B (dependent-product-along-family B P Q)
  :=
    let E : U := total-type B P in
    let D : B → U := dependent-product-along-family B P Q in
    let relative := relative-inner-horn-filling-for-dependent-product B P Q
      (is-segal-base-is-inner E Q inner-Q) (is-segal-total-type-is-inner E Q inner-Q) exponentiable-P in
    ( (seg-B , is-segal-total-type-from-relative-inner-horn-filling B D seg-B relative)
    , \ b → is-segal-function-type funext (P b) (\ x → Q (b , x))
      (\ x → second inner-Q (b , x)))

#def is-isoinner-dependent-product-along-exponentiable-family
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  ( rezk-B : is-rezk B)
  ( isoinner-Q : is-isoinner-family (total-type B P) Q)
  ( exponentiable-P : is-segal-exponentiable-family B P)
  : is-isoinner-family B (dependent-product-along-family B P Q)
  :=
    let D : B → U := dependent-product-along-family B P Q in
    let inner-D := is-inner-dependent-product-along-exponentiable-family funext B P Q (first rezk-B)
      (is-inner-is-isoinner (total-type B P) Q isoinner-Q) exponentiable-P in
    let rezk-fibers : (b : B) → is-rezk (D b) := \ b →
      is-rezk-function-type funext extext (P b) (\ x → Q (b , x)) (\ x → second isoinner-Q (b , x)) in
    ((rezk-B , is-rezk-total-type-from-segal extext B D rezk-B
      (is-segal-total-type-is-inner B D inner-D) rezk-fibers) , rezk-fibers)

#def equiv-sections-of-dependent-product-after-base-change
  ( B C : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  ( f : C → B)
  : Equiv
      ((c : C) → dependent-product-along-family B P Q (f c))
      ((e : total-type C (\ c → P (f c))) → Q (f (first e) , second e))
  :=
    inv-equiv
      ((e : total-type C (\ c → P (f c))) → Q (f (first e) , second e))
      ((c : C) → dependent-product-along-family B P Q (f c))
      (equiv-dependent-curry C (\ c → P (f c)) (\ c x → Q (f c , x)))

#def sections-of-dependent-product-base-change-naturality
  ( B C D : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  ( f : C → B)
  ( g : D → C)
  ( s : (c : C) → dependent-product-along-family B P Q (f c))
  : first (equiv-sections-of-dependent-product-after-base-change B D P Q (\ d → f (g d))) (\ d → s (g d))
    = (\ (d , x) → first (equiv-sections-of-dependent-product-after-base-change B C P Q f) s (g d , x))
  := refl

#def is-segal-exponentiable-family-composition
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( Q : total-type B P → U)
  ( seg-B : is-segal B)
  ( seg-E : is-segal (total-type B P))
  ( exponentiable-P : is-segal-exponentiable-family B P)
  ( exponentiable-Q : is-segal-exponentiable-family (total-type B P) Q)
  : is-segal-exponentiable-family B (\ b → total-type (P b) (\ x → Q (b , x)))
  :=
    \ S seg-S base boundary →
      let E : U := total-type B P in
      let V : B → U := \ b → total-type (P b) (\ x → Q (b , x)) → S in
      let D : B → U := dependent-product-along-family B P (\ e → Q e → S) in
      let inner : is-inner-family E (\ e → Q e → S) :=
        ( (seg-E , is-segal-total-type-from-relative-inner-horn-filling E (\ e → Q e → S) seg-E (exponentiable-Q S seg-S))
        , \ e → is-segal-function-type funext (Q e) (\ _ → S) (\ _ → seg-S)) in
      let inner-D := is-inner-dependent-product-along-exponentiable-family
        funext B P (\ e → Q e → S) seg-B inner exponentiable-P in
      let pointwise : (p : Δ²) → Equiv (V (base p)) (D (base p)) :=
        \ p → equiv-dependent-curry (P (base p)) (\ x → Q (base p , x)) (\ _ _ → S) in
      let boundary-D : (p : Λ) → D (base p) := \ p → first (pointwise p) (boundary p) in
      is-contr-equiv-is-contr'
        ((p : Δ²) → V (base p) [Λ p ↦ boundary p])
        ((p : Δ²) → D (base p) [Λ p ↦ boundary-D p])
        (equiv-extensions-equiv extext (2 × 2) Δ² (\ t → Λ t)
          (\ p → V (base p)) (\ p → D (base p)) pointwise boundary)
        (relative-inner-horn-filling-from-segal-total-type B D seg-B
          (is-segal-total-type-is-inner B D inner-D) base boundary-D)

```
