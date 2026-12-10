# Local universality of the realised reflective sequence

The colimit cocone of a realised span has the usual Hom pullback
description, with its two legs given by evaluation at the span
vertices. Thus precomposition by the leg at \(x\) is an equivalence
on any target local for the other span edge. For a reflective step
the other edge is the image of the reflecting unit. The sequential
Hom test therefore applies to the same initial leg that is used
in the cartesian descent theorem.

```rzk
#lang rzk-1

#def reflective-span-point
  ( z : reflective-span-shape)
  : realised-reflective-span
  := realised-shape-point (2 × 2) reflective-span-shape z

#def equiv-reflective-span-section-at-points
  ( funext : FunExt)
  ( P : realised-reflective-span → U)
  : Equiv ((i : realised-reflective-span) → P i)
      ((z : reflective-span-shape) → P (reflective-span-point z))
  :=
    let I := realised-reflective-span in
    let Sec := (i : I) → P i in
    let Raw := (z : reflective-span-shape) → P (reflective-span-point z) in
    let evaluate : Sec → Raw := \ h z → h (reflective-span-point z) in
    let assemble : Raw → Sec := ind-realised-shape (2 × 2) reflective-span-shape P in
    (evaluate ,
      ((assemble , \ h → eq-htpy funext I P (assemble (evaluate h)) h
          (ind-realised-shape (2 × 2) reflective-span-shape (\ i → assemble (evaluate h) i = h i)
            (\ _ → refl))),
       (assemble , \ _ → refl)))

#def equiv-span-hom-section-and-composition-equation
  ( C : U)
  ( seg-C : is-segal C)
  ( a l y : C)
  ( f : hom C a l)
  ( ha : hom C a y)
  ( hl : hom C l y)
  : Equiv
      ((t : Δ¹) → hom C (f t) y [t ≡ 0₂ ↦ ha, t ≡ 1₂ ↦ hl])
      (ha = comp-is-segal C seg-C a l y f hl)
  :=
    let E := (t : Δ¹) → hom C (f t) y[t ≡ 0₂ ↦ ha, t ≡ 1₂ ↦ hl] in
    let Q := arrow-square-with-boundary C a l y y f (id-hom C y) ha hl in
    let H := hom C a y in
    let lhs := comp-is-segal C seg-C a y y ha (id-hom C y) in
    let rhs := comp-is-segal C seg-C a l y f hl in
    let to-square : E → Q := \ e (t , r) → e t r in
    let to-edge : Q → E := \ T t r → T (t , r) in
    equiv-triple-comp E Q (lhs = rhs) (ha = rhs)
      (to-square , ((to-edge , \ _ → refl) , (to-edge , \ _ → refl)))
      (equiv-arrow-square-equality-of-composites C seg-C a l y y f (id-hom C y) ha hl)
      (equiv-preconcat H ha lhs rhs (rev H lhs ha (comp-id-is-segal C seg-C a y ha)))

#def equiv-realised-span-cocone-and-leg-equation
  ( funext : FunExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( a l r : C)
  ( f : hom C a l)
  ( g : hom C a r)
  ( y : C)
  : Equiv (family-cocone realised-reflective-span C (reflective-span-diagram C a l r f g) y)
      (pushout-hom-cocones C seg-C a l r f g y)
  :=
    let I := realised-reflective-span in
    let D := reflective-span-diagram C a l r f g in
    let P : I → U := \ i → hom C (D i) y in
    let A := hom C a y in
    let L := hom C l y in
    let R := hom C r y in
    let Coc := family-cocone I C D y in
    let Sec := (i : I) → P i in
    let Raw := (z : reflective-span-shape) → P (reflective-span-point z) in
    let eval : Coc → Sec := \ c i t → c t i in
    let reassemble : Sec → Coc := \ h t i → h i t in
    let restrict := equiv-comp Coc Sec Raw
      (eval , ((reassemble , \ _ → refl) , (reassemble , \ _ → refl)))
      (equiv-reflective-span-section-at-points funext P) in
    let Left : A → L → U := \ ha hl → (t : Δ¹) → hom C (f t) y[t ≡ 0₂ ↦ ha, t ≡ 1₂ ↦ hl] in
    let Right : A → R → U := \ ha hr → (t : Δ¹) → hom C (g t) y[t ≡ 0₂ ↦ ha, t ≡ 1₂ ↦ hr] in
    let Boundary := Σ (hl : L) , Σ (hr : R) , Σ (ha : A) , product (Left ha hl) (Right ha hr) in
    let split : Raw → Boundary := \ h →
      (h (1₂ , 0₂) , (h (0₂ , 1₂) , (h (0₂ , 0₂) , ((\ t → h (t , 0₂)) , (\ s → h (0₂ , s)))))) in
    let join : Boundary → Raw := \ (hl , (hr , (ha , (u , v)))) (t , s) →
      recOR (s ≡ 0₂ ↦ u t , t ≡ 0₂ ↦ v s) in
    let target := pushout-hom-cocones C seg-C a l r f g y in
    let normalize : (hl : L) → (hr : R) → Equiv (Σ (ha : A) , product (Left ha hl) (Right ha hr))
      (comp-is-segal C seg-C a l y f hl = comp-is-segal C seg-C a r y g hr) :=
      \ hl hr →
        let lhs := comp-is-segal C seg-C a l y f hl in
        let rhs := comp-is-segal C seg-C a r y g hr in
        let Eq := Σ (ha : A) , product (ha = lhs) (ha = rhs) in
        let First := Σ (ha : A) , ha = lhs in
        let Rem : First → U := \ p → first p = rhs in
        let V := total-type First Rem in
        let to-V : Eq → V := \ (ha , (p , q)) → ((ha , p) , q) in
        let from-V : V → Eq := \ ((ha , p) , q) → (ha , (p , q)) in
        equiv-triple-comp (Σ (ha : A) , product (Left ha hl) (Right ha hr)) Eq V (lhs = rhs)
          (total-equiv-family-of-equiv A (\ ha → product (Left ha hl) (Right ha hr))
            (\ ha → product (ha = lhs) (ha = rhs))
            (\ ha → equiv-product-equivs (Left ha hl) (ha = lhs)
              (equiv-span-hom-section-and-composition-equation C seg-C a l y f ha hl)
              (Right ha hr) (ha = rhs)
              (equiv-span-hom-section-and-composition-equation C seg-C a r y g ha hr)))
          (to-V , ((from-V , \ _ → refl) , (from-V , \ _ → refl)))
          (transport-equiv-center-fiber-total-type-is-contr-base First (is-contr-endpoint-based-paths A lhs)
            Rem (lhs , refl)) in
    equiv-triple-comp Coc Raw Boundary target restrict
      (split , ((join , \ _ → refl) , (join , \ _ → refl)))
      (total-equiv-family-of-equiv L
        (\ hl → Σ (hr : R) , Σ (ha : A) , product (Left ha hl) (Right ha hr))
        (\ hl → Σ (hr : R) , comp-is-segal C seg-C a l y f hl = comp-is-segal C seg-C a r y g hr)
        (\ hl → total-equiv-family-of-equiv R
          (\ hr → Σ (ha : A) , product (Left ha hl) (Right ha hr))
          (\ hr → comp-is-segal C seg-C a l y f hl = comp-is-segal C seg-C a r y g hr)
          (normalize hl)))
```


## Orthogonality of the left leg

If precomposition by the right edge is an equivalence, dropping
the right leg and its compatibility equation is an equivalence.
The remaining leg is the canonical left leg of the span colimit.

```rzk
#def realised-span-colimit-legs-commute
  ( funext : FunExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( a l r : C)
  ( f : hom C a l)
  ( g : hom C a r)
  ( c : colimit realised-reflective-span C (reflective-span-diagram C a l r f g))
  : let z := first (first c) in
    comp-is-segal C seg-C a l z f (\ t → second (first c) t reflective-span-left) =
    comp-is-segal C seg-C a r z g (\ t → second (first c) t reflective-span-right)
  :=
    second (second
      (first (equiv-realised-span-cocone-and-leg-equation funext C seg-C a l r f g (first (first c)))
        (second (first c))))

#def is-equiv-precomposition-with-realised-span-colimit-left-leg
  ( funext : FunExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( a l r : C)
  ( f : hom C a l)
  ( g : hom C a r)
  ( c : colimit realised-reflective-span C (reflective-span-diagram C a l r f g))
  ( y : C)
  ( local : is-equiv (hom C r y) (hom C a y) (precomp-is-segal C seg-C a r g y))
  : is-equiv (hom C (first (first c)) y) (hom C l y)
      (precomp-is-segal C seg-C l (first (first c)) (\ t → second (first c) t reflective-span-left) y)
  :=
    let I := realised-reflective-span in
    let D := reflective-span-diagram C a l r f g in
    let H := hom C a y in
    let L := hom C l y in
    let R := hom C r y in
    let X := hom C (first (first c)) y in
    let Y := pushout-hom-cocones C seg-C a l r f g y in
    let F : L → U := \ u → Σ (v : R) , comp-is-segal C seg-C a l y f u = comp-is-segal C seg-C a r y g v in
    let res := precomp-is-segal C seg-C a r g y in
    let contr-F : (u : L) → is-contr (F u) :=
      \ u →
        let z := comp-is-segal C seg-C a l y f u in
        is-contr-equiv-is-contr (fib R H res z) (F u)
          (total-equiv-family-of-equiv R (\ v → res v = z) (\ v → z = res v)
            (\ v → equiv-rev H (res v) z))
          (is-contr-map-is-equiv R H res local z) in
    let rep := second (representing-element-family-cocone-colimit funext I C seg-C D c) y in
    let convert := equiv-realised-span-cocone-and-leg-equation funext C seg-C a l r f g y in
    let restrict := equiv-comp X (family-cocone I C D y) Y rep convert in
    let first-leg : X → L := \ h → first (first restrict h) in
    let canonical := precomp-is-segal C seg-C l (first (first c)) (\ t → second (first c) t reflective-span-left) y in
    is-equiv-rev-homotopy X L first-leg canonical
      (\ h → colimit-representing-map-evaluates-at-leg funext I C seg-C D c y h reflective-span-left)
      (is-equiv-comp X Y L (first restrict) (second restrict)
        (\ w → first w) (is-equiv-projection-total-type-is-contr-fiber L F contr-F))
```


## The chosen reflective sequence

The leg out of \(x\) is local on targets whose right-adjoint
image lies in the image of the reflector's right adjoint.
The other leg also supplies a factorisation of \(R(x\to Sx)\)
through the reflected object \(VG(Rx)\).

```rzk
#section realised-reflective-step-locality

#variables D X Y : U
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-D : is-segal D
#variable seg-X : is-segal X
#variable seg-Y : is-segal Y
#variable F : D → X
#variable R : X → D
#variable G : D → Y
#variable V : Y → D
#variable adj-F : is-transposing-adj D X F R
#variable adj-G : is-transposing-adj D Y G V

#def realised-reflective-step-right-adjoint-factor
  uses (D X Y F R G V adj-F adj-G)
  ( x : X)
  ( c : colimit realised-reflective-span X (reflective-step-span D X Y F R G V adj-F adj-G x))
  : hom D (V (G (R x))) (R (first (first c)))
  :=
    first (adj-F (V (G (R x))) (first (first c))) (\ t → second (first c) t reflective-span-right)

#def realised-reflective-step-factors-after-right-adjoint
  uses (D X Y funext seg-D seg-X F R G V adj-F adj-G)
  ( x : X)
  ( c : colimit realised-reflective-span X (reflective-step-span D X Y F R G V adj-F adj-G x))
  : comp-is-segal D seg-D (R x) (V (G (R x))) (R (first (first c)))
      (transposing-unit-component D Y G V adj-G (R x)) (realised-reflective-step-right-adjoint-factor x c) =
    ap-hom X D R x (first (first c)) (\ t → second (first c) t reflective-span-left)
  :=
    let left := reflective-step-counit D X F R adj-F x in
    let right := reflective-step-image-of-unit D X Y F G R V adj-G x in
    let q := first (first c) in
    let l : hom X x q := \ t → second (first c) t reflective-span-left in
    let r : hom X (F (V (G (R x)))) q := \ t → second (first c) t reflective-span-right in
    reflective-pushout-step-factors-after-right-adjoint D X Y seg-D seg-X F G R V adj-F adj-G x q l r
      (realised-span-colimit-legs-commute funext X seg-X (F (R x)) x (F (V (G (R x)))) left right c)

#def is-equiv-precomposition-with-realised-reflective-step
  uses (D X Y funext seg-D seg-X seg-Y F R G V adj-F adj-G)
  ( x : X)
  ( c : colimit realised-reflective-span X (reflective-step-span D X Y F R G V adj-F adj-G x))
  ( b : X)
  ( y : Y)
  ( local-b : R b = V y)
  ( full : is-equiv (hom Y (G (R x)) y) (hom D (V (G (R x))) (V y)) (ap-hom Y D V (G (R x)) y))
  : is-equiv (hom X (first (first c)) b) (hom X x b)
      (precomp-is-segal X seg-X x (first (first c)) (\ t → second (first c) t reflective-span-left) b)
  :=
    let a := R x in
    let d := V (G a) in
    let u := transposing-unit-component D Y G V adj-G a in
    let local : is-equiv (hom D d (R b)) (hom D a (R b)) (precomp-is-segal D seg-D a d u (R b)) :=
      transport-rev D (\ z → is-equiv (hom D d z) (hom D a z) (precomp-is-segal D seg-D a d u z))
        (R b) (V y) local-b
        (is-equiv-precomposition-with-reflective-unit D Y seg-D seg-Y G V adj-G a y full) in
    is-equiv-precomposition-with-realised-span-colimit-left-leg funext X seg-X
      (F a) x (F d) (reflective-step-counit D X F R adj-F x)
      (reflective-step-image-of-unit D X Y F G R V adj-G x) c b
      (is-equiv-precomposition-under-left-adjoint D X seg-D seg-X F R adj-F a d u b local)

#variable choose-step : (x : X) → colimit realised-reflective-span X
  (reflective-step-span D X Y F R G V adj-F adj-G x)
#variable initial : X

#def realised-reflective-sequential-colimit-local-universal
  uses (D X Y funext extext seg-D seg-X seg-Y F R G V adj-F adj-G choose-step initial)
  ( c : colimit realised-walking-sequence X (realised-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial))
  ( b : X)
  ( y : Y)
  ( local-b : R b = V y)
  ( full : (a : D) → is-equiv (hom Y (G a) y) (hom D (V (G a)) (V y)) (ap-hom Y D V (G a) y))
  : is-equiv (hom X (first (first c)) b) (hom X initial b)
      (precomp-is-segal X seg-X initial (first (first c))
        (\ t → second (first c) t (realised-sequence-stage sequence-zero)) b)
  :=
    let S := cartesian-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial in
    let u := cartesian-reflective-sequence-arrow D X Y F R G V adj-F adj-G choose-step initial in
    realised-sequence-initial-leg-universal-on-local-targets funext extext X seg-X S u c b
      (\ n → is-equiv-precomposition-with-realised-reflective-step
        (S n) (choose-step (S n)) b y local-b (full (R (S n))))

#end realised-reflective-step-locality
```
