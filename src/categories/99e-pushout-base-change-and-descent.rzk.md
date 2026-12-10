# Base change and descent for homotopy pushouts

The transverse comparison in descent for pushouts of types uses
the transported fiber on one leg of a span. This module identifies
the pushout of the lifted span with the total type of the glued
family, including the comparison on the two coprojections. It also
computes the pullback of a pushout cocone over a fixed base.
These type-level calculations are used in the pushout descent
argument of [Sattler–Wärn, Lemma 4.4(3)–(5)](https://arxiv.org/pdf/2603.28688#page=14).

```rzk
#lang rzk-1

#section pushout-right-leg-homotopy

#variables A L R : U
#variable left : A → L
#variables right other : A → R
#variable agreement : (a : A) → other a = right a

#def pushout-gluing-from-right-leg-homotopy uses (A L R left right other agreement)
  ( a : A)
  : pushout-left A L R left other (left a) = pushout-right A L R left other (right a)
  :=
    let Q := homotopy-pushout A L R left other in
    let in-left := pushout-left A L R left other in
    let in-right := pushout-right A L R left other in
    concat Q (in-left (left a)) (in-right (other a)) (in-right (right a))
      (pushout-glue A L R left other a)
      (ap R Q (other a) (right a) in-right (agreement a))

#def pushout-map-from-right-leg-homotopy uses (A L R left right other agreement)
  : homotopy-pushout A L R left right → homotopy-pushout A L R left other
  :=
    rec-homotopy-pushout A L R left right (homotopy-pushout A L R left other)
      (pushout-left A L R left other) (pushout-right A L R left other)
      pushout-gluing-from-right-leg-homotopy

#def equiv-cocones-from-right-leg-homotopy uses (A L R left right other agreement)
  ( funext : FunExt)
  ( S : U)
  : Equiv (homotopy-pushout-cocones A L R left other S) (homotopy-pushout-cocones A L R left right S)
  :=
    let K : (A → R) → (R → S) → U :=
      \ leg g → Σ (f : L → S) , (a : A) → f (left a) = g (leg a) in
    total-equiv-family-of-equiv (R → S) (K other) (K right)
      (\ g → total-equiv-family-of-equiv (L → S)
        (\ f → (a : A) → f (left a) = g (other a))
        (\ f → (a : A) → f (left a) = g (right a))
        (\ f → equiv-function-equiv-family funext A
          (\ a → f (left a) = g (other a)) (\ a → f (left a) = g (right a))
          (\ a → equiv-postconcat S (f (left a)) (g (other a)) (g (right a))
            (ap R S (other a) (right a) g (agreement a)))))

#def is-equiv-pushout-map-from-right-leg-homotopy uses (A L R left right other agreement)
  ( funext : FunExt)
  : is-equiv (homotopy-pushout A L R left right) (homotopy-pushout A L R left other)
      pushout-map-from-right-leg-homotopy
  :=
    let P := homotopy-pushout A L R left right in
    let Q := homotopy-pushout A L R left other in
    let compare := pushout-map-from-right-leg-homotopy in
    let in-left := pushout-left A L R left other in
    let in-right := pushout-right A L R left other in
    is-equiv-from-precomposition-tests P Q compare
      (\ S →
        let X := homotopy-pushout-cocones A L R left other S in
        let Y := homotopy-pushout-cocones A L R left right S in
        let to-X := equiv-restrict-to-pushout-cocone funext A L R left other S in
        let to-Y := equiv-restrict-to-pushout-cocone funext A L R left right S in
        let e := equiv-cocones-from-right-leg-homotopy funext S in
        let restrict : (Q → S) → P → S := \ k z → k (compare z) in
        let related : (k : Q → S) → first to-Y (restrict k) = first e (first to-X k) :=
          \ k →
            let p := second (second (first to-Y (restrict k))) in
            let r := second (second (first e (first to-X k))) in
            let family : A → U := \ a → k (in-left (left a)) = k (in-right (right a)) in
            let path : (a : A) → p a = r a :=
              \ a →
                let x := pushout-left A L R left right (left a) in
                let y := pushout-right A L R left right (right a) in
                let x0 := in-left (left a) in
                let x1 := in-right (other a) in
                let x2 := in-right (right a) in
                let cell := pushout-glue A L R left right a in
                let first-edge := pushout-glue A L R left other a in
                let last-edge := ap R Q (other a) (right a) in-right (agreement a) in
                let old := ap P Q x y compare cell in
                let new := pushout-gluing-from-right-leg-homotopy a in
                let H := family a in
                let first-image := ap Q S x0 x1 k first-edge in
                let last-image := ap Q S x1 x2 k last-edge in
                let last-path := ap R S (other a) (right a) (\ z → k (in-right z)) (agreement a) in
                let expanded := concat S (k x0) (k x1) (k x2) first-image last-image in
                let beta := compute-rec-homotopy-pushout-pushout-glue A L R left right Q
                  in-left in-right pushout-gluing-from-right-leg-homotopy a in
                let normalized :=
                  concat H (p a) (ap Q S x0 x2 k old) (ap Q S x0 x2 k new)
                    (ap-comp P Q S x y compare k cell)
                    (ap (x0 = x2) H old new (ap Q S x0 x2 k) beta) in
                triple-concat H (p a) (ap Q S x0 x2 k new) expanded (r a)
                  normalized
                  (ap-concat Q S x0 x1 x2 k first-edge last-edge)
                  (ap (k x1 = k x2) H last-image last-path
                    (\ d → concat S (k x0) (k x1) (k x2) first-image d)
                    (rev-ap-comp R Q S (other a) (right a) in-right k (agreement a))) in
            ap ((a : A) → family a) Y p r
              (\ h → ((\ z → k (in-right z)) , ((\ z → k (in-left z)) , h)))
              (eq-htpy funext A family p r path) in
        is-equiv-right-factor (Q → S) (P → S) Y restrict (first to-Y) (second to-Y)
          (is-equiv-homotopy (Q → S) Y (\ k → first to-Y (restrict k)) (\ k → first e (first to-X k))
            related
            (is-equiv-comp (Q → S) X Y (first to-X) (second to-X) (first e) (second e))))

#end pushout-right-leg-homotopy

#section pushout-base-change

#variable funext : FunExt
#variables A L R T Z : U
#variable left : A → L
#variable right : A → R
#variable f-left : L → T
#variable f-right : R → T
#variable agree : (a : A) → f-left (left a) = f-right (right a)
#variable h : Z → T

#def pushout-base-change-family uses (A L R T Z left right f-left f-right agree h)
  : homotopy-pushout A L R left right → U
  := \ q → fib Z T h (pushout-cocone-map A L R T left right f-left f-right agree q)

#def pushout-base-change-right-leg uses (A L R T Z left right f-left f-right agree h)
  : total-type A (\ a → fib Z T h (f-left (left a))) → total-type R (\ r → fib Z T h (f-right r))
  :=
    \ (a , (z , p)) → (right a , (z , concat T (h z) (f-left (left a)) (f-right (right a)) p (agree a)))

#def pushout-base-change-transport uses (A L R T Z left right f-left f-right agree h)
  ( a : A)
  ( v : fib Z T h (f-left (left a)))
  : transport-for-path-constructor (homotopy-pushout A L R left right) pushout-base-change-family
      (pushout-left A L R left right (left a)) (pushout-right A L R left right (right a))
      (pushout-glue A L R left right a) v = second (pushout-base-change-right-leg (a , v))
  :=
    let Q := homotopy-pushout A L R left right in
    let k := pushout-cocone-map A L R T left right f-left f-right agree in
    let x := pushout-left A L R left right (left a) in
    let y := pushout-right A L R left right (right a) in
    let p := pushout-glue A L R left right a in
    let C := pushout-base-change-family in
    let pack : (e : k x = k y) → C y := \ e →
      (first v , concat T (h (first v)) (k x) (k y) (second v) e) in
    let move : transport-for-path-constructor Q C x y p v = pack (ap Q T x y k p) :=
      ind-path Q x
        (\ y' q → transport-for-path-constructor Q C x y' q v =
          (first v , concat T (h (first v)) (k x) (k y') (second v) (ap Q T x y' k q))) refl y p in
    concat (C y) (transport-for-path-constructor Q C x y p v) (pack (ap Q T x y k p)) (pack (agree a))
      move
      (ap (k x = k y) (C y) (ap Q T x y k p) (agree a) pack
        (compute-rec-homotopy-pushout-pushout-glue A L R left right T f-left f-right agree a))

#def equiv-pushout-after-base-change uses (funext A L R T Z left right f-left f-right agree h)
  : Equiv
      (homotopy-pushout (total-type A (\ a → fib Z T h (f-left (left a))))
        (total-type L (\ l → fib Z T h (f-left l))) (total-type R (\ r → fib Z T h (f-right r)))
        (\ (a , v) → (left a , v)) pushout-base-change-right-leg)
      (total-type (homotopy-pushout A L R left right) pushout-base-change-family)
  :=
    let C := pushout-base-change-family in
    let A' := flattening-span A L R left right C in
    let L' := flattening-left A L R left right C in
    let R' := flattening-right A L R left right C in
    let l := flattening-span-left A L R left right C in
    let r := flattening-span-right A L R left right C in
    let s := pushout-base-change-right-leg in
    let P := homotopy-pushout A' L' R' l s in
    let Q := homotopy-pushout A' L' R' l r in
    let T' := total-type (homotopy-pushout A L R left right) C in
    let agreement : (z : A') → r z = s z :=
      \ (a , v) →
        let Y := fib Z T h (f-right (right a)) in
        ap Y R' (second (r (a , v))) (second (s (a , v))) (\ y → (right a , y))
          (pushout-base-change-transport a v) in
    equiv-comp P Q T'
      (pushout-map-from-right-leg-homotopy A' L' R' l s r agreement ,
        is-equiv-pushout-map-from-right-leg-homotopy A' L' R' l s r agreement funext)
      (flattening-comparison A L R left right C ,
        is-equiv-flattening-comparison A L R left right C funext)

#end pushout-base-change
```

## Descent for a cartesian span

The apex family maps by equivalences to the two pulled-back
leg families. A path of types relating these two families at
each apex point, together with its transport law, is explicit
input. These data glue the families over the pushout of the
bases. The pushout of the three original total types is
equivalent to the glued total type.

```rzk
#section pushout-family-descent

#variables A L R : U
#variable left : A → L
#variable right : A → R
#variable P : A → U
#variable C-L : L → U
#variable C-R : R → U
#variable e-left : (a : A) → Equiv (P a) (C-L (left a))
#variable e-right : (a : A) → Equiv (P a) (C-R (right a))
#variable along : (a : A) → C-L (left a) =_{U} C-R (right a)
#variable action : (a : A) → (v : P a) →
  transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) = first (e-right a) v

#def descended-pushout-family uses (A L R left right C-L C-R along)
  : homotopy-pushout A L R left right → U
  := rec-homotopy-pushout A L R left right U C-L C-R along

#def pushout-descent-apex uses (A P) : U := total-type A P
#def pushout-descent-left uses (L C-L) : U := total-type L C-L
#def pushout-descent-right uses (R C-R) : U := total-type R C-R

#def pushout-descent-left-leg uses (A L left P C-L e-left)
  : pushout-descent-apex → pushout-descent-left
  := \ (a , v) → (left a , first (e-left a) v)

#def pushout-descent-right-leg uses (A R right P C-R e-right)
  : pushout-descent-apex → pushout-descent-right
  := \ (a , v) → (right a , first (e-right a) v)

#def pushout-of-descent-totals uses (A L R left right P C-L C-R e-left e-right)
  : U
  :=
    homotopy-pushout pushout-descent-apex pushout-descent-left pushout-descent-right
      pushout-descent-left-leg pushout-descent-right-leg

#def descended-pushout-transport uses (A L R left right P C-L C-R e-left e-right along action)
  ( a : A)
  ( v : P a)
  : transport-for-path-constructor (homotopy-pushout A L R left right) descended-pushout-family
      (pushout-left A L R left right (left a)) (pushout-right A L R left right (right a))
      (pushout-glue A L R left right a) (first (e-left a) v) = first (e-right a) v
  :=
    let Q := homotopy-pushout A L R left right in
    let F := descended-pushout-family in
    let x := pushout-left A L R left right (left a) in
    let y := pushout-right A L R left right (right a) in
    let p := pushout-glue A L R left right a in
    let H := C-R (right a) in
    let u := first (e-left a) v in
    let mapped := ap Q U x y F p in
    let along-name : transport-for-path-constructor Q F x y p u =
      transport U (\ X → X) (F x) (F y) mapped u :=
      ind-path Q x
        (\ y' p' → transport-for-path-constructor Q F x y' p' u =
          transport U (\ X → X) (F x) (F y') (ap Q U x y' F p') u) refl y p in
    let run : (F x =_{U} F y) → H := \ e → transport U (\ X → X) (F x) (F y) e u in
    triple-concat H
      (transport-for-path-constructor Q F x y p u) (run mapped) (run (along a)) (first (e-right a) v)
      along-name
      (ap (F x =_{U} F y) H mapped (along a) run
        (compute-rec-homotopy-pushout-pushout-glue A L R left right U C-L C-R along a))
      (action a v)

#def equiv-pushout-of-descent-totals-and-descended-total
  uses (A L R left right P C-L C-R e-left e-right along action)
  ( funext : FunExt)
  : Equiv pushout-of-descent-totals (total-type (homotopy-pushout A L R left right) descended-pushout-family)
  :=
    let F := descended-pushout-family in
    let A' := flattening-span A L R left right F in
    let L' := pushout-descent-left in
    let R' := pushout-descent-right in
    let l := flattening-span-left A L R left right F in
    let r := flattening-span-right A L R left right F in
    let rename : Equiv pushout-descent-apex A' :=
      total-equiv-family-of-equiv A P (\ a → C-L (left a)) e-left in
    let j : pushout-descent-apex → A' := first rename in
    let transformed : pushout-descent-apex → R' := \ z → r (j z) in
    let agreement : (z : pushout-descent-apex) → transformed z = pushout-descent-right-leg z :=
      \ (a , v) →
        ap (C-R (right a)) R' (second (transformed (a , v))) (first (e-right a) v) (\ w → (right a , w))
          (descended-pushout-transport a v) in
    let P' := homotopy-pushout pushout-descent-apex L' R' pushout-descent-left-leg transformed in
    let Q := homotopy-pushout A' L' R' l r in
    let T := total-type (homotopy-pushout A L R left right) F in
    equiv-triple-comp pushout-of-descent-totals P' Q T
      (pushout-map-from-right-leg-homotopy pushout-descent-apex L' R' pushout-descent-left-leg
        pushout-descent-right-leg transformed agreement ,
        is-equiv-pushout-map-from-right-leg-homotopy pushout-descent-apex L' R' pushout-descent-left-leg
          pushout-descent-right-leg transformed agreement funext)
      (pushout-map-from-apex-map pushout-descent-apex A' L' R' j l r ,
        is-equiv-pushout-map-from-apex-equiv pushout-descent-apex A' L' R' j l r funext (second rename))
      (flattening-comparison A L R left right F ,
        is-equiv-flattening-comparison A L R left right F funext)

#end pushout-family-descent
```

## Pullback squares on the coprojections

The equivalence of total types determines the projection on the
pushout. With this projection, the canonical square on each
coprojection is a homotopy pullback.

```rzk
#def equiv-relative-product-of-a-total-type-and-a-pullback-family
  ( B L : U)
  ( C : B → U)
  ( f : L → B)
  : Equiv (total-type L (\ l → C (f l)))
      (relative-product B (total-type B C) (\ z → first z) L f)
  :=
    let S := total-type L (\ l → C (f l)) in
    let T := relative-product B (total-type B C) (\ z → first z) L f in
    let to-T : S → T := \ (l , v) → (((f l , v) , l) , refl) in
    let from-T : T → S := \ (((b , v) , l) , p) → (l , transport B C b (f l) p v) in
    let inverse : (x : T) → to-T (from-T x) = x :=
      \ (((b , v) , l) , p) →
        ind-path-end B (f l)
          (\ b' p' → (v' : C b') → to-T (from-T (((b' , v') , l) , p')) = (((b' , v') , l) , p'))
          (\ _ → refl) b p v in
    (to-T , ((from-T , \ _ → refl) , (from-T , inverse)))

#def is-equiv-gap-from-pullback-family-and-equivalent-total
  ( B L E : U)
  ( C : B → U)
  ( f : L → B)
  ( e : Equiv E (total-type B C))
  ( t : total-type L (\ l → C (f l)) → E)
  ( compatible : (w : total-type L (\ l → C (f l))) → first e (t w) = (f (first w) , second w))
  : let V := total-type B C in
    let S := total-type L (\ l → C (f l)) in
    let project : V → B := \ v → first v in
    let p : E → B := \ z → project (first e z) in
    let gap := gap-map-comm-square B E p L f S t (\ w → first w)
      (\ w → ap V B (first e (t w)) (f (first w) , second w) project (compatible w)) in
    is-equiv S (relative-product B E p L f) gap
  :=
    let V := total-type B C in
    let S := total-type L (\ l → C (f l)) in
    let project : V → B := \ v → first v in
    let p : E → B := \ z → project (first e z) in
    let Q := relative-product B E p L f in
    let T := relative-product B V project L f in
    let e-prod := equiv-product-equivs E V e L L (equiv-identity L) in
    let compare := equiv-total-pullback-is-equiv (product E L) (product V L)
      (first e-prod) (second e-prod) (\ (v , l) → project v = f l) in
    let model := equiv-relative-product-of-a-total-type-and-a-pullback-family B L C f in
    let gap : S → Q := gap-map-comm-square B E p L f S t (\ w → first w)
      (\ w → ap V B (first e (t w)) (f (first w) , second w) project (compatible w)) in
    let agree : (w : S) → first compare (gap w) = first model w :=
      \ (l , z) →
        ind-path-end V (f l , z)
          (\ v d → ((v , l) , ap V B v (f l , z) project d) =_{T} first model (l , z))
          refl (first e (t (l , z))) (compatible (l , z)) in
    is-equiv-right-factor S Q T gap (first compare) (second compare)
      (is-equiv-homotopy S T (\ w → first compare (gap w)) (first model) agree (second model))

#section cartesian-pushout-coprojections

#variables A L R : U
#variable left : A → L
#variable right : A → R
#variable P : A → U
#variable C-L : L → U
#variable C-R : R → U
#variable e-left : (a : A) → Equiv (P a) (C-L (left a))
#variable e-right : (a : A) → Equiv (P a) (C-R (right a))
#variable along : (a : A) → C-L (left a) =_{U} C-R (right a)
#variable action : (a : A) → (v : P a) →
  transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) = first (e-right a) v
#variable funext : FunExt

#def pushout-of-descent-totals-projection uses (A L R left right P C-L C-R e-left e-right along action funext)
  : pushout-of-descent-totals A L R left right P C-L C-R e-left e-right → homotopy-pushout A L R left right
  :=
    \ z → first (first (equiv-pushout-of-descent-totals-and-descended-total
      A L R left right P C-L C-R e-left e-right along action funext) z)

#def is-equiv-gap-of-pushout-descent-left
  uses (A L R left right P C-L C-R e-left e-right along action funext)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let p := pushout-of-descent-totals-projection in
    let f := pushout-left A L R left right in
    is-equiv L' (relative-product B E p L f)
      (gap-map-comm-square B E p L f L' (pushout-left A' L' R' l r) (\ z → first z) (\ _ → refl))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let C := descended-pushout-family A L R left right C-L C-R along in
    let model := equiv-pushout-of-descent-totals-and-descended-total A L R left right P C-L C-R e-left e-right
      along action funext in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    is-equiv-gap-from-pullback-family-and-equivalent-total B L E C (pushout-left A L R left right) model
      (pushout-left (total-type A P) (total-type L C-L) (total-type R C-R) l r) (\ _ → refl)

#def is-equiv-gap-of-pushout-descent-right
  uses (A L R left right P C-L C-R e-left e-right along action funext)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let p := pushout-of-descent-totals-projection in
    let f := pushout-right A L R left right in
    is-equiv R' (relative-product B E p R f)
      (gap-map-comm-square B E p R f R' (pushout-right A' L' R' l r) (\ z → first z) (\ _ → refl))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let C := descended-pushout-family A L R left right C-L C-R along in
    let model := equiv-pushout-of-descent-totals-and-descended-total A L R left right P C-L C-R e-left e-right
      along action funext in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    is-equiv-gap-from-pullback-family-and-equivalent-total B R E C (pushout-right A L R left right) model
      (pushout-right (total-type A P) (total-type L C-L) (total-type R C-R) l r) (\ _ → refl)

#end cartesian-pushout-coprojections
```

## The projection agrees with the pushout cocone

Projecting a gluing path of the total types gives the original
gluing path of the bases. In the comparison above, the extra
path that changes the right leg lies wholly in a fiber.

```rzk
#def projection-of-pair-path-for-constructor-transport
  ( B : U)
  ( C : B → U)
  ( x y : B)
  ( p : x = y)
  ( u : C x)
  : ap (total-type B C) B (x , u) (y , transport-for-path-constructor B C x y p u)
      (\ z → first z) (pair-path-for-constructor-transport B C x y p u) = p
  :=
    ind-path B x
      (\ y' p' →
        ap (total-type B C) B (x , u) (y' , transport-for-path-constructor B C x y' p' u)
          (\ z → first z) (pair-path-for-constructor-transport B C x y' p' u) = p')
      refl y p

#def projection-of-flattened-pushout-glue
  ( A L R : U)
  ( left : A → L)
  ( right : A → R)
  ( C : homotopy-pushout A L R left right → U)
  ( (a , v) : flattening-span A L R left right C)
  : let W := flattened-pushout A L R left right C in
    let B := homotopy-pushout A L R left right in
    let A' := flattening-span A L R left right C in
    let L' := flattening-left A L R left right C in
    let R' := flattening-right A L R left right C in
    let l := flattening-span-left A L R left right C in
    let r := flattening-span-right A L R left right C in
    ap W B (pushout-left A' L' R' l r (l (a , v))) (pushout-right A' L' R' l r (r (a , v)))
      (\ z → first (flattening-comparison A L R left right C z)) (pushout-glue A' L' R' l r (a , v)) =
      pushout-glue A L R left right a
  :=
    let W := flattened-pushout A L R left right C in
    let B := homotopy-pushout A L R left right in
    let V := total-type B C in
    let A' := flattening-span A L R left right C in
    let L' := flattening-left A L R left right C in
    let R' := flattening-right A L R left right C in
    let l := flattening-span-left A L R left right C in
    let r := flattening-span-right A L R left right C in
    let k := flattening-comparison A L R left right C in
    let pr : V → B := \ w → first w in
    let x := pushout-left A' L' R' l r (l (a , v)) in
    let y := pushout-right A' L' R' l r (r (a , v)) in
    let p := pushout-glue A' L' R' l r (a , v) in
    let base-p := pushout-glue A L R left right a in
    let H := first (k x) = first (k y) in
    let path-pair := flattening-path-to-total A L R left right C (a , v) in
    let image := ap W V x y k p in
    triple-concat H (ap W B x y (\ z → pr (k z)) p) (ap V B (k x) (k y) pr image)
      (ap V B (k x) (k y) pr path-pair) base-p
      (ap-comp W V B x y k pr p)
      (ap-eq V B (k x) (k y) pr image path-pair
        (compute-rec-homotopy-pushout-pushout-glue A' L' R' l r V
          (flattening-left-to-total A L R left right C) (flattening-right-to-total A L R left right C)
          (flattening-path-to-total A L R left right C) (a , v)))
      (projection-of-pair-path-for-constructor-transport B C
        (pushout-left A L R left right (left a)) (pushout-right A L R left right (right a)) base-p v)

#section pushout-descent-projection-computation

#variables A L R : U
#variable left : A → L
#variable right : A → R
#variable P : A → U
#variable C-L : L → U
#variable C-R : R → U
#variable e-left : (a : A) → Equiv (P a) (C-L (left a))
#variable e-right : (a : A) → Equiv (P a) (C-R (right a))
#variable along : (a : A) → C-L (left a) =_{U} C-R (right a)
#variable action : (a : A) → (v : P a) →
  transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) = first (e-right a) v
#variable funext : FunExt

#def pushout-cocone-of-stage-projections uses (A L R left right P C-L C-R e-left e-right)
  : pushout-of-descent-totals A L R left right P C-L C-R e-left e-right → homotopy-pushout A L R left right
  :=
    rec-homotopy-pushout (total-type A P) (total-type L C-L) (total-type R C-R)
      (pushout-descent-left-leg A L left P C-L e-left) (pushout-descent-right-leg A R right P C-R e-right)
      (homotopy-pushout A L R left right)
      (\ z → pushout-left A L R left right (first z))
      (\ z → pushout-right A L R left right (first z))
      (\ z → pushout-glue A L R left right (first z))

#def descended-pushout-projection-agrees-with-cocone
  uses (A L R left right P C-L C-R e-left e-right along action funext)
  ( w : pushout-of-descent-totals A L R left right P C-L C-R e-left e-right)
  : pushout-of-descent-totals-projection A L R left right P C-L C-R e-left e-right along action funext w =
    pushout-cocone-of-stage-projections w
  :=
    let B := homotopy-pushout A L R left right in
    let C := descended-pushout-family A L R left right C-L C-R along in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let Q := homotopy-pushout A' L' R' l r in
    let X := flattening-span A L R left right C in
    let apex : A' → X := \ (a , u) → (a , first (e-left a) u) in
    let l-X := flattening-span-left A L R left right C in
    let r-X := flattening-span-right A L R left right C in
    let r' : A' → R' := \ z → r-X (apex z) in
    let W := homotopy-pushout A' L' R' l r' in
    let Y := flattened-pushout A L R left right C in
    let agreement : (z : A') → r' z = r z :=
      \ (a , v) →
        ap (C-R (right a)) R' (second (r' (a , v))) (second (r (a , v))) (\ y → (right a , y))
          (descended-pushout-transport A L R left right P C-L C-R e-left e-right along action a v) in
    let k := pushout-map-from-right-leg-homotopy A' L' R' l r r' agreement in
    let m := pushout-map-from-apex-map A' X L' R' apex l-X r-X in
    let pr : Y → B := \ z → first (flattening-comparison A L R left right C z) in
    let descent : Q → B := \ z → pr (m (k z)) in
    let cocone := pushout-cocone-of-stage-projections in
    let in-left := pushout-left A' L' R' l r in
    let in-right := pushout-right A' L' R' l r in
    let cocone-left := \ (z : L') → pushout-left A L R left right (first z) in
    let cocone-right := \ (z : R') → pushout-right A L R left right (first z) in
    let cocone-glue := \ (z : A') → pushout-glue A L R left right (first z) in
    let path : (z : A') →
      ap Q B (in-left (l z)) (in-right (r z)) descent (pushout-glue A' L' R' l r z) = cocone-glue z :=
      \ (a , v) →
        let z : A' := (a , v) in
        let x := in-left (l z) in
        let y := in-right (r z) in
        let p := pushout-glue A' L' R' l r z in
        let wl := pushout-left A' L' R' l r' in
        let wr := pushout-right A' L' R' l r' in
        let mid := wr (r' z) in
        let p0 := pushout-glue A' L' R' l r' z in
        let p1 := ap R' W (r' z) (r z) wr (agreement z) in
        let combined := concat W (k x) mid (k y) p0 p1 in
        let next : W → B := \ w → pr (m w) in
        let H := descent x = descent y in
        let ap-k := ap Q W x y k p in
        let base-p := cocone-glue z in
        let next0 := ap W B (k x) mid next p0 in
        let next1 := ap W B mid (k y) next p1 in
        let to-combined :=
          concat H (ap Q B x y descent p) (ap W B (k x) (k y) next ap-k) (ap W B (k x) (k y) next combined)
            (ap-comp Q W B x y k next p)
            (ap-eq W B (k x) (k y) next ap-k combined
              (compute-rec-homotopy-pushout-pushout-glue A' L' R' l r W wl wr
                (pushout-gluing-from-right-leg-homotopy A' L' R' l r r' agreement) z)) in
        let p0-in-Y := pushout-glue X L' R' l-X r-X (apex z) in
        let next0-is-base : next0 = base-p :=
          triple-concat H next0 (ap Y B (m (k x)) (m mid) pr (ap W Y (k x) mid m p0))
            (ap Y B (m (k x)) (m mid) pr p0-in-Y) base-p
            (ap-comp W Y B (k x) mid m pr p0)
            (ap-eq Y B (m (k x)) (m mid) pr (ap W Y (k x) mid m p0) p0-in-Y
              (compute-rec-homotopy-pushout-pushout-glue A' L' R' l r' Y
                (pushout-left X L' R' l-X r-X) (pushout-right X L' R' l-X r-X)
                (\ w → pushout-glue X L' R' l-X r-X (apex w)) z))
            (projection-of-flattened-pushout-glue A L R left right C (apex z)) in
        let last-b := pushout-right A L R left right (right a) in
        let Yfiber := C-R (right a) in
        let u := second (r' z) in
        let w := second (r z) in
        let tr := descended-pushout-transport A L R left right P C-L C-R e-left e-right along action a v in
        let pair-up : Yfiber → R' := \ s → (right a , s) in
        let constant-path : ap Yfiber B u w (\ _ → last-b) tr = refl_{last-b : B} :=
          ind-path Yfiber u (\ w' tr' → ap Yfiber B u w' (\ _ → last-b) tr' = refl_{last-b : B}) refl w tr in
        let next1-is-refl : next1 = refl_{last-b : B} :=
          triple-concat (last-b = last-b) next1 (ap R' B (r' z) (r z) cocone-right (agreement z))
            (ap Yfiber B u w (\ _ → last-b) tr) refl
            (rev-ap-comp R' W B (r' z) (r z) wr next (agreement z))
            (rev-ap-comp Yfiber R' B u w pair-up cocone-right tr)
            constant-path in
        triple-concat H (ap Q B x y descent p) (ap W B (k x) (k y) next combined)
          (concat B (descent x) last-b last-b next0 next1) base-p
          to-combined (ap-concat W B (k x) mid (k y) next p0 p1)
          (concat H (concat B (descent x) last-b last-b next0 next1) next0 base-p
            (ap (last-b = last-b) H next1 refl (concat B (descent x) last-b last-b next0) next1-is-refl)
            next0-is-base) in
    let agree : (w : Q) → descent w = cocone w :=
      ind-homotopy-pushout A' L' R' l r (\ w → descent w = cocone w)
        (\ _ → refl) (\ _ → refl)
        (\ z →
          let x := in-left (l z) in
          let y := in-right (r z) in
          let p := pushout-glue A' L' R' l r z in
          let H := descent x = descent y in
          let h0 := ap Q B x y descent p in
          let h1 := ap Q B x y cocone p in
          let beta := compute-rec-homotopy-pushout-pushout-glue A' L' R' l r B cocone-left cocone-right cocone-glue z in
          pathover-of-pointwise-equality Q B descent cocone x y p refl refl
            (triple-concat H h0 (cocone-glue z) h1 (concat B (descent x) (descent x) (descent y) refl h1)
              (path z) (rev H h1 (cocone-glue z) beta)
              (rev H (concat B (descent x) (descent x) (descent y) refl h1) h1
                (left-unit-concat B (descent x) (descent y) h1)))) in
    agree w

#end pushout-descent-projection-computation
```

## Pullback squares for the canonical projection

The homotopy of projections is reflexivity on each coprojection,
so the pullback calculation also gives the gap map for the pushout
cocone of the stage projections.

```rzk
#def equiv-relative-product-from-homotopy-of-first-map
  ( B E X : U)
  ( p q : E → B)
  ( f : X → B)
  ( agree : (e : E) → p e = q e)
  : Equiv (relative-product B E p X f) (relative-product B E q X f)
  :=
    total-equiv-family-of-equiv (product E X)
      (\ (e , x) → p e = f x) (\ (e , x) → q e = f x)
      (\ (e , x) → equiv-preconcat B (q e) (p e) (f x) (rev B (p e) (q e) (agree e)))

#section cartesian-canonical-pushout-cocone

#variables A L R : U
#variable left : A → L
#variable right : A → R
#variable P : A → U
#variable C-L : L → U
#variable C-R : R → U
#variable e-left : (a : A) → Equiv (P a) (C-L (left a))
#variable e-right : (a : A) → Equiv (P a) (C-R (right a))
#variable along : (a : A) → C-L (left a) =_{U} C-R (right a)
#variable action : (a : A) → (v : P a) →
  transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) = first (e-right a) v
#variable funext : FunExt

#def is-equiv-gap-of-canonical-pushout-descent-left
  uses (A L R left right P C-L C-R e-left e-right along action funext)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f := pushout-left A L R left right in
    is-equiv L' (relative-product B E q L f)
      (gap-map-comm-square B E q L f L' (pushout-left A' L' R' l r) (\ z → first z) (\ _ → refl))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let t := pushout-left A' L' R' l r in
    let p := pushout-of-descent-totals-projection A L R left right P C-L C-R e-left e-right along action funext in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f := pushout-left A L R left right in
    let compare := equiv-relative-product-from-homotopy-of-first-map B E L p q f
      (descended-pushout-projection-agrees-with-cocone A L R left right P C-L C-R e-left e-right along action funext) in
    is-equiv-comp L' (relative-product B E p L f) (relative-product B E q L f)
      (gap-map-comm-square B E p L f L' t (\ z → first z) (\ _ → refl))
      (is-equiv-gap-of-pushout-descent-left A L R left right P C-L C-R e-left e-right along action funext)
      (first compare) (second compare)

#def is-equiv-gap-of-canonical-pushout-descent-right
  uses (A L R left right P C-L C-R e-left e-right along action funext)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f := pushout-right A L R left right in
    is-equiv R' (relative-product B E q R f)
      (gap-map-comm-square B E q R f R' (pushout-right A' L' R' l r) (\ z → first z) (\ _ → refl))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let t := pushout-right A' L' R' l r in
    let p := pushout-of-descent-totals-projection A L R left right P C-L C-R e-left e-right along action funext in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f := pushout-right A L R left right in
    let compare := equiv-relative-product-from-homotopy-of-first-map B E R p q f
      (descended-pushout-projection-agrees-with-cocone A L R left right P C-L C-R e-left e-right along action funext) in
    is-equiv-comp R' (relative-product B E p R f) (relative-product B E q R f)
      (gap-map-comm-square B E p R f R' t (\ z → first z) (\ _ → refl))
      (is-equiv-gap-of-pushout-descent-right A L R left right P C-L C-R e-left e-right along action funext)
      (first compare) (second compare)

#end cartesian-canonical-pushout-cocone
```
