# The common-apex square in pushout descent

The pullback comparisons for the two coprojections of a homotopy pushout
are established in `99e-pushout-base-change-and-descent.rzk.md`. At the
common apex, each given fiber equivalence identifies the apex family with
the restriction along the corresponding leg. Each of the two resulting
common-apex squares is a homotopy pullback for the same canonical projection.

This is a component of cartesian descent for pushouts in the type model,
in the setting of the universality of colimits in HTT §6.1.3. For instance,
one can glue two copies of a two-point space along a point and take a
constant two-point family. The common-apex map compares its two-point total
type with the fiber over the gluing point.

```rzk
#lang rzk-1

#def is-equiv-gap-of-canonical-pushout-descent-apex-left
  ( A L R : U)
  ( left : A → L)
  ( right : A → R)
  ( P : A → U)
  ( C-L : L → U)
  ( C-R : R → U)
  ( e-left : (a : A) → Equiv (P a) (C-L (left a)))
  ( e-right : (a : A) → Equiv (P a) (C-R (right a)))
  ( along : (a : A) → C-L (left a) =_{U} C-R (right a))
  ( action : (a : A) → (v : P a) →
    transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) =
      first (e-right a) v)
  ( funext : FunExt)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f : A → B := \ a → pushout-left A L R left right (left a) in
    let t : A' → E := \ z → pushout-left A' L' R' l r (l z) in
    is-equiv A' (relative-product B E q A f)
      (gap-map-comm-square B E q A f A' t (\ z → first z) (\ _ → refl))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let t : A' → E := \ z → pushout-left A' L' R' l r (l z) in
    let p := pushout-of-descent-totals-projection A L R left right P C-L C-R
      e-left e-right along action funext in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f : A → B := \ a → pushout-left A L R left right (left a) in
    let C := descended-pushout-family A L R left right C-L C-R along in
    let model := equiv-pushout-of-descent-totals-and-descended-total
      A L R left right P C-L C-R e-left e-right along action funext in
    let restricted-family : A → U := \ a → C-L (left a) in
    let K := total-type A restricted-family in
    let rename := total-equiv-family-of-equiv A P restricted-family e-left in
    let include-restricted : K → E :=
      \ (a , v) → pushout-left A' L' R' l r (left a , v) in
    let gap-restricted :=
      gap-map-comm-square B E p A f K include-restricted (\ z → first z) (\ _ → refl) in
    let equiv-gap-restricted :=
      is-equiv-gap-from-pullback-family-and-equivalent-total B A E C f model include-restricted
        (\ _ → refl) in
    let gap-p := gap-map-comm-square B E p A f A' t (\ z → first z) (\ _ → refl) in
    let equiv-gap-p := is-equiv-comp A' K (relative-product B E p A f)
      (first rename) (second rename) gap-restricted equiv-gap-restricted in
    let comparison := equiv-relative-product-from-homotopy-of-first-map B E A p q f
      (descended-pushout-projection-agrees-with-cocone
        A L R left right P C-L C-R e-left e-right along action funext) in
    is-equiv-comp A' (relative-product B E p A f) (relative-product B E q A f)
      gap-p equiv-gap-p (first comparison) (second comparison)

#def is-equiv-gap-of-canonical-pushout-descent-apex-right
  ( A L R : U)
  ( left : A → L)
  ( right : A → R)
  ( P : A → U)
  ( C-L : L → U)
  ( C-R : R → U)
  ( e-left : (a : A) → Equiv (P a) (C-L (left a)))
  ( e-right : (a : A) → Equiv (P a) (C-R (right a)))
  ( along : (a : A) → C-L (left a) =_{U} C-R (right a))
  ( action : (a : A) → (v : P a) →
    transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) =
      first (e-right a) v)
  ( funext : FunExt)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f : A → B := \ a → pushout-right A L R left right (right a) in
    let t : A' → E := \ z → pushout-right A' L' R' l r (r z) in
    is-equiv A' (relative-product B E q A f)
      (gap-map-comm-square B E q A f A' t (\ z → first z) (\ _ → refl))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let t : A' → E := \ z → pushout-right A' L' R' l r (r z) in
    let p := pushout-of-descent-totals-projection A L R left right P C-L C-R
      e-left e-right along action funext in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f : A → B := \ a → pushout-right A L R left right (right a) in
    let C := descended-pushout-family A L R left right C-L C-R along in
    let model := equiv-pushout-of-descent-totals-and-descended-total
      A L R left right P C-L C-R e-left e-right along action funext in
    let restricted-family : A → U := \ a → C-R (right a) in
    let K := total-type A restricted-family in
    let rename := total-equiv-family-of-equiv A P restricted-family e-right in
    let include-restricted : K → E :=
      \ (a , v) → pushout-right A' L' R' l r (right a , v) in
    let gap-restricted :=
      gap-map-comm-square B E p A f K include-restricted (\ z → first z) (\ _ → refl) in
    let equiv-gap-restricted :=
      is-equiv-gap-from-pullback-family-and-equivalent-total B A E C f model include-restricted
        (\ _ → refl) in
    let gap-p := gap-map-comm-square B E p A f A' t (\ z → first z) (\ _ → refl) in
    let equiv-gap-p := is-equiv-comp A' K (relative-product B E p A f)
      (first rename) (second rename) gap-restricted equiv-gap-restricted in
    let comparison := equiv-relative-product-from-homotopy-of-first-map B E A p q f
      (descended-pushout-projection-agrees-with-cocone
        A L R left right P C-L C-R e-left e-right along action funext) in
    is-equiv-comp A' (relative-product B E p A f) (relative-product B E q A f)
      gap-p equiv-gap-p (first comparison) (second comparison)
```
