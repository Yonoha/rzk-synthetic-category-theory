# The actual representable fiber classifier by absorption

For a specified commutative square with a zero corner, the representable
classifier of a test arrow has the usual composite with the supplied fiber leg as its
first coordinate. Its path coordinate is given by the actual Segal
associator, whiskering the supplied nullhomotopy, and canonical
precomposition absorption. See Cnossen, Definitions 1.3.13 and 4.1.5
and Theorem 4.2.2.

```rzk
#lang rzk-1

#def transport-fiber-over-target-computation
  ( S D W : U)
  ( target : S → W)
  ( f : D → W)
  ( s s' : S)
  ( r : s = s')
  ( u : D)
  ( p : f u = target s)
  : transport S (\ v → fib D W f (target v)) s s' r (u , p) =
    (u , concat W (f u) (target s) (target s') p (ap S W s s' target r))
  :=
    ind-path S s
      (\ v q → transport S (\ v' → fib D W f (target v')) s v q (u , p) =
        (u , concat W (f u) (target s) (target v) p (ap S W s v target q)))
      refl s' r

#section compute-representable-fiber-classifier

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y
#def classify-hom-of-zero-square-by-absorption uses (extext A seg-A k x z y zero-z i f null)
  ( t : A)
  ( h : hom A t k)
  : let W := hom A t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let pre := comp-is-segal A seg-A t k y h in
    let u := comp-is-segal A seg-A t k x h i in
    let zero-ky := zero-morphism A seg-A z zero-z k y in
    let zero-ty := zero-morphism A seg-A z zero-z t y in
    let composite := comp-is-segal A seg-A k x y i f in
    classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null t h =
      (u , triple-concat W (post u) (pre composite) (pre zero-ky) zero-ty
        (associative-is-segal extext A seg-A t k x y h i f)
        (ap (hom A k y) W composite zero-ky pre null)
        (precompose-zero-morphism extext A seg-A z zero-z t k y h))
  :=
    let S := hom A t z in
    let D := hom A t x in
    let W := hom A t y in
    let V := hom A k y in
    let t-zero := second zero-z t in
    let out := first (first zero-z y) in
    let into-zero := first (second zero-z k) in
    let post := postcomp-is-segal A seg-A x y f t in
    let pre := comp-is-segal A seg-A t k y h in
    let target := postcomp-is-segal A seg-A z y out t in
    let u := comp-is-segal A seg-A t k x h i in
    let v := comp-is-segal A seg-A t k z h into-zero in
    let center := first t-zero in
    let back := rev S center v (second t-zero v) in
    let canonical-back := all-elements-equal-is-contr S t-zero v center in
    let zero-ty := zero-morphism A seg-A z zero-z t y in
    let zero-ky := zero-morphism A seg-A z zero-z k y in
    let comp := comp-is-segal A seg-A k x y i f in
    let l0 := post u in
    let l1 := pre comp in
    let l2 := pre zero-ky in
    let l3 := target v in
    let top := associative-is-segal extext A seg-A t k x y h i f in
    let middle := ap V W comp zero-ky pre null in
    let bottom := rev-associative-is-segal extext A seg-A t k z y h into-zero out in
    let actual-back := ap S W v center target back in
    let normalized-back := ap S W v center target canonical-back in
    let factor := zero-morphism-factorization A seg-A z zero-z t y v out in
    let absorption := precompose-zero-morphism extext A seg-A z zero-z t k y h in
    let compare-back := concat (l3 = zero-ty) actual-back normalized-back factor
      (ap (v = center) (l3 = zero-ty) back canonical-back (ap S W v center target)
        (all-paths-equal-is-contr S t-zero v center back canonical-back))
      (rev (l3 = zero-ty) factor normalized-back
        (zero-factorization-at-canonical-initial-leg A seg-A z zero-z t y v)) in
    let cone-path := triple-concat W l0 l1 l2 l3 top middle bottom in
    let moved := concat W l0 l3 zero-ty cone-path actual-back in
    let regrouped := concat W l0 l1 zero-ty top
      (concat W l1 l3 zero-ty (concat W l1 l2 l3 middle bottom) actual-back) in
    let right-associated := triple-concat W l0 l1 l2 zero-ty top middle
      (concat W l2 l3 zero-ty bottom actual-back) in
    let normal := triple-concat W l0 l1 l2 zero-ty top middle absorption in
    let paths := triple-concat (l0 = zero-ty) moved regrouped right-associated normal
      (associative-concat W l0 l1 l3 zero-ty top (concat W l1 l2 l3 middle bottom) actual-back)
      (concat-eq-right W l0 l1 zero-ty top
        (concat W l1 l3 zero-ty (concat W l1 l2 l3 middle bottom) actual-back)
        (concat W l1 l2 zero-ty middle (concat W l2 l3 zero-ty bottom actual-back))
        (associative-concat W l1 l2 l3 zero-ty middle bottom actual-back))
      (concat-eq-right W l0 l1 zero-ty top
        (concat W l1 l2 zero-ty middle (concat W l2 l3 zero-ty bottom actual-back))
        (concat W l1 l2 zero-ty middle absorption)
        (concat-eq-right W l1 l2 zero-ty middle
          (concat W l2 l3 zero-ty bottom actual-back) absorption
          (concat-eq-right W l2 l3 zero-ty bottom actual-back factor compare-back))) in
    let F := fib D W post zero-ty in
    let initial := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null t h in
    concat F initial (u , moved) (u , normal)
      (transport-fiber-over-target-computation S D W target post v center back u cone-path)
      (ap (l0 = zero-ty) F moved normal (\ q → (u , q)) paths)

#variable universal : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null

#def equiv-hom-fiber-computation-by-absorption uses (extext A seg-A k x z y zero-z i f null universal)
  ( t : A)
  ( h : hom A t k)
  : let W := hom A t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let pre := comp-is-segal A seg-A t k y h in
    let u := comp-is-segal A seg-A t k x h i in
    let zero-ky := zero-morphism A seg-A z zero-z k y in
    let zero-ty := zero-morphism A seg-A z zero-z t y in
    let composite := comp-is-segal A seg-A k x y i f in
    first (equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t) h =
      (u , triple-concat W (post u) (pre composite) (pre zero-ky) zero-ty
        (associative-is-segal extext A seg-A t k x y h i f)
        (ap (hom A k y) W composite zero-ky pre null)
        (precompose-zero-morphism extext A seg-A z zero-z t k y h))
  := classify-hom-of-zero-square-by-absorption t h

#end compute-representable-fiber-classifier
```
