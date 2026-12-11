# Realizing the pointed boundary in a supplied fiber

An actual supplied fiber represents the homotopy fiber of
postcomposition, including its projection to the source hom type.
The pointed boundary of a representable loop therefore gives an
actual arrow into that fiber. Its image under the representable
equivalence is the precise pair defined by absorption and the loop.
See Cnossen, Definitions 1.3.13, 4.1.5 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def first-transport-fiber-over-target
  ( S D W : U)
  ( target : S → W)
  ( f : D → W)
  ( s s' : S)
  ( r : s = s')
  ( data : fib D W f (target s))
  : first (transport S (\ v → fib D W f (target v)) s s' r data) = first data
  :=
    ind-path S s
      (\ v p → first (transport S (\ u → fib D W f (target u)) s v p data) = first data)
      refl s' r

#section realizable-pointed-fiber-boundary

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y
#variable universal : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null

#def first-equiv-hom-fiber-is-postcomposition uses (extext A seg-A k x z y zero-z i f null universal)
  ( t : A)
  ( h : hom A t k)
  : first (first (equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t) h) =
    comp-is-segal A seg-A t k x h i
  :=
    let S := hom A t z in
    let D := hom A t x in
    let W := hom A t y in
    let to-z := first (second zero-z k) in
    let from-z := first (first zero-z y) in
    let post := postcomp-is-segal A seg-A x y f t in
    let target := postcomp-is-segal A seg-A z y from-z t in
    let cone := restrict-hom-to-pullback-cone extext A seg-A k x z y i to-z f from-z null t h in
    let terminal := second zero-z t in
    let right := first terminal in
    let left := first cone in
    let r := rev S right left (second terminal left) in
    first-transport-fiber-over-target S D W target post left right r (second cone)

#def realize-pointed-boundary-in-fiber uses (extext A seg-A k x z y zero-z i f null universal)
  ( t : A)
  ( q : zero-morphism A seg-A z zero-z t y = zero-morphism A seg-A z zero-z t y)
  : let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorption := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let classify := first (equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t) in
    Σ (lift : hom A t k) ,
      product
        (classify lift = pointed-fiber-boundary D W post zx zy absorption q)
        (comp-is-segal A seg-A t k x lift i = zx)
  :=
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorption := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let F := fib D W post zy in
    let E := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    let point := pointed-fiber-boundary D W post zx zy absorption q in
    let lift := first (inv-equiv (hom A t k) F E) point in
    let pair-eq := inv-equiv-cancel' (hom A t k) F E point in
    let projection := first-equiv-hom-fiber-is-postcomposition t lift in
    let composite := comp-is-segal A seg-A t k x lift i in
    let from-classifier := first (first E lift) in
    let comparison := concat D composite from-classifier zx
      (rev D from-classifier composite projection)
      (ap F D (first E lift) point (\ data → first data) pair-eq) in
    (lift , (pair-eq , comparison))

#def realize-chosen-loop-boundary-in-fiber uses (extext A seg-A k x z y zero-z i f null universal)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let oy := first loop in
    let D := hom A oy x in
    let W := hom A oy y in
    let zx := zero-morphism A seg-A z zero-z oy x in
    let zy := zero-morphism A seg-A z zero-z oy y in
    let post := postcomp-is-segal A seg-A x y f oy in
    let absorption := postcompose-zero-morphism extext A seg-A z zero-z oy x y f in
    let classify := first (equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal oy) in
    Σ (lift : hom A oy k) ,
      product
        (classify lift = pointed-fiber-boundary D W post zx zy absorption (first (second loop)))
        (comp-is-segal A seg-A oy k x lift i = zx)
  :=
    let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    realize-pointed-boundary-in-fiber (first loop) (first (second loop))

#end realizable-pointed-fiber-boundary
```
