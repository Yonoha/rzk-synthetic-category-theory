# Representable pullback cones under equivalences

An ambient map sends the two legs of a representable pullback cone and
its commutativity path to those of an image cone. If the ambient map
is an equivalence, it induces an equivalence on these actual cone
types. The proof compares the three maps of representable hom types
and reassociates the path for the cospan comparison. This is the
representable target in the pullback-preservation step of Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Exercise 1.3.11 and
Theorem 4.2.2.

```rzk
#lang rzk-1

#section pullback-cones-under-equivalences

#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variables x z y : A
#variable right : hom A x y
#variable bottom : hom A z y

#def ap-hom-pullback-cone-composition uses (A B seg-A seg-B F)
  ( t a b : A)
  ( f : hom A t a)
  ( g : hom A a b)
  : comp-is-segal B seg-B (F t) (F a) (F b) (ap-hom A B F t a f) (ap-hom A B F a b g) =
    ap-hom A B F t b (comp-is-segal A seg-A t a b f g)
  :=
    uniqueness-comp-is-segal B seg-B (F t) (F a) (F b)
      (ap-hom A B F t a f) (ap-hom A B F a b g)
      (ap-hom A B F t b (comp-is-segal A seg-A t a b f g))
      (\ s → F (witness-comp-is-segal A seg-A t a b f g s))

#def pullback-hom-cones-image uses (A B seg-B F x z y right bottom)
  ( t : A)
  : U
  := pullback-hom-cones B seg-B (F x) (F z) (F y)
      (ap-hom A B F x y right) (ap-hom A B F z y bottom) (F t)

#def ap-pullback-hom-cones uses (A B seg-A seg-B F x z y right bottom)
  ( t : A)
  ( (v , (u , p)) : pullback-hom-cones A seg-A x z y right bottom t)
  : pullback-hom-cones-image t
  :=
    ( ap-hom A B F t z v
    , (ap-hom A B F t x u , ap-hom-square-path A B seg-A seg-B F t x z y u v right bottom p))

#variable extext : ExtExt

#def is-equiv-ap-pullback-hom-cones-is-equiv uses (A B seg-A seg-B F x z y right bottom extext)
  ( F-equiv : is-equiv A B F)
  ( t : A)
  : is-equiv (pullback-hom-cones A seg-A x z y right bottom t)
      (pullback-hom-cones-image t) (ap-pullback-hom-cones t)
  :=
    let left-leg := \ (u : hom A t x) → comp-is-segal A seg-A t x y u right in
    let right-leg := \ (v : hom A t z) → comp-is-segal A seg-A t z y v bottom in
    let left-image := \ (u : hom B (F t) (F x)) →
      comp-is-segal B seg-B (F t) (F x) (F y) u (ap-hom A B F x y right) in
    let right-image := \ (v : hom B (F t) (F z)) →
      comp-is-segal B seg-B (F t) (F z) (F y) v (ap-hom A B F z y bottom) in
    let image-u := ap-hom A B F t x in
    let image-v := ap-hom A B F t z in
    let image-end := ap-hom A B F t y in
    let left-compare := \ (u : hom A t x) → ap-hom-pullback-cone-composition t x y u right in
    let right-compare := \ (v : hom A t z) →
      rev (hom B (F t) (F y)) (right-image (image-v v)) (image-end (right-leg v))
        (ap-hom-pullback-cone-composition t z y v bottom) in
    let source := pullback-hom-cones A seg-A x z y right bottom t in
    let target := pullback-hom-cones-image t in
    let induced := map-homotopy-pullback-of-cospans
      (hom A t x) (hom A t z) (hom A t y)
      (hom B (F t) (F x)) (hom B (F t) (F z)) (hom B (F t) (F y))
      left-leg right-leg left-image right-image image-u image-v image-end left-compare right-compare in
    let induced-equiv := is-equiv-map-homotopy-pullback-of-equivalent-cospans
      (hom A t x) (hom A t z) (hom A t y)
      (hom B (F t) (F x)) (hom B (F t) (F z)) (hom B (F t) (F y))
      left-leg right-leg left-image right-image image-u image-v image-end left-compare right-compare
      (is-equiv-ap-hom-is-equiv extext A B F F-equiv t x)
      (is-equiv-ap-hom-is-equiv extext A B F F-equiv t z)
      (is-equiv-ap-hom-is-equiv extext A B F F-equiv t y) in
    is-equiv-homotopy source target (ap-pullback-hom-cones t) induced
      (\ (v , (u , p)) →
        let H := hom B (F t) (F y) in
        let a0 := left-image (image-u u) in
        let a1 := image-end (left-leg u) in
        let a2 := image-end (right-leg v) in
        let a3 := right-image (image-v v) in
        let p1 := left-compare u in
        let p2 := ap (hom A t y) H (left-leg u) (right-leg v) image-end p in
        let p3 := right-compare v in
        ap (a0 = a3) target
          (triple-concat H a0 a1 a2 a3 p1 p2 p3)
          (concat H a0 a2 a3 (concat H a0 a1 a2 p1 p2) p3)
          (\ q → (image-v v , (image-u u , q)))
          (rev-associative-concat H a0 a1 a2 a3 p1 p2 p3))
      induced-equiv

#end pullback-cones-under-equivalences
```
