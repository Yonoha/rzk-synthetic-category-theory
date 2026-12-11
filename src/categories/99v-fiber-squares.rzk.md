# Fiber squares and mapping-space fibers

A square in a Segal type consists of four arrows and a specified path
between the two composites. The pullback condition is tested by
mapping into the square from each object. Its comparison map
postcomposes with the two legs and uses associativity to transport
the specified path.

For a fiber square the lower-left object is zero. The test hom type into
zero is contractible, so the homotopy pullback of hom types reduces to
the homotopy fiber of postcomposition over the zero morphism.
This is the representable fiber condition in Lurie's *Higher Algebra*,
Definitions 1.1.1.4 and 1.1.1.6, and Cnossen's *Stable Homotopy Theory
and Higher Algebra*, Definition 4.1.5.

```rzk
#lang rzk-1

#section pullback-hom-mapping-property

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable top-leg : hom A k x
#variable left-leg : hom A k z
#variable right-leg : hom A x y
#variable bottom-leg : hom A z y
#variable commutes : comp-is-segal A seg-A k x y top-leg right-leg =
  comp-is-segal A seg-A k z y left-leg bottom-leg

#def pullback-hom-cones uses (A seg-A x z y right-leg bottom-leg)
  ( t : A)
  : U
  :=
    Σ ( v : hom A t z) ,
      fib (hom A t x) (hom A t y)
        (\ u → comp-is-segal A seg-A t x y u right-leg)
        (comp-is-segal A seg-A t z y v bottom-leg)

#def restrict-hom-to-pullback-cone
  uses (extext A seg-A k x z y top-leg left-leg right-leg bottom-leg commutes)
  ( t : A)
  ( h : hom A t k)
  : pullback-hom-cones t
  :=
    let u := comp-is-segal A seg-A t k x h top-leg in
    let v := comp-is-segal A seg-A t k z h left-leg in
    let composite-right := comp-is-segal A seg-A k x y top-leg right-leg in
    let composite-bottom := comp-is-segal A seg-A k z y left-leg bottom-leg in
    ( v , (u ,
      triple-concat (hom A t y)
        (comp-is-segal A seg-A t x y u right-leg)
        (comp-is-segal A seg-A t k y h composite-right)
        (comp-is-segal A seg-A t k y h composite-bottom)
        (comp-is-segal A seg-A t z y v bottom-leg)
        (associative-is-segal extext A seg-A t k x y h top-leg right-leg)
        (ap (hom A k y) (hom A t y) composite-right composite-bottom
          (\ c → comp-is-segal A seg-A t k y h c) commutes)
        (rev-associative-is-segal extext A seg-A t k z y h left-leg bottom-leg)))

#def has-pullback-hom-mapping-property
  uses (extext A seg-A k x z y top-leg left-leg right-leg bottom-leg commutes)
  : U
  :=
    (t : A) → is-equiv (hom A t k) (pullback-hom-cones t) (restrict-hom-to-pullback-cone t)

#end pullback-hom-mapping-property

#section fiber-square

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y
#variable nullhomotopy : comp-is-segal A seg-A k x y i f =
  zero-morphism A seg-A z zero-z k y

#def is-fiber-square-with-zero-object
  uses (extext A seg-A k x z y zero-z i f nullhomotopy)
  : U
  :=
    has-pullback-hom-mapping-property extext A seg-A k x z y
      i (first (second zero-z k)) f (first (first zero-z y)) nullhomotopy

#def fiber-square-cone-contraction
  uses (A seg-A x z y zero-z f)
  ( t : A)
  : Equiv (pullback-hom-cones A seg-A x z y f (first (first zero-z y)) t)
      (fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
        (zero-morphism A seg-A z zero-z t y))
  :=
    let from-zero : hom A z y := first (first zero-z y) in
    let fiber-over : hom A t z → U := \ v →
      fib (hom A t x) (hom A t y)
        (postcomp-is-segal A seg-A x y f t)
        (comp-is-segal A seg-A t z y v from-zero) in
    equiv-center-fiber-total-type-is-contr-base (hom A t z) (second zero-z t) fiber-over

#def classify-hom-of-zero-square
  uses (extext A seg-A k x z y zero-z i f nullhomotopy)
  ( t : A)
  ( h : hom A t k)
  : fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
      (zero-morphism A seg-A z zero-z t y)
  :=
    first (fiber-square-cone-contraction t)
      (restrict-hom-to-pullback-cone extext A seg-A k x z y
        i (first (second zero-z k)) f (first (first zero-z y)) nullhomotopy t h)

#def iff-fiber-square-and-classifier-equiv
  uses (extext A seg-A k x z y zero-z i f nullhomotopy)
  : product
      (is-fiber-square-with-zero-object →
        (t : A) → is-equiv (hom A t k)
          (fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
            (zero-morphism A seg-A z zero-z t y)) (classify-hom-of-zero-square t))
      (((t : A) → is-equiv (hom A t k)
          (fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
            (zero-morphism A seg-A z zero-z t y)) (classify-hom-of-zero-square t)) →
        is-fiber-square-with-zero-object)
  :=
    let out := first (first zero-z y) in
    let to-zero := first (second zero-z k) in
    let H := \ (t : A) → hom A t k in
    let Cone := \ (t : A) → pullback-hom-cones A seg-A x z y f out t in
    let Fiber := \ (t : A) → fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
      (zero-morphism A seg-A z zero-z t y) in
    let res := restrict-hom-to-pullback-cone extext A seg-A k x z y i to-zero f out nullhomotopy in
    let E := fiber-square-cone-contraction in
    ( (\ square t → is-equiv-comp (H t) (Cone t) (Fiber t) (res t) (square t) (first (E t)) (second (E t)))
    , (\ equiv t → is-equiv-right-factor (H t) (Cone t) (Fiber t) (res t) (first (E t)) (second (E t)) (equiv t)))

#def equiv-hom-fiber-is-fiber-square
  uses (extext A seg-A k x z y zero-z i f nullhomotopy)
  ( is-fiber-square : is-fiber-square-with-zero-object)
  ( t : A)
  : Equiv (hom A t k)
      (fib (hom A t x) (hom A t y)
        (\ u → comp-is-segal A seg-A t x y u f)
        (zero-morphism A seg-A z zero-z t y))
  :=
    (classify-hom-of-zero-square t , first iff-fiber-square-and-classifier-equiv is-fiber-square t)

#end fiber-square
```
