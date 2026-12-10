# Suspension and loop adjunction

A suspension is a cofiber of the canonical map into zero, and a loop
object is a fiber of the canonical map out of zero. For chosen squares
at every object, keep the square's chosen nullhomotopy even when both
composites are the same zero map. The two mapping-space comparisons reduce to the
identity type of the zero morphism. Their composite gives a transposing
adjunction. See Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 4.1.6 and Lemmas 2.4.8 and 4.1.7.

```rzk
#lang rzk-1

#section suspension-loop

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def is-suspension-square uses (extext A seg-A z zero-z)
  ( x sx : A)
  : U
  :=
    let zero := zero-morphism A seg-A z zero-z x sx in
    Σ (nullhomotopy : zero = zero) ,
      is-cofiber-square-with-zero-object extext A seg-A x z z sx zero-z
        (first (second zero-z x)) (first (first zero-z sx)) nullhomotopy

#def is-loop-square uses (extext A seg-A z zero-z)
  ( y oy : A)
  : U
  :=
    let zero := zero-morphism A seg-A z zero-z oy y in
    Σ (nullhomotopy : zero = zero) ,
      is-fiber-square-with-zero-object extext A seg-A oy z z y zero-z
        (first (second zero-z oy)) (first (first zero-z y)) nullhomotopy

#def is-transposing-adj-suspension-loop uses (extext A seg-A z zero-z)
  ( S O : A → A)
  ( suspension-squares : (x : A) → is-suspension-square x (S x))
  ( loop-squares : (y : A) → is-loop-square y (O y))
  : is-transposing-adj A A S O
  :=
    \ x y →
      let zero := zero-morphism A seg-A z zero-z x y in
      let to-zero : hom A x z := first (second zero-z x) in
      let from-zero : hom A z y := first (first zero-z y) in
      let left-family : hom A z y → U := \ v →
        comp-is-segal A seg-A x z y to-zero v = zero in
      let right-family : hom A x z → U := \ u →
        comp-is-segal A seg-A x z y u from-zero = zero in
      let left-fiber := Σ (v : hom A z y) , left-family v in
      let right-fiber := Σ (u : hom A x z) , right-family u in
      let zero-loops := zero = zero in
      let suspension := suspension-squares x in
      let loop := loop-squares y in
      let left-to-loops := equiv-comp (hom A (S x) y) left-fiber zero-loops
        (equiv-hom-cofiber-is-cofiber-square extext A seg-A x z z (S x) zero-z
          to-zero (first (first zero-z (S x))) (first suspension) (second suspension) y)
        (equiv-center-fiber-total-type-is-contr-base (hom A z y) (first zero-z y) left-family) in
      let right-to-loops := equiv-comp (hom A x (O y)) right-fiber zero-loops
        (equiv-hom-fiber-is-fiber-square extext A seg-A (O y) z z y zero-z
          (first (second zero-z (O y))) from-zero (first loop) (second loop) x)
        (equiv-center-fiber-total-type-is-contr-base (hom A x z) (second zero-z x) right-family) in
      equiv-comp (hom A (S x) y) zero-loops (hom A x (O y)) left-to-loops
        (inv-equiv (hom A x (O y)) zero-loops right-to-loops)

#end suspension-loop
```
