# Preservation of zero morphisms

A map of Segal types that carries a chosen zero object to a zero object
carries each zero morphism to the zero morphism through the image object.
The image of a Segal composition witness gives the factorization through
that object. For the application to exact functors between stable
categories, see Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Proposition 4.2.5, and Lurie, *Higher Algebra*, Proposition 1.1.4.1.

```rzk
#lang rzk-1

#def ap-hom-zero-morphism
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( F : A → B)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( zero-Fz : is-zero-object B (F z))
  ( x y : A)
  : ( ap-hom A B F x y (zero-morphism A seg-A z zero-z x y))
  = ( zero-morphism B seg-B (F z) zero-Fz (F x) (F y))
  :=
    let to-z : hom A x z := first (second zero-z x) in
    let from-z : hom A z y := first (first zero-z y) in
    let to-Fz := ap-hom A B F x z to-z in
    let from-Fz := ap-hom A B F z y from-z in
    let image := ap-hom A B F x y (zero-morphism A seg-A z zero-z x y) in
    let composite := comp-is-segal B seg-B (F x) (F z) (F y) to-Fz from-Fz in
    concat
      ( hom B (F x) (F y))
      ( image)
      ( composite)
      ( zero-morphism B seg-B (F z) zero-Fz (F x) (F y))
      ( rev (hom B (F x) (F y)) composite image
        ( uniqueness-comp-is-segal B seg-B (F x) (F z) (F y)
          to-Fz from-Fz image
          ( \ t → F (witness-comp-is-segal A seg-A x z y to-z from-z t))))
      ( zero-morphism-factorization B seg-B (F z) zero-Fz (F x) (F y) to-Fz from-Fz)
```
