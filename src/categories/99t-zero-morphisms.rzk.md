# Zero morphisms in pointed Segal types

An object is zero when it is both initial and final. In a Segal type with
such an object, any map through it is the zero morphism. Since composition
with an arbitrary arrow still factors through the zero object, the resulting
map is zero as well. These are the zero morphisms used for fiber and cofiber
squares in Lurie's *Higher Algebra*, §1.1.1.

The factorization law uses contractibility of the two hom types, and the
composition laws use `ExtExt` for associativity of Segal composition.
Finite pointed sets give a nontrivial example. The singleton is zero, while
a pointed set with two elements has distinct identity and zero maps.

```rzk
#lang rzk-1

#def is-zero-object
  ( A : U)
  ( z : A)
  : U
  := Σ (initial-z : is-initial A z) , is-final A z

#def zero-morphism
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( x y : A)
  : hom A x y
  :=
    comp-is-segal A seg-A x z y
      ( first (second zero-z x))
      ( first (first zero-z y))

#def zero-morphism-factorization
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( x y : A)
  ( f : hom A x z)
  ( g : hom A z y)
  : ( comp-is-segal A seg-A x z y f g) = (zero-morphism A seg-A z zero-z x y)
  :=
    let to-z : hom A x z := first (second zero-z x) in
    let from-z : hom A z y := first (first zero-z y) in
    concat
      ( hom A x y)
      ( comp-is-segal A seg-A x z y f g)
      ( comp-is-segal A seg-A x z y to-z g)
      ( zero-morphism A seg-A z zero-z x y)
      ( ap (hom A x z) (hom A x y) f to-z
          ( \ h → comp-is-segal A seg-A x z y h g)
          ( all-elements-equal-is-contr (hom A x z) (second zero-z x) f to-z))
      ( ap (hom A z y) (hom A x y) g from-z
          ( \ h → comp-is-segal A seg-A x z y to-z h)
          ( all-elements-equal-is-contr (hom A z y) (first zero-z y) g from-z))

#def precompose-zero-morphism
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( w x y : A)
  ( f : hom A w x)
  : ( comp-is-segal A seg-A w x y f (zero-morphism A seg-A z zero-z x y))
  = ( zero-morphism A seg-A z zero-z w y)
  :=
    let to-z : hom A x z := first (second zero-z x) in
    let from-z : hom A z y := first (first zero-z y) in
    let w-to-z : hom A w z := comp-is-segal A seg-A w x z f to-z in
    concat
      ( hom A w y)
      ( comp-is-segal A seg-A w x y f (zero-morphism A seg-A z zero-z x y))
      ( comp-is-segal A seg-A w z y w-to-z from-z)
      ( zero-morphism A seg-A z zero-z w y)
      ( rev-associative-is-segal extext A seg-A w x z y f to-z from-z)
      ( zero-morphism-factorization A seg-A z zero-z w y w-to-z from-z)

#def postcompose-zero-morphism
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( x y t : A)
  ( g : hom A y t)
  : ( comp-is-segal A seg-A x y t (zero-morphism A seg-A z zero-z x y) g)
  = ( zero-morphism A seg-A z zero-z x t)
  :=
    let to-z : hom A x z := first (second zero-z x) in
    let from-z : hom A z y := first (first zero-z y) in
    let z-to-t : hom A z t := comp-is-segal A seg-A z y t from-z g in
    concat
      ( hom A x t)
      ( comp-is-segal A seg-A x y t (zero-morphism A seg-A z zero-z x y) g)
      ( comp-is-segal A seg-A x z t to-z z-to-t)
      ( zero-morphism A seg-A z zero-z x t)
      ( associative-is-segal extext A seg-A x z y t to-z from-z g)
      ( zero-morphism-factorization A seg-A z zero-z x t to-z z-to-t)
```
