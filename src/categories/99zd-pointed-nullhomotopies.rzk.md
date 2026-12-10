# Transport of nullhomotopies by pointed functors

The induced map on hom types carries a specified path from a composite to
zero to a path between their images. The composition comparison and zero
comparison identify its endpoints with the target composite and target
zero. This is the square coherence needed for the image of a fiber or
cofiber diagram. See Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 4.1.5 and Proposition 4.2.5, and Lurie, *Higher Algebra*,
Definitions 1.1.1.6 and 1.1.1.9 and Proposition 1.1.4.1.

```rzk
#lang rzk-1

#def ap-hom-nullhomotopy
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( F : A → B)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( zero-Fz : is-zero-object B (F z))
  ( x y t : A)
  ( f : hom A x y)
  ( g : hom A y t)
  ( nullhomotopy : comp-is-segal A seg-A x y t f g = zero-morphism A seg-A z zero-z x t)
  : ( comp-is-segal B seg-B (F x) (F y) (F t) (ap-hom A B F x y f) (ap-hom A B F y t g))
  = ( zero-morphism B seg-B (F z) zero-Fz (F x) (F t))
  :=
    let image-f := ap-hom A B F x y f in
    let image-g := ap-hom A B F y t g in
    let composite := comp-is-segal A seg-A x y t f g in
    let zero := zero-morphism A seg-A z zero-z x t in
    let image-composite := ap-hom A B F x t composite in
    let image-zero := ap-hom A B F x t zero in
    triple-concat
      ( hom B (F x) (F t))
      ( comp-is-segal B seg-B (F x) (F y) (F t) image-f image-g)
      ( image-composite)
      ( image-zero)
      ( zero-morphism B seg-B (F z) zero-Fz (F x) (F t))
      ( uniqueness-comp-is-segal B seg-B (F x) (F y) (F t) image-f image-g image-composite
        ( \ s → F (witness-comp-is-segal A seg-A x y t f g s)))
      ( ap (hom A x t) (hom B (F x) (F t)) composite zero (ap-hom A B F x t) nullhomotopy)
      ( ap-hom-zero-morphism A B seg-A seg-B F z zero-z zero-Fz x t)
```
