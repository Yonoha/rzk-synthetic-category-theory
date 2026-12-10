# Naturality of Segal composition comparison paths

A supplied triangle determines a path from the chosen Segal composite
to its actual diagonal. Applying a map to the triangle gives the
target path. This is the path obtained by following the comparison for
the chosen source triangle and then the image of the original path.
Path induction in the contractible type of composition triangles
controls the specified witness throughout. This is the triangle
calculation for the representable comparison of Cnossen, *Stable
Homotopy Theory and Higher Algebra*, Exercise 1.3.11 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section segal-comparison-naturality

#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variables x y z : A
#variable f : hom A x y
#variable g : hom A y z

#def naturality-uniqueness-comp-is-segal
  uses (A B seg-A seg-B F x y z f g)
  ( h : hom A x z)
  ( triangle : hom2 A x y z f g h)
  : let source-comp := comp-is-segal A seg-A x y z f g in
    let image-f := ap-hom A B F x y f in
    let image-g := ap-hom A B F y z g in
    let image := ap-hom A B F x z in
    let target-comp := comp-is-segal B seg-B (F x) (F y) (F z) image-f image-g in
    uniqueness-comp-is-segal B seg-B (F x) (F y) (F z) image-f image-g (image h) (\ s → F (triangle s)) =
      concat (hom B (F x) (F z)) target-comp (image source-comp) (image h)
        (ap-hom-pullback-cone-composition A B seg-A seg-B F x y z f g)
        (ap (hom A x z) (hom B (F x) (F z)) source-comp h image
          (uniqueness-comp-is-segal A seg-A x y z f g h triangle))
  :=
    let source-hom := hom A x z in
    let target-hom := hom B (F x) (F z) in
    let triangles := hom2 A x y z f g in
    let comparisons := total-type source-hom triangles in
    let source-comp := comp-is-segal A seg-A x y z f g in
    let chosen : comparisons := (source-comp , witness-comp-is-segal A seg-A x y z f g) in
    let image-f := ap-hom A B F x y f in
    let image-g := ap-hom A B F y z g in
    let image := ap-hom A B F x z in
    let target-comp := comp-is-segal B seg-B (F x) (F y) (F z) image-f image-g in
    let canonical := ap-hom-pullback-cone-composition A B seg-A seg-B F x y z f g in
    let comparison-family : (candidate : comparisons) → (chosen = candidate) → U :=
      \ (k , witness) path →
        uniqueness-comp-is-segal B seg-B (F x) (F y) (F z) image-f image-g
          (image k) (\ s → F (witness s)) =
          concat target-hom target-comp (image source-comp) (image k) canonical
            (ap source-hom target-hom source-comp k image
              (first-path-Σ source-hom triangles chosen (k , witness) path)) in
    ind-path comparisons chosen comparison-family refl (h , triangle)
      (homotopy-contraction comparisons (seg-A x y z f g) (h , triangle))

#end segal-comparison-naturality
```
