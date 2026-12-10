# Stability for squares with arbitrary legs at zero

In a Segal type with a chosen stable structure, the comparison between
fibers and cofibers holds for any specified square whose lower-left
object is the chosen zero object. The two arrows incident to zero lie
in contractible hom types. Transporting the comparison for the canonical
arrows gives it for the supplied arrows, with the commutativity path
as an input. This uses the square conditions of Lurie, *Higher Algebra*,
Definition 1.1.1.9, and Cnossen, *Stable Homotopy Theory and Higher
Algebra*, Definition 4.2.1.

```rzk
#lang rzk-1

#def iff-pullback-pushout-at-zero-corner
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( stable : has-chosen-stable-structure extext A seg-A z zero-z)
  ( x y t : A)
  ( top : hom A x y)
  ( right : hom A y t)
  ( left : hom A x z)
  ( bottom : hom A z t)
  ( h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom)
  : product
      ( has-pullback-hom-mapping-property extext A seg-A x y z t top left right bottom h →
        has-pushout-hom-mapping-property extext A seg-A x y z t top left right bottom h)
      ( has-pushout-hom-mapping-property extext A seg-A x y z t top left right bottom h →
        has-pullback-hom-mapping-property extext A seg-A x y z t top left right bottom h)
  :=
    let ToZero := hom A x z in
    let FromZero := hom A z t in
    let Legs := product ToZero FromZero in
    let to-zero : ToZero := first (second zero-z x) in
    let from-zero : FromZero := first (first zero-z t) in
    let agreement : Legs → U :=
      \ (l , b) →
        (p : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t l b) →
        let Pullback := has-pullback-hom-mapping-property extext A seg-A x y z t top l right b p in
        let Pushout := has-pushout-hom-mapping-property extext A seg-A x y z t top l right b p in
        product (Pullback → Pushout) (Pushout → Pullback) in
    let legs-path :=
      concat Legs (to-zero , from-zero) (left , from-zero) (left , bottom)
        ( ap ToZero Legs to-zero left (\ l → (l , from-zero))
          (all-elements-equal-is-contr ToZero (second zero-z x) to-zero left))
        ( ap FromZero Legs from-zero bottom (\ b → (left , b))
          (all-elements-equal-is-contr FromZero (first zero-z t) from-zero bottom)) in
    transport Legs agreement (to-zero , from-zero) (left , bottom) legs-path
      (second (second stable) x y t top right) h
```
