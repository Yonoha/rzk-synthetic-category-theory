# Cofiber squares and mapping-space fibers

For a cofiber square, the lower-left object is zero. Mapping out of the
square into a test object gives the pushout comparison to a homotopy
pullback of hom types. The type of maps out of zero is contractible,
so the comparison gives the homotopy fiber of precomposition over the
zero morphism. See Lurie, *Higher Algebra*, Definitions 1.1.1.4 and
1.1.1.6, and Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 4.1.5.

```rzk
#lang rzk-1

#section cofiber-square

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables x y z q : A
#variable zero-z : is-zero-object A z
#variable f : hom A x y
#variable g : hom A y q
#variable nullhomotopy : comp-is-segal A seg-A x y q f g =
  zero-morphism A seg-A z zero-z x q

#def is-cofiber-square-with-zero-object
  uses (extext A seg-A x y z q zero-z f g nullhomotopy)
  : U
  :=
    has-pushout-hom-mapping-property extext A seg-A x y z q
      f (first (second zero-z x)) g (first (first zero-z q)) nullhomotopy

#def equiv-hom-cofiber-is-cofiber-square
  uses (extext A seg-A x y z q zero-z f g nullhomotopy)
  ( is-cofiber-square : is-cofiber-square-with-zero-object)
  ( t : A)
  : Equiv (hom A q t)
      (fib (hom A y t) (hom A x t)
        (\ u → comp-is-segal A seg-A x y t f u)
        (zero-morphism A seg-A z zero-z x t))
  :=
    let to-zero : hom A x z := first (second zero-z x) in
    let agreement : hom A y t → hom A z t → U := \ u v →
      comp-is-segal A seg-A x y t f u = comp-is-segal A seg-A x z t to-zero v in
    let cocones := pushout-hom-cocones A seg-A x y z f to-zero t in
    let fiber-over : hom A z t → U := \ v → Σ (u : hom A y t) , agreement u v in
    let reordered-cocones := Σ (v : hom A z t) , fiber-over v in
    equiv-comp (hom A q t) cocones (fiber-over (first (first zero-z t)))
      ( restrict-hom-to-pushout-cocone extext A seg-A x y z q
          f to-zero g (first (first zero-z q)) nullhomotopy t
      , is-cofiber-square t)
      (equiv-comp cocones reordered-cocones (fiber-over (first (first zero-z t)))
        (fubini-Σ (hom A y t) (hom A z t) agreement)
        (equiv-center-fiber-total-type-is-contr-base (hom A z t) (first zero-z t) fiber-over))

#end cofiber-square
```
