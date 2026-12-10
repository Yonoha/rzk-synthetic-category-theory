# Preservation of fiber squares, cofiber squares, and exact triangles

A map that takes the chosen zero object to a zero object sends a
nullsequence to a nullsequence using the induced path on hom types. If
both categories have chosen stable structures, preservation of fiber
squares at this zero corner, preservation of cofiber squares there, and
preservation of exact triangles imply one another. The stability
comparisons at the source and target use the very same nullhomotopies.
This is the zero-corner part of Cnossen, *Stable Homotopy Theory and
Higher Algebra*, Proposition 4.2.5. See also Lurie, *Higher Algebra*,
Definition 1.1.1.9 and Proposition 1.1.4.1.

```rzk
#lang rzk-1

#section preservation-of-exact-triangles

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variable z : A
#variable zero-z : is-zero-object A z
#variable zero-Fz : is-zero-object B (F z)

#def preserves-nullsequence-property uses (A B seg-A seg-B F z zero-z zero-Fz)
  ( P : (x y t : A) → (f : hom A x y) → (g : hom A y t) →
      (comp-is-segal A seg-A x y t f g = zero-morphism A seg-A z zero-z x t) → U)
  ( Q : (x y t : B) → (f : hom B x y) → (g : hom B y t) →
      (comp-is-segal B seg-B x y t f g = zero-morphism B seg-B (F z) zero-Fz x t) → U)
  : U
  :=
    (x y t : A) → (f : hom A x y) → (g : hom A y t) →
      (h : comp-is-segal A seg-A x y t f g = zero-morphism A seg-A z zero-z x t) →
      P x y t f g h →
      Q (F x) (F y) (F t) (ap-hom A B F x y f) (ap-hom A B F y t g)
        (ap-hom-nullhomotopy A B seg-A seg-B F z zero-z zero-Fz x y t f g h)

#def preserves-fiber-squares-with-zero-object uses (extext A B seg-A seg-B F z zero-z zero-Fz)
  : U
  :=
    preserves-nullsequence-property
      (\ x y t f g h → is-fiber-square-with-zero-object extext A seg-A x y z t zero-z f g h)
      (\ x y t f g h → is-fiber-square-with-zero-object extext B seg-B x y (F z) t zero-Fz f g h)

#def preserves-cofiber-squares-with-zero-object uses (extext A B seg-A seg-B F z zero-z zero-Fz)
  : U
  :=
    preserves-nullsequence-property
      (\ x y t f g h → is-cofiber-square-with-zero-object extext A seg-A x y z t zero-z f g h)
      (\ x y t f g h → is-cofiber-square-with-zero-object extext B seg-B x y (F z) t zero-Fz f g h)

#def preserves-exact-triangles uses (extext A B seg-A seg-B F z zero-z zero-Fz)
  : U
  :=
    preserves-nullsequence-property
      (is-exact-triangle extext A seg-A z zero-z)
      (is-exact-triangle extext B seg-B (F z) zero-Fz)

#variable stable-A : has-chosen-stable-structure extext A seg-A z zero-z
#variable stable-B : has-chosen-stable-structure extext B seg-B (F z) zero-Fz

#def iff-preserves-fiber-squares-exact-triangles
  uses (extext A B seg-A seg-B F z zero-z zero-Fz stable-A stable-B)
  : product
      (preserves-fiber-squares-with-zero-object → preserves-exact-triangles)
      (preserves-exact-triangles → preserves-fiber-squares-with-zero-object)
  :=
    ( (\ preserve x y t f g h exact-source →
        let image-f := ap-hom A B F x y f in
        let image-g := ap-hom A B F y t g in
        let image-h := ap-hom-nullhomotopy A B seg-A seg-B F z zero-z zero-Fz x y t f g h in
        let agree-target := second (second stable-B) (F x) (F y) (F t) image-f image-g image-h in
        let fiber-target := preserve x y t f g h (first exact-source) in
        (fiber-target , first agree-target fiber-target))
    , (\ preserve x y t f g h fiber-source →
        let agree-source := second (second stable-A) x y t f g h in
        first (preserve x y t f g h (fiber-source , first agree-source fiber-source))))

#def iff-preserves-cofiber-squares-exact-triangles
  uses (extext A B seg-A seg-B F z zero-z zero-Fz stable-A stable-B)
  : product
      (preserves-cofiber-squares-with-zero-object → preserves-exact-triangles)
      (preserves-exact-triangles → preserves-cofiber-squares-with-zero-object)
  :=
    ( (\ preserve x y t f g h exact-source →
        let image-f := ap-hom A B F x y f in
        let image-g := ap-hom A B F y t g in
        let image-h := ap-hom-nullhomotopy A B seg-A seg-B F z zero-z zero-Fz x y t f g h in
        let agree-target := second (second stable-B) (F x) (F y) (F t) image-f image-g image-h in
        let cofiber-target := preserve x y t f g h (second exact-source) in
        (second agree-target cofiber-target , cofiber-target))
    , (\ preserve x y t f g h cofiber-source →
        let agree-source := second (second stable-A) x y t f g h in
        second (preserve x y t f g h (second agree-source cofiber-source , cofiber-source))))

#end preservation-of-exact-triangles
```
