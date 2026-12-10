# Stable structures with chosen fibers and cofibers

Lurie's *Higher Algebra*, Definition 1.1.1.9, and Cnossen's
*Stable Homotopy Theory and Higher Algebra*, Definition 4.2.1, describe
stability using pointedness, existence of fibers and cofibers, and the
two implications between the universal properties of a single triangle.
Here pointedness and the two existence conditions are given by chosen data.

```rzk
#lang rzk-1

#section chosen-stable-structure

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def has-chosen-fibers uses (extext A seg-A z zero-z)
  : U
  :=
    (x y : A) → (g : hom A x y) →
      Σ (k : A) , Σ (i : hom A k x) ,
      Σ (nullhomotopy : comp-is-segal A seg-A k x y i g = zero-morphism A seg-A z zero-z k y) ,
        is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i g nullhomotopy

#def has-chosen-cofibers uses (extext A seg-A z zero-z)
  : U
  :=
    (x y : A) → (f : hom A x y) →
      Σ (q : A) , Σ (g : hom A y q) ,
      Σ (nullhomotopy : comp-is-segal A seg-A x y q f g = zero-morphism A seg-A z zero-z x q) ,
        is-cofiber-square-with-zero-object extext A seg-A x y z q zero-z f g nullhomotopy

#def is-exact-triangle uses (extext A seg-A z zero-z)
  ( x y q : A)
  ( f : hom A x y)
  ( g : hom A y q)
  ( nullhomotopy : comp-is-segal A seg-A x y q f g = zero-morphism A seg-A z zero-z x q)
  : U
  :=
    product
      (is-fiber-square-with-zero-object extext A seg-A x y z q zero-z f g nullhomotopy)
      (is-cofiber-square-with-zero-object extext A seg-A x y z q zero-z f g nullhomotopy)

#def has-chosen-stable-structure uses (extext A seg-A z zero-z)
  : U
  :=
    product has-chosen-fibers
      (product has-chosen-cofibers
        ((x y q : A) → (f : hom A x y) → (g : hom A y q) →
          (nullhomotopy : comp-is-segal A seg-A x y q f g = zero-morphism A seg-A z zero-z x q) →
          let F := is-fiber-square-with-zero-object extext A seg-A x y z q zero-z f g nullhomotopy in
          let C := is-cofiber-square-with-zero-object extext A seg-A x y z q zero-z f g nullhomotopy in
          product (F → C) (C → F)))

#def extend-morphism-to-exact-triangles uses (extext A seg-A z zero-z)
  ( stable : has-chosen-stable-structure)
  ( x y : A)
  ( f : hom A x y)
  : product
      (Σ (k : A) , Σ (i : hom A k x) ,
        Σ (h : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y) ,
          is-exact-triangle k x y i f h)
      (Σ (q : A) , Σ (g : hom A y q) ,
        Σ (h : comp-is-segal A seg-A x y q f g = zero-morphism A seg-A z zero-z x q) ,
          is-exact-triangle x y q f g h)
  :=
    let (k , (i , (fiber-path , fiber-property))) := first stable x y f in
    let (q , (g , (cofiber-path , cofiber-property))) := first (second stable) x y f in
    let agreement := second (second stable) in
    ( (k , (i , (fiber-path , (fiber-property , first (agreement k x y i f fiber-path) fiber-property))))
    , (q , (g , (cofiber-path , (second (agreement x y q f g cofiber-path) cofiber-property , cofiber-property)))))

#end chosen-stable-structure
```
