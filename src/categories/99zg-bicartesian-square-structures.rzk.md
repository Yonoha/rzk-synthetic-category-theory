# Chosen bicartesian square structures

The pullback–pushout formulation of stability requires both kinds of
universal squares and comparison of their universal properties on each
coherent square. For a chosen zero object this supplies the fiber–cofiber
formulation. Restrict the diagrams to those with a zero corner and
transport the remaining incident leg to its canonical value through
the corresponding hom contraction. See Cnossen, *Stable Homotopy
Theory and Higher Algebra*, Theorem 4.2.2 (1) to (2), and Lurie,
*Higher Algebra*, Proposition 1.1.3.4.

```rzk
#lang rzk-1

#section chosen-bicartesian-squares

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A

#def has-chosen-pullback-squares uses (extext A seg-A)
  : U
  :=
    (y z t : A) → (right : hom A y t) → (bottom : hom A z t) →
      Σ (x : A) , Σ (top : hom A x y) , Σ (left : hom A x z) ,
        Σ (h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom) ,
          has-pullback-hom-mapping-property extext A seg-A x y z t top left right bottom h

#def has-chosen-pushout-squares uses (extext A seg-A)
  : U
  :=
    (x y z : A) → (top : hom A x y) → (left : hom A x z) →
      Σ (t : A) , Σ (right : hom A y t) , Σ (bottom : hom A z t) ,
        Σ (h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom) ,
          has-pushout-hom-mapping-property extext A seg-A x y z t top left right bottom h

#def has-chosen-bicartesian-square-structure uses (extext A seg-A)
  : U
  :=
    product has-chosen-pullback-squares
      (product has-chosen-pushout-squares
        ((x y z t : A) → (top : hom A x y) → (left : hom A x z) →
          (right : hom A y t) → (bottom : hom A z t) →
          (h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom) →
          let Pullback := has-pullback-hom-mapping-property extext A seg-A x y z t top left right bottom h in
          let Pushout := has-pushout-hom-mapping-property extext A seg-A x y z t top left right bottom h in
          product (Pullback → Pushout) (Pushout → Pullback)))

#def has-chosen-stable-structure-from-bicartesian-squares uses (extext A seg-A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( squares : has-chosen-bicartesian-square-structure)
  : has-chosen-stable-structure extext A seg-A z zero-z
  :=
    let (pullbacks , (pushouts , agree)) := squares in
    let fibers : has-chosen-fibers extext A seg-A z zero-z :=
      \ y t right →
        let bottom : hom A z t := first (first zero-z t) in
        let (x , (top , (left , witness))) := pullbacks y z t right bottom in
        let canonical-left : hom A x z := first (second zero-z x) in
        let family : hom A x z → U :=
          \ l →
            Σ (h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t l bottom) ,
              has-pullback-hom-mapping-property extext A seg-A x y z t top l right bottom h in
        let canonical-witness :=
          transport (hom A x z) family left canonical-left
            (all-elements-equal-is-contr (hom A x z) (second zero-z x) left canonical-left) witness in
        ( x , (top , canonical-witness)) in
    let cofibers : has-chosen-cofibers extext A seg-A z zero-z :=
      \ x y top →
        let left : hom A x z := first (second zero-z x) in
        let (t , (right , (bottom , witness))) := pushouts x y z top left in
        let canonical-bottom : hom A z t := first (first zero-z t) in
        let family : hom A z t → U :=
          \ b →
            Σ (h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left b) ,
              has-pushout-hom-mapping-property extext A seg-A x y z t top left right b h in
        let canonical-witness :=
          transport (hom A z t) family bottom canonical-bottom
            (all-elements-equal-is-contr (hom A z t) (first zero-z t) bottom canonical-bottom) witness in
        ( t , (right , canonical-witness)) in
    ( fibers
    , ( cofibers
      , \ x y t top right h →
          agree x y z t top (first (second zero-z x)) right (first (first zero-z t)) h))

#end chosen-bicartesian-squares
```
