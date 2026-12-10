# Left and right square exactness

A map that preserves initial objects or one that preserves final objects
takes zero objects to zero objects if the target has a chosen zero.
Conversely, between pointed Segal types a map preserving zero objects
preserves both classes. These facts use the given isomorphisms with the
zero object, and give the left and right square criteria for maps between
chosen bicartesian structures. See Cnossen, *Stable Homotopy Theory and
Higher Algebra*, Proposition 4.2.5, and Lurie, *Higher Algebra*,
Proposition 1.1.4.1.

```rzk
#lang rzk-1

#section left-and-right-square-exactness

#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variable extext : ExtExt

#def preserves-initial-objects-segal-map uses (A B F)
  : U
  := (a : A) → is-initial A a → is-initial B (F a)

#def preserves-final-objects-segal-map uses (A B F)
  : U
  := (a : A) → is-final A a → is-final B (F a)

#def is-right-square-exact-segal-map uses (A B seg-A seg-B F extext)
  : U
  := product preserves-initial-objects-segal-map
      (preserves-pushout-squares-segal-map A B seg-A seg-B F extext)

#def is-left-square-exact-segal-map uses (A B seg-A seg-B F extext)
  : U
  := product preserves-final-objects-segal-map
      (preserves-pullback-squares-segal-map A B seg-A seg-B F extext)

#def ap-iso-segal-map uses (A B seg-A seg-B F)
  ( a a' : A)
  ( (f , f-iso) : Iso A seg-A a a')
  : Iso B seg-B (F a) (F a')
  :=
    ( ap-hom A B F a a' f
    , ap-hom-is-iso-arrow A B seg-A seg-B F a a' f f-iso)

#variable z-A : A
#variable z-B : B
#variable zero-A : is-zero-object A z-A
#variable zero-B : is-zero-object B z-B
#variable stable-A : has-chosen-bicartesian-square-structure extext A seg-A
#variable stable-B : has-chosen-bicartesian-square-structure extext B seg-B

#def iff-square-exact-right-square-exact-segal-map
  uses (A B seg-A seg-B F extext z-A z-B zero-A zero-B stable-A stable-B)
  : product
      (is-square-exact-segal-map A B seg-A seg-B F extext → is-right-square-exact-segal-map)
      (is-right-square-exact-segal-map → is-square-exact-segal-map A B seg-A seg-B F extext)
  :=
    let compare := iff-square-exact-preserves-pushouts-segal-map A B seg-A seg-B F extext stable-A stable-B in
    ( (\ exact →
        let image-zero := first exact z-A zero-A in
        ( (\ a init →
            let source-iso := iso-initial A seg-A z-A a (first zero-A) init in
            first (is-zero-object-iso-is-zero-object extext B seg-B (F z-A) (F a) image-zero
              (ap-iso-segal-map z-A a source-iso)))
        , second (second exact)))
    , (\ (preserve-initial , preserve-pushouts) →
        let preserve-zero : preserves-zero-objects-segal-map A B F := \ a zero-a →
          let target-iso := iso-initial B seg-B z-B (F a) (first zero-B)
            (preserve-initial a (first zero-a)) in
          is-zero-object-iso-is-zero-object extext B seg-B z-B (F a) zero-B target-iso in
        second compare (preserve-zero , preserve-pushouts)))

#def iff-square-exact-left-square-exact-segal-map
  uses (A B seg-A seg-B F extext z-A z-B zero-A zero-B stable-A stable-B)
  : product
      (is-square-exact-segal-map A B seg-A seg-B F extext → is-left-square-exact-segal-map)
      (is-left-square-exact-segal-map → is-square-exact-segal-map A B seg-A seg-B F extext)
  :=
    let compare := iff-square-exact-preserves-pullbacks-segal-map A B seg-A seg-B F extext stable-A stable-B in
    ( (\ exact →
        let image-zero := first exact z-A zero-A in
        ( (\ a final →
            let source-iso := iso-final A seg-A z-A a (second zero-A) final in
            second (is-zero-object-iso-is-zero-object extext B seg-B (F z-A) (F a) image-zero
              (ap-iso-segal-map z-A a source-iso)))
        , first (second exact)))
    , (\ (preserve-final , preserve-pullbacks) →
        let preserve-zero : preserves-zero-objects-segal-map A B F := \ a zero-a →
          let target-iso := iso-final B seg-B z-B (F a) (second zero-B)
            (preserve-final a (second zero-a)) in
          is-zero-object-iso-is-zero-object extext B seg-B z-B (F a) zero-B target-iso in
        second compare (preserve-zero , preserve-pullbacks)))

#end left-and-right-square-exactness
```
