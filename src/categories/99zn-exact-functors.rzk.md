# Exact maps and coherent squares

A map of Segal types sends the supplied path between the two composites
of a square to a path between the composites of its image legs. The two
Segal composition comparisons relate those composites to the images of
the original ones. For categories with chosen bicartesian structures,
preservation of either universal property implies preservation of the
other, with this same image coherence. Square exactness includes
explicit preservation of zero objects. See Cnossen, *Stable Homotopy
Theory and Higher Algebra*, Proposition 4.2.5, and Lurie, *Higher
Algebra*, Proposition 1.1.4.1.

```rzk
#lang rzk-1

#section exact-functors

#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B

#def ap-hom-square-path uses (A B seg-A seg-B F)
  ( x y z t : A)
  ( top : hom A x y)
  ( left : hom A x z)
  ( right : hom A y t)
  ( bottom : hom A z t)
  ( h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom)
  : ( comp-is-segal B seg-B (F x) (F y) (F t) (ap-hom A B F x y top) (ap-hom A B F y t right))
  = ( comp-is-segal B seg-B (F x) (F z) (F t) (ap-hom A B F x z left) (ap-hom A B F z t bottom))
  :=
    let upper := comp-is-segal A seg-A x y t top right in
    let lower := comp-is-segal A seg-A x z t left bottom in
    let image-upper := ap-hom A B F x t upper in
    let image-lower := ap-hom A B F x t lower in
    let image-top := ap-hom A B F x y top in
    let image-left := ap-hom A B F x z left in
    let image-right := ap-hom A B F y t right in
    let image-bottom := ap-hom A B F z t bottom in
    let upper-composite := comp-is-segal B seg-B (F x) (F y) (F t) image-top image-right in
    let lower-composite := comp-is-segal B seg-B (F x) (F z) (F t) image-left image-bottom in
    let upper-compare :=
      uniqueness-comp-is-segal B seg-B (F x) (F y) (F t) image-top image-right image-upper
        (\ s → F (witness-comp-is-segal A seg-A x y t top right s)) in
    let lower-compare :=
      uniqueness-comp-is-segal B seg-B (F x) (F z) (F t) image-left image-bottom image-lower
        (\ s → F (witness-comp-is-segal A seg-A x z t left bottom s)) in
    triple-concat (hom B (F x) (F t)) upper-composite image-upper image-lower lower-composite
      upper-compare
      (ap (hom A x t) (hom B (F x) (F t)) upper lower (ap-hom A B F x t) h)
      (rev (hom B (F x) (F t)) lower-composite image-lower lower-compare)

#def preserves-square-property uses (A B seg-A seg-B F)
  ( P : (x y z t : A) → (top : hom A x y) → (left : hom A x z) →
      (right : hom A y t) → (bottom : hom A z t) →
      (comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom) → U)
  ( Q : (x y z t : B) → (top : hom B x y) → (left : hom B x z) →
      (right : hom B y t) → (bottom : hom B z t) →
      (comp-is-segal B seg-B x y t top right = comp-is-segal B seg-B x z t left bottom) → U)
  : U
  :=
    (x y z t : A) → (top : hom A x y) → (left : hom A x z) →
    (right : hom A y t) → (bottom : hom A z t) →
    (h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom) →
    P x y z t top left right bottom h →
    Q (F x) (F y) (F z) (F t) (ap-hom A B F x y top) (ap-hom A B F x z left)
      (ap-hom A B F y t right) (ap-hom A B F z t bottom)
      (ap-hom-square-path x y z t top left right bottom h)

#def preserves-zero-objects-segal-map uses (A B F)
  : U
  := (z : A) → is-zero-object A z → is-zero-object B (F z)

#variable extext : ExtExt

#def preserves-pullback-squares-segal-map uses (A B seg-A seg-B F extext)
  : U
  := preserves-square-property
      (has-pullback-hom-mapping-property extext A seg-A)
      (has-pullback-hom-mapping-property extext B seg-B)

#def preserves-pushout-squares-segal-map uses (A B seg-A seg-B F extext)
  : U
  := preserves-square-property
      (has-pushout-hom-mapping-property extext A seg-A)
      (has-pushout-hom-mapping-property extext B seg-B)

#def is-square-exact-segal-map uses (A B seg-A seg-B F extext)
  : U
  := product preserves-zero-objects-segal-map
      (product preserves-pullback-squares-segal-map preserves-pushout-squares-segal-map)

#variable stable-A : has-chosen-bicartesian-square-structure extext A seg-A
#variable stable-B : has-chosen-bicartesian-square-structure extext B seg-B

#def iff-preserves-pullback-pushout-squares-segal-map uses (A B seg-A seg-B F extext stable-A stable-B)
  : product
      (preserves-pullback-squares-segal-map → preserves-pushout-squares-segal-map)
      (preserves-pushout-squares-segal-map → preserves-pullback-squares-segal-map)
  :=
    ( (\ preserve x y z t top left right bottom h pushout-A →
        let agree-A := second (second stable-A) x y z t top left right bottom h in
        let agree-B := second (second stable-B) (F x) (F y) (F z) (F t)
          (ap-hom A B F x y top) (ap-hom A B F x z left)
          (ap-hom A B F y t right) (ap-hom A B F z t bottom)
          (ap-hom-square-path x y z t top left right bottom h) in
        first agree-B (preserve x y z t top left right bottom h (second agree-A pushout-A)))
    , (\ preserve x y z t top left right bottom h pullback-A →
        let agree-A := second (second stable-A) x y z t top left right bottom h in
        let agree-B := second (second stable-B) (F x) (F y) (F z) (F t)
          (ap-hom A B F x y top) (ap-hom A B F x z left)
          (ap-hom A B F y t right) (ap-hom A B F z t bottom)
          (ap-hom-square-path x y z t top left right bottom h) in
        second agree-B (preserve x y z t top left right bottom h (first agree-A pullback-A))))

#def iff-square-exact-preserves-pullbacks-segal-map uses (A B seg-A seg-B F extext stable-A stable-B)
  : product
      (is-square-exact-segal-map →
        product preserves-zero-objects-segal-map preserves-pullback-squares-segal-map)
      (product preserves-zero-objects-segal-map preserves-pullback-squares-segal-map →
        is-square-exact-segal-map)
  :=
    ( (\ exact → (first exact , first (second exact)))
    , (\ (zero , pullbacks) →
        (zero , (pullbacks , first iff-preserves-pullback-pushout-squares-segal-map pullbacks))))

#def iff-square-exact-preserves-pushouts-segal-map uses (A B seg-A seg-B F extext stable-A stable-B)
  : product
      (is-square-exact-segal-map →
        product preserves-zero-objects-segal-map preserves-pushout-squares-segal-map)
      (product preserves-zero-objects-segal-map preserves-pushout-squares-segal-map →
        is-square-exact-segal-map)
  :=
    ( (\ exact → (first exact , second (second exact)))
    , (\ (zero , pushouts) →
        (zero , (second iff-preserves-pullback-pushout-squares-segal-map pushouts , pushouts))))

#end exact-functors
```
