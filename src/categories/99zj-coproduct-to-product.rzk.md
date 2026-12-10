# The comparison from a coproduct to a product

In a pointed Segal type the two maps out of a binary coproduct, given by
identity on one summand and zero on the other, determine a map into the
binary product. Its diagonal components are identities and the other
components are zero morphisms. This is the comparison used in the
semiadditivity condition preceding Cnossen, *Stable Homotopy Theory and
Higher Algebra*, Lemma 4.2.17.

```rzk
#lang rzk-1

#def restrict-to-binary-coproduct-legs
  ( A : U)
  ( seg-A : is-segal A)
  ( x y coproduct t : A)
  ( in-x : hom A x coproduct)
  ( in-y : hom A y coproduct)
  ( f : hom A coproduct t)
  : product (hom A x t) (hom A y t)
  :=
    ( comp-is-segal A seg-A x coproduct t in-x f
    , comp-is-segal A seg-A y coproduct t in-y f)

#def coproduct-to-product-comparison
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( x y coproduct prod : A)
  ( in-x : hom A x coproduct)
  ( in-y : hom A y coproduct)
  ( pr-x : hom A prod x)
  ( pr-y : hom A prod y)
  ( universal-coproduct : has-binary-coproduct-hom-mapping-property A seg-A x y coproduct in-x in-y)
  ( universal-product : has-binary-product-hom-mapping-property A seg-A prod x y pr-x pr-y)
  : Σ (compare : hom A coproduct prod) ,
      let into-x := comp-is-segal A seg-A coproduct prod x compare pr-x in
      let into-y := comp-is-segal A seg-A coproduct prod y compare pr-y in
      product
        ( restrict-to-binary-coproduct-legs A seg-A x y coproduct x in-x in-y into-x =
          (id-hom A x , zero-morphism A seg-A z zero-z y x))
        ( restrict-to-binary-coproduct-legs A seg-A x y coproduct y in-x in-y into-y =
          (zero-morphism A seg-A z zero-z x y , id-hom A y))
  :=
    let restrict := \ (t : A) → restrict-to-binary-coproduct-legs A seg-A x y coproduct t in-x in-y in
    let x-legs : product (hom A x x) (hom A y x) :=
      (id-hom A x , zero-morphism A seg-A z zero-z y x) in
    let y-legs : product (hom A x y) (hom A y y) :=
      (zero-morphism A seg-A z zero-z x y , id-hom A y) in
    let to-x := first (second (universal-coproduct x)) x-legs in
    let to-y := first (second (universal-coproduct y)) y-legs in
    let x-legs-path := second (second (universal-coproduct x)) x-legs in
    let y-legs-path := second (second (universal-coproduct y)) y-legs in
    let Targets := product (hom A coproduct x) (hom A coproduct y) in
    let targets : Targets := (to-x , to-y) in
    let compare := first (second (universal-product coproduct)) targets in
    let targets-path := second (second (universal-product coproduct)) targets in
    let into-x := comp-is-segal A seg-A coproduct prod x compare pr-x in
    let into-y := comp-is-segal A seg-A coproduct prod y compare pr-y in
    let x-path :=
      ap Targets (hom A coproduct x) (into-x , into-y) targets (\ pair → first pair) targets-path in
    let y-path :=
      ap Targets (hom A coproduct y) (into-x , into-y) targets (\ pair → second pair) targets-path in
    ( compare
    , ( concat (product (hom A x x) (hom A y x)) (restrict x into-x) (restrict x to-x) x-legs
          (ap (hom A coproduct x) (product (hom A x x) (hom A y x)) into-x to-x (restrict x) x-path)
          x-legs-path
      , concat (product (hom A x y) (hom A y y)) (restrict y into-y) (restrict y to-y) y-legs
          (ap (hom A coproduct y) (product (hom A x y) (hom A y y)) into-y to-y (restrict y) y-path)
          y-legs-path))
```
