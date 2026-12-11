# Naturality of the canonical zero maps through zero

The prism of the Segal composition triangles compares the naturality
square of the canonical zero maps with the two squares of their factors.
The short square paths lie in contracted hom types. The two end paths
compare a chosen composition triangle with its own long edge and so
are reflexivity. This specializes the actual prism pasting to the
zero-map naturality used in Cnossen, Definition 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section zero-naturality-factorization

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables F G : A → A
#variables x y : A
#variable k : hom A x y

#def zero-composition-prism uses (A seg-A z zero-z F G x y k)
  : Δ²×Δ¹ → A
  :=
    \ ((s , t) , r) → witness-comp-is-segal A seg-A (F (k r)) z (G (k r))
      (first (second zero-z (F (k r)))) (first (first zero-z (G (k r)))) (s , t)

#def zero-naturality-path-from-contractions uses (extext A seg-A z zero-z F G x y k)
  : comp-is-segal A seg-A (F x) (F y) (G y) (ap-hom A A F x y k)
      (zero-morphism A seg-A z zero-z (F y) (G y)) =
    comp-is-segal A seg-A (F x) (G x) (G y)
      (zero-morphism A seg-A z zero-z (F x) (G x)) (ap-hom A A G x y k)
  :=
    let fx := F x in
    let fy := F y in
    let gx := G x in
    let gy := G y in
    let fk := ap-hom A A F x y k in
    let gk := ap-hom A A G x y k in
    let f-zero-x := first (second zero-z fx) in
    let f-zero-y := first (second zero-z fy) in
    let zero-g-x := first (first zero-z gx) in
    let zero-g-y := first (first zero-z gy) in
    let P := zero-composition-prism in
    let path-01 := all-elements-equal-is-contr (hom A fx z) (second zero-z fx)
      (comp-is-segal A seg-A fx fy z fk f-zero-y)
      (comp-is-segal A seg-A fx z z f-zero-x (id-hom A z)) in
    let path-12 := all-elements-equal-is-contr (hom A z gy) (first zero-z gy)
      (comp-is-segal A seg-A z z gy (id-hom A z) zero-g-y)
      (comp-is-segal A seg-A z gx gy zero-g-x gk) in
    prism-pasting-path-with-face-paths extext A seg-A P refl refl path-01 path-12

#def zero-naturality-path-agrees-with-contractions uses (extext A seg-A z zero-z F G x y k)
  : naturality-nat-trans-is-segal A A seg-A F G
      (\ s v → zero-morphism A seg-A z zero-z (F v) (G v) s) x y k =
    zero-naturality-path-from-contractions
  :=
    let fx := F x in
    let fy := F y in
    let gx := G x in
    let gy := G y in
    let fk := ap-hom A A F x y k in
    let gk := ap-hom A A G x y k in
    let f-zero-x := first (second zero-z fx) in
    let f-zero-y := first (second zero-z fy) in
    let zero-g-x := first (first zero-z gx) in
    let zero-g-y := first (first zero-z gy) in
    let P := zero-composition-prism in
    let W := hom A fx gy in
    let lhs := comp-is-segal A seg-A fx fy gy fk (zero-morphism A seg-A z zero-z fy gy) in
    let rhs := comp-is-segal A seg-A fx gx gy (zero-morphism A seg-A z zero-z fx gx) gk in
    let from-start := prism-start-triangle-path A seg-A P in
    let from-end := prism-end-triangle-path A seg-A P in
    let from-01 := prism-square-path-01 A seg-A P in
    let from-12 := prism-square-path-12 A seg-A P in
    let put := prism-pasting-path-with-face-paths extext A seg-A P in
    let L01 := comp-is-segal A seg-A fx fy z fk f-zero-y in
    let R01 := comp-is-segal A seg-A fx z z f-zero-x (id-hom A z) in
    let L12 := comp-is-segal A seg-A z z gy (id-hom A z) zero-g-y in
    let R12 := comp-is-segal A seg-A z gx gy zero-g-x gk in
    let path-01 := all-elements-equal-is-contr (hom A fx z) (second zero-z fx) L01 R01 in
    let path-12 := all-elements-equal-is-contr (hom A z gy) (first zero-z gy) L12 R12 in
    let actual := prism-square-path-02 A seg-A P in
    let pasted := put from-start from-end from-01 from-12 in
    let normalized-start := put refl from-end from-01 from-12 in
    let normalized-ends := put refl refl from-01 from-12 in
    let normalized-01 := put refl refl path-01 from-12 in
    let normalized := put refl refl path-01 path-12 in
    let zx := zero-morphism A seg-A z zero-z fx gx in
    let zy := zero-morphism A seg-A z zero-z fy gy in
    quintuple-concat (lhs = rhs) actual pasted normalized-start normalized-ends normalized-01 normalized
      (rev (lhs = rhs) pasted actual (prism-square-path-agrees-with-pasting extext A seg-A P))
      (ap (zx = zx) (lhs = rhs) from-start refl (\ p → put p from-end from-01 from-12)
        (uniqueness-comp-is-segal-chosen-is-refl A seg-A fx z gx f-zero-x zero-g-x))
      (ap (zy = zy) (lhs = rhs) from-end refl (\ p → put refl p from-01 from-12)
        (uniqueness-comp-is-segal-chosen-is-refl A seg-A fy z gy f-zero-y zero-g-y))
      (ap (L01 = R01) (lhs = rhs) from-01 path-01 (\ p → put refl refl p from-12)
        (all-paths-equal-is-contr (hom A fx z) (second zero-z fx) L01 R01 from-01 path-01))
      (ap (L12 = R12) (lhs = rhs) from-12 path-12 (put refl refl path-01)
        (all-paths-equal-is-contr (hom A z gy) (first zero-z gy) L12 R12 from-12 path-12))

#end zero-naturality-factorization
```
