# The represented loop path by precomposition absorption

For any test arrow into a supplied canonical-leg loop square, its
represented loop is the whiskered nullhomotopy conjugated by the inverse
of the standard precomposition absorption. The comparison uses the
canonical factorization through zero and the Segal associator.
See Cnossen, Definition 4.1.6, Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section represented-loop-path-by-absorption

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables t y oy : A

#def represented-path-loop-arrow-basepoint-is-reverse-absorption uses (extext A seg-A z zero-z t y oy)
  ( h : hom A t oy)
  : let terminal := second zero-z t in
    let zy := first (first zero-z y) in
    let oz := first (second zero-z oy) in
    let hc := comp-is-segal A seg-A t oy z h oz in
    let D := hom A t z in
    let W := hom A t y in
    let H := postcomp-is-segal A seg-A z y zy t in
    let base := zero-morphism A seg-A z zero-z t y in
    let whiskered-zero := comp-is-segal A seg-A t oy y h (zero-morphism A seg-A z zero-z oy y) in
    concat W base (H hc) whiskered-zero
      (ap D W (first terminal) hc H (second terminal hc))
      (associative-is-segal extext A seg-A t oy z y h oz zy) =
      rev W whiskered-zero base (precompose-zero-morphism extext A seg-A z zero-z t oy y h)
  :=
    let terminal := second zero-z t in
    let initial := first zero-z y in
    let u := first terminal in
    let zy := first initial in
    let oz := first (second zero-z oy) in
    let hc := comp-is-segal A seg-A t oy z h oz in
    let D := hom A t z in
    let E := hom A z y in
    let W := hom A t y in
    let H := postcomp-is-segal A seg-A z y zy t in
    let pre := comp-is-segal A seg-A t z y u in
    let base := H u in
    let middle := H hc in
    let target := comp-is-segal A seg-A t oy y h (zero-morphism A seg-A z zero-z oy y) in
    let p := second terminal hc in
    let q := ap D W u hc H p in
    let a := associative-is-segal extext A seg-A t oy z y h oz zy in
    let back := all-elements-equal-is-contr D terminal hc u in
    let q-back := ap D W hc u H back in
    let self := all-elements-equal-is-contr E initial zy zy in
    let factor := zero-morphism-factorization A seg-A z zero-z t y hc zy in
    let factor-reduces := ap (zy = zy) (middle = base) self refl
      (\ r → concat W middle base base q-back (ap E W zy zy pre r))
      (all-paths-equal-is-contr E initial zy zy self refl) in
    let round-trip := concat (base = base) (concat W base middle base q factor)
      (concat W base middle base q q-back) refl
      (ap (middle = base) (base = base) factor q-back (concat W base middle base q) factor-reduces)
      (rev (base = base) refl (concat W base middle base q q-back)
        (ap-of-path-in-contractible-type-composite D W terminal H u hc u refl p back)) in
    let back-factor := rev W middle base factor in
    let q-normalized := right-cancel-concat W base middle base q back-factor factor
      (concat (base = base) (concat W base middle base q factor) refl
        (concat W base middle base back-factor factor) round-trip
        (rev (base = base) (concat W base middle base back-factor factor) refl
          (left-inverse-concat W middle base factor))) in
    let a-back := rev W middle target a in
    let reverse-twice := rev W target middle a-back in
    let q-then-a := concat W base middle target q a in
    let absorbed := concat W target middle base a-back factor in
    triple-concat (base = target) q-then-a
      (concat W base middle target back-factor a)
      (concat W base middle target back-factor reverse-twice)
      (rev W target base absorbed)
      (ap (base = middle) (base = target) q back-factor
        (\ r → concat W base middle target r a) q-normalized)
      (ap (middle = target) (base = target) a reverse-twice
        (concat W base middle target back-factor)
        (rev (middle = target) reverse-twice a (rev-rev W middle target a)))
      (rev (base = target) (rev W target base absorbed)
        (concat W base middle target back-factor reverse-twice)
        (rev-concat W target middle base a-back factor))

#def represented-path-in-loop-square-via-precomposition-absorption uses (extext A seg-A z zero-z t y oy)
  ( null : zero-morphism A seg-A z zero-z oy y = zero-morphism A seg-A z zero-z oy y)
  ( h : hom A t oy)
  : let W := hom A t y in
    let base := zero-morphism A seg-A z zero-z t y in
    let zero-oy-y := zero-morphism A seg-A z zero-z oy y in
    let pre := comp-is-segal A seg-A t oy y h in
    let absorb := precompose-zero-morphism extext A seg-A z zero-z t oy y h in
    represented-path-in-loop-square extext A seg-A z zero-z t y oy null h =
      conjugate-loop-along-path W base (pre zero-oy-y) (rev W (pre zero-oy-y) base absorb)
        (ap (hom A oy y) W zero-oy-y zero-oy-y pre null)
  :=
    let terminal := second zero-z t in
    let zy := first (first zero-z y) in
    let oz := first (second zero-z oy) in
    let hc := comp-is-segal A seg-A t oy z h oz in
    let D := hom A t z in
    let W := hom A t y in
    let H := postcomp-is-segal A seg-A z y zy t in
    let base := H (first terminal) in
    let middle := H hc in
    let zero-oy-y := zero-morphism A seg-A z zero-z oy y in
    let pre := comp-is-segal A seg-A t oy y h in
    let target := pre zero-oy-y in
    let q := ap D W (first terminal) hc H (second terminal hc) in
    let a := associative-is-segal extext A seg-A t oy z y h oz zy in
    let whiskered := ap (hom A oy y) W zero-oy-y zero-oy-y pre null in
    let pasted := concat W base middle target q a in
    let absorb := precompose-zero-morphism extext A seg-A z zero-z t oy y h in
    let backward := rev W target base absorb in
    let conjugate := \ (r : base = target) → conjugate-loop-along-path W base target r whiskered in
    concat (base = base) (represented-path-in-loop-square extext A seg-A z zero-z t y oy null h)
      (conjugate pasted) (conjugate backward)
      (conjugate-loop-along-concatenation W base middle target q a whiskered)
      (ap (base = target) (base = base) pasted backward conjugate
        (represented-path-loop-arrow-basepoint-is-reverse-absorption h))

#end represented-loop-path-by-absorption
```
