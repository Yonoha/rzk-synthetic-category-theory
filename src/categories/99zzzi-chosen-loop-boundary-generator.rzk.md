# The square selected by the actual boundary test equivalence

At the identity test of the chosen source loop, the test equivalence
has first projection the actual loop map after the Segal unit path.
Transport its second projection along that path to choose a specified
nullhomotopy. The exact classifier of that square agrees with the
test equivalence at the identity. A chosen fiber of the boundary lets
contravariant Yoneda prove that this test equivalence is determined by
its value at identity. The resulting square is a pullback. See Cnossen,
Definitions 1.3.13, 4.1.5 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section chosen-loop-boundary-generator

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y
#variable universal : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null
#variable fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-loop-boundary-identity-data uses (extext A seg-A k x z y zero-z i f null universal fibers)
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop v) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let e := equiv-hom-chosen-loop-to-boundary-test-fiber extext A seg-A k x z y zero-z i f null universal fibers ox in
    Σ ( q : comp-is-segal A seg-A ox oy k actual delta = zero-morphism A seg-A z zero-z ox k) ,
      first e (id-hom A ox) = (actual , q)
  :=
    let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop v) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let e := equiv-hom-chosen-loop-to-boundary-test-fiber extext A seg-A k x z y zero-z i f null universal fibers ox in
    let h := id-hom A ox in
    let data := first e h in
    let u := first data in
    let v := comp-is-segal A seg-A ox ox oy h actual in
    let D := hom A ox oy in
    let W := hom A ox k in
    let base := zero-morphism A seg-A z zero-z ox k in
    let post := postcomp-is-segal A seg-A oy k delta ox in
    let p := concat D u v actual
      (equiv-hom-chosen-loop-to-boundary-test-fiber-projection extext A seg-A k x z y zero-z i f null universal fibers ox h)
      (id-comp-is-segal A seg-A ox oy actual) in
    let step := ap D W u actual post p in
    let q := concat W (post actual) (post u) base (rev W (post u) (post actual) step) (second data) in
    let back-and-forth := section-preconcat W (post u) (post actual) base step (second data) in
    ( q , path-in-homotopy-fiber-from-source-path D W post base u actual p (second data) q
      (rev (post u = base) (concat W (post u) (post actual) base step q) (second data) back-and-forth))

#def chosen-loop-boundary-square-from-identity-determined-tests
  uses (extext A seg-A k x z y zero-z i f null universal fibers)
  ( determined : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let ox := first (loop x) in
    let oy := first (loop y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let e := equiv-hom-chosen-loop-to-boundary-test-fiber extext A seg-A k x z y zero-z i f null universal fibers in
    (t : A) → (h : hom A t ox) → first (e t) h =
      precompose-representable-fiber-data extext A seg-A z oy k zero-z delta t ox h (first (e ox) (id-hom A ox)))
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop v) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    is-fiber-square-with-zero-object extext A seg-A ox oy z k zero-z actual delta
      (first chosen-loop-boundary-identity-data)
  :=
    let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop v) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let (q , concrete) := chosen-loop-boundary-identity-data in
    let E := equiv-hom-chosen-loop-to-boundary-test-fiber extext A seg-A k x z y zero-z i f null universal fibers in
    let D := hom A ox oy in
    let W := hom A ox k in
    let post := postcomp-is-segal A seg-A oy k delta ox in
    let base := zero-morphism A seg-A z zero-z ox k in
    let F := fib D W post base in
    let identity := id-hom A ox in
    let pair : F := (actual , q) in
    let classifier := classify-hom-of-zero-square extext A seg-A ox oy z k zero-z actual delta q ox identity in
    let matches := concat F (first (E ox) identity) pair classifier concrete
      (rev F classifier pair (classify-hom-of-zero-square-at-identity extext A seg-A ox z k zero-z oy actual delta q)) in
    is-fiber-square-from-representable-comparison-at-identity extext A seg-A z oy k zero-z delta ox actual q
      E determined matches

#def chosen-loop-boundary-tests-are-identity-determined
  uses (extext A seg-A k x z y zero-z i f null universal fibers)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)))
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let ox := first (loop x) in
    let oy := first (loop y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let E := equiv-hom-chosen-loop-to-boundary-test-fiber extext A seg-A k x z y zero-z i f null universal fibers in
    first (E t) h =
      precompose-representable-fiber-data extext A seg-A z oy k zero-z delta t ox h (first (E ox) (id-hom A ox))
  :=
    let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let ox := first (loop x) in
    let oy := first (loop y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let (b , (leg , (b-null , b-universal))) := fibers oy k delta in
    let E := equiv-hom-chosen-loop-to-boundary-test-fiber extext A seg-A k x z y zero-z i f null universal fibers in
    let C := equiv-hom-fiber-is-fiber-square extext A seg-A b oy z k zero-z leg delta b-null b-universal in
    let H := \ (u : A) → hom A u b in
    let F := \ (u : A) → fib (hom A u oy) (hom A u k) (postcomp-is-segal A seg-A oy k delta u)
      (zero-morphism A seg-A z zero-z u k) in
    let map := \ (u : A) (g : hom A u ox) → first (inv-equiv (H u) (F u) (C u)) (first (E u) g) in
    let identity-arrow := id-hom A ox in
    let at-identity := map ox identity-arrow in
    let yoneda := contra-yon-evid-twice-pointwise A seg-A ox H
      (is-contravariant-representable-is-segal A seg-A b) map t h in
    let restricted := comp-is-segal A seg-A t ox b h at-identity in
    let pre := precompose-representable-fiber-data extext A seg-A z oy k zero-z delta t ox h in
    quadruple-concat (F t) (first (E t) h) (first (C t) (map t h)) (first (C t) restricted)
      (pre (first (C ox) at-identity)) (pre (first (E ox) identity-arrow))
      (rev (F t) (first (C t) (map t h)) (first (E t) h)
        (inv-equiv-cancel' (H t) (F t) (C t) (first (E t) h)))
      (ap (H t) (F t) (map t h) restricted (first (C t))
        (rev (H t) restricted (map t h) yoneda))
      (equiv-hom-fiber-precomposition extext A seg-A z oy k zero-z delta b leg b-null b-universal t ox h at-identity)
      (ap (F ox) (F t) (first (C ox) at-identity) (first (E ox) identity-arrow) pre
        (inv-equiv-cancel' (H ox) (F ox) (C ox) (first (E ox) identity-arrow)))

#def chosen-loop-boundary-fiber-square uses (extext A seg-A k x z y zero-z i f null universal fibers)
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop v) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    is-fiber-square-with-zero-object extext A seg-A ox oy z k zero-z actual delta
      (first chosen-loop-boundary-identity-data)
  := chosen-loop-boundary-square-from-identity-determined-tests chosen-loop-boundary-tests-are-identity-determined

#end chosen-loop-boundary-generator
```
