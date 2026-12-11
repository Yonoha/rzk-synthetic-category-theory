# Fiber squares from test equivalences with the actual upper leg

A family of test equivalences to the fibers of actual postcomposition
selects a specified nullhomotopy if its first projections are given by
postcomposition with a specified upper leg. With chosen fibers, the
whole family is determined by identity via the contravariant Yoneda
lemma. The selected nullhomotopy makes the actual square a pullback.
See Riehl–Shulman §9 and Cnossen Definitions 1.3.13 and 4.1.5.

```rzk
#lang rzk-1

#section test-fiber-recognition

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y

#def zero-square-test-fiber uses (A seg-A x z y zero-z f)
  ( t : A)
  : U
  := fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
      (zero-morphism A seg-A z zero-z t y)

#variable E : (t : A) → Equiv (hom A t k) (zero-square-test-fiber t)
#variable leg : (t : A) → (h : hom A t k) → first (first (E t) h) = comp-is-segal A seg-A t k x h i

#def zero-square-test-equivalence-identity-data uses (A seg-A k x z y zero-z i f E leg)
  : Σ (null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y) ,
      first (E k) (id-hom A k) = (i , null)
  :=
    let data := first (E k) (id-hom A k) in
    let u := first data in
    let ui := comp-is-segal A seg-A k k x (id-hom A k) i in
    let D := hom A k x in
    let W := hom A k y in
    let base := zero-morphism A seg-A z zero-z k y in
    let post := postcomp-is-segal A seg-A x y f k in
    let p := concat D u ui i (leg k (id-hom A k)) (id-comp-is-segal A seg-A k x i) in
    let step := ap D W u i post p in
    let null := concat W (post i) (post u) base (rev W (post u) (post i) step) (second data) in
    let cancel := section-preconcat W (post u) (post i) base step (second data) in
    ( null , path-in-homotopy-fiber-from-source-path D W post base u i p (second data) null
      (rev (post u = base) (concat W (post u) (post i) base step null) (second data) cancel))

#variable fibers : has-chosen-fibers extext A seg-A z zero-z

#def zero-square-test-equivalence-determined-by-identity uses (extext A seg-A k x z y zero-z f E fibers)
  ( t : A)
  ( h : hom A t k)
  : first (E t) h = precompose-representable-fiber-data extext A seg-A z x y zero-z f
      t k h (first (E k) (id-hom A k))
  :=
    let (b , (incl , (b-null , b-universal))) := fibers x y f in
    let C := equiv-hom-fiber-is-fiber-square extext A seg-A b x z y zero-z incl f b-null b-universal in
    let H := \ (u : A) → hom A u b in
    let F := zero-square-test-fiber in
    let map := \ (u : A) (g : hom A u k) → first (inv-equiv (H u) (F u) (C u)) (first (E u) g) in
    let id-k := id-hom A k in
    let at-identity := map k id-k in
    let yoneda := contra-yon-evid-twice-pointwise A seg-A k H
      (is-contravariant-representable-is-segal A seg-A b) map t h in
    let restricted := comp-is-segal A seg-A t k b h at-identity in
    let pre := precompose-representable-fiber-data extext A seg-A z x y zero-z f t k h in
    quadruple-concat (F t) (first (E t) h) (first (C t) (map t h)) (first (C t) restricted)
      (pre (first (C k) at-identity)) (pre (first (E k) id-k))
      (rev (F t) (first (C t) (map t h)) (first (E t) h)
        (inv-equiv-cancel' (H t) (F t) (C t) (first (E t) h)))
      (ap (H t) (F t) (map t h) restricted (first (C t))
        (rev (H t) restricted (map t h) yoneda))
      (equiv-hom-fiber-precomposition extext A seg-A z x y zero-z f b incl b-null b-universal t k h at-identity)
      (ap (F k) (F t) (first (C k) at-identity) (first (E k) id-k) pre
        (inv-equiv-cancel' (H k) (F k) (C k) (first (E k) id-k)))

#def fiber-square-from-test-equivalence-with-actual-leg uses (extext A seg-A k x z y zero-z i f E leg fibers)
  : Σ (null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y) ,
      is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null
  :=
    let (null , concrete) := zero-square-test-equivalence-identity-data in
    let F := zero-square-test-fiber k in
    let id-k := id-hom A k in
    let pair : F := (i , null) in
    let classified := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null k id-k in
    let agrees := concat F (first (E k) id-k) pair classified concrete
      (rev F classified pair (classify-hom-of-zero-square-at-identity extext A seg-A k z y zero-z x i f null)) in
    ( null
    , is-fiber-square-from-representable-comparison-at-identity extext A seg-A z x y zero-z f k i null
      E zero-square-test-equivalence-determined-by-identity agrees)

#end test-fiber-recognition

#section actual-boundary-fiber-of-inclusion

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

#def realized-chosen-loop-boundary-is-fiber-of-inclusion
  uses (extext A seg-A k x z y zero-z i f null universal fibers)
  : let oy := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    Σ (q : comp-is-segal A seg-A oy k x delta i = zero-morphism A seg-A z zero-z oy x) ,
      is-fiber-square-with-zero-object extext A seg-A oy k z x zero-z delta i q
  :=
    let oy := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let E := equiv-hom-chosen-loop-to-inclusion-test-fiber extext A seg-A k x z y zero-z i f null universal fibers in
    let leg := equiv-hom-chosen-loop-to-inclusion-test-fiber-projection extext A seg-A k x z y zero-z i f null universal fibers in
    fiber-square-from-test-equivalence-with-actual-leg extext A seg-A oy k z x zero-z delta i E leg fibers

#end actual-boundary-fiber-of-inclusion
```
