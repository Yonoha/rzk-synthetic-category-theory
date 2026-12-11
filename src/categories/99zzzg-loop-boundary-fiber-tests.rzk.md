# Test homotopy fibers of the actual boundary

The represented path of an arrow into the chosen loop of the target
and the actual fiber classifier give an equivalence between the
homotopy fiber of postcomposition by the boundary and the second
homotopy fiber of the pointed mapping type. Comparing with source
loops gives a testwise equivalence whose first projection is
postcomposition by the actual chosen loop map. See Cnossen,
Definitions 1.3.13, 4.1.5 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section loop-boundary-fiber-tests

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
#variable t : A

#def equiv-boundary-test-fiber-to-second-fiber uses (extext A seg-A k x z y zero-z i f null universal fibers t)
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let oy := first loop in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let actual := postcomp-is-segal A seg-A oy k delta t in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    Equiv (fib (hom A t oy) (hom A t k) actual (zero-morphism A seg-A z zero-z t k))
      (fib (zy = zy) (fib D W post zy) (pointed-fiber-boundary D W post zx zy absorb) (zx , absorb))
  :=
    let (oy , (q , pullback-y)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let H := hom A t oy in
    let K := hom A t k in
    let actual := postcomp-is-segal A seg-A oy k delta t in
    let zero-k := zero-morphism A seg-A z zero-z t k in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let Q := zy = zy in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let F := fib D W post zy in
    let b := pointed-fiber-boundary D W post zx zy absorb in
    let base : F := (zx , absorb) in
    let e := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    let r := represented-path-in-loop-square extext A seg-A z zero-z t y oy q in
    let is-equiv-r := is-equiv-represented-path-in-loop-square extext A seg-A z zero-z t y oy q pullback-y in
    let natural := \ (h : H) → rev F (first e (actual h)) (b (r h))
      (represented-chosen-loop-boundary-at-test extext A seg-A k x z y zero-z i f null universal fibers t h) in
    let E : Equiv-of-maps H K actual Q F b := (((r , first e) , natural) , (is-equiv-r , second e)) in
    let comparison := Equiv-of-fibers-Equiv-of-maps H K actual Q F b E zero-k in
    let zero-path := equiv-hom-fiber-classifies-zero extext A seg-A k x z y zero-z i f null universal t in
    let rebase := total-equiv-family-of-equiv Q (\ (v : Q) → b v = first e zero-k)
      (\ (v : Q) → b v = base) (\ (v : Q) → equiv-postconcat F (b v) (first e zero-k) base zero-path) in
    equiv-comp (fib H K actual zero-k) (fib Q F b (first e zero-k)) (fib Q F b base) comparison rebase

#def equiv-hom-chosen-loop-to-boundary-test-fiber uses (extext A seg-A k x z y zero-z i f null universal fibers t)
  : let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let ox := first (loops x) in
    let oy := first (loops y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    Equiv (hom A t ox) (fib (hom A t oy) (hom A t k) (postcomp-is-segal A seg-A oy k delta t)
      (zero-morphism A seg-A z zero-z t k))
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let (ox , (q , pullback-x)) := loops x in
    let oy := first (loops y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let b := pointed-fiber-boundary D W post zx zy absorb in
    let P := zx = zx in
    let C := fib (zy = zy) (fib D W post zy) b (zx , absorb) in
    let B := fib (hom A t oy) (hom A t k) (postcomp-is-segal A seg-A oy k delta t)
      (zero-morphism A seg-A z zero-z t k) in
    let Q : Equiv (hom A t ox) P :=
      ( represented-path-in-loop-square extext A seg-A z zero-z t x ox q
      , is-equiv-represented-path-in-loop-square extext A seg-A z zero-z t x ox q pullback-x) in
    let encode : Equiv P C :=
      ( source-loop-to-pointed-fiber-boundary-fiber D W post zx zy absorb
      , is-equiv-source-loop-to-pointed-fiber-boundary-fiber D W post zx zy absorb) in
    equiv-comp (hom A t ox) P B Q
      (equiv-comp P C B encode (inv-equiv B C equiv-boundary-test-fiber-to-second-fiber))

#def equiv-hom-chosen-loop-to-boundary-test-fiber-projection
  uses (extext A seg-A k x z y zero-z i f null universal fibers t)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)))
  : let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loops v) in
    first (first equiv-hom-chosen-loop-to-boundary-test-fiber h) =
      comp-is-segal A seg-A t (O x) (O y) h (ap-hom A A O x y f)
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loops v) in
    let (ox , (qx , _)) := loops x in
    let (oy , (qy , py)) := loops y in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let b := pointed-fiber-boundary D W post zx zy absorb in
    let C := fib (zy = zy) (fib D W post zy) b (zx , absorb) in
    let B := fib (hom A t oy) (hom A t k) (postcomp-is-segal A seg-A oy k delta t)
      (zero-morphism A seg-A z zero-z t k) in
    let E := equiv-boundary-test-fiber-to-second-fiber in
    let r := represented-path-in-loop-square extext A seg-A z zero-z t x ox qx h in
    let encoded := source-loop-to-pointed-fiber-boundary-fiber D W post zx zy absorb r in
    let lifted := first (inv-equiv B C E) encoded in
    let actual := comp-is-segal A seg-A t ox oy h (ap-hom A A O x y f) in
    let represent := represented-path-in-loop-square extext A seg-A z zero-z t y oy qy in
    let back := rev W (post zx) zy absorb in
    let image := ap D W zx zx post r in
    let conjugated := conjugate-loop-along-path W zy (post zx) back image in
    let encoded-agrees := ap ((post zx) = zy) (zy = zy) absorb (rev W zy (post zx) back)
      (triple-concat W zy (post zx) (post zx) zy back image)
      (rev ((post zx) = zy) (rev W zy (post zx) back) absorb (rev-rev W (post zx) zy absorb)) in
    let proj := ap C (zy = zy) (first E lifted) encoded (\ (u : C) → first u)
      (inv-equiv-cancel' B C E encoded) in
    let act := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x y f h in
    eq-of-represented-paths-in-loop-square extext A seg-A z zero-z t y oy qy py
      (first lifted) actual
      (triple-concat (zy = zy) (represent (first lifted)) (first encoded) conjugated (represent actual)
        proj encoded-agrees (rev (zy = zy) (represent actual) conjugated act))

#end loop-boundary-fiber-tests
```
