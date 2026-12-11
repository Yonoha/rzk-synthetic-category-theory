# The actual loop map in the second representable fiber

Postcomposition by the given arrow has a canonical basepoint path
from the postcomposed zero to the zero map at its target. In the
mapping types out of the chosen source loop object, the actual loop
map lies in the second fiber over this specified pointed boundary.
Its dependent path represents the selected nullhomotopy in the
source loop square. This is the mapping-space calculation for
Cnossen, Definition 4.1.6, Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section actual-loop-second-fiber

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z

#def represented-chosen-loop-map-second-fiber uses (extext A seg-A z zero-z fibers)
  ( x y : A)
  ( f : hom A x y)
  : let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let D := hom A ox x in
    let W := hom A ox y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let zy := zero-morphism A seg-A z zero-z ox y in
    let post := postcomp-is-segal A seg-A x y f ox in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z ox x y f in
    let Fiber := fib D W post zy in
    let boundary := pointed-fiber-boundary D W post zx zy absorb in
    let q := represented-path-in-loop-square extext A seg-A z zero-z ox y oy
      (first (second (loop-square y))) (ap-hom A A O x y f) in
    let recover := first (equiv-pointed-fiber-boundary-to-source-loops D W post zx zy absorb) in
    Σ ( witness : boundary q =_{Fiber} (zx , absorb)) ,
      recover (q , witness) = first (second (loop-square x))
  :=
    let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let D := hom A ox x in
    let W := hom A ox y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let zy := zero-morphism A seg-A z zero-z ox y in
    let post := postcomp-is-segal A seg-A x y f ox in
    let px := post zx in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z ox x y f in
    let back := rev W px zy absorb in
    let Fiber := fib D W post zy in
    let boundary := pointed-fiber-boundary D W post zx zy absorb in
    let x-null := first (second (loop-square x)) in
    let y-null := first (second (loop-square y)) in
    let q := represented-path-in-loop-square extext A seg-A z zero-z ox y oy y-null (ap-hom A A O x y f) in
    let post-null := ap D W zx zx post x-null in
    let expected := source-loop-to-pointed-fiber-boundary-fiber D W post zx zy absorb x-null in
    let current := conjugate-loop-along-path W zy px back post-null in
    let normalized := concat (zy = zy) q current (first expected)
      (represented-path-of-chosen-loop-map-via-absorption extext A seg-A z zero-z fibers x y f)
      (ap (px = zy) (zy = zy) (rev W zy px back) absorb
        (triple-concat W zy px px zy back post-null) (rev-rev W px zy absorb)) in
    let Family := \ (q' : zy = zy) → boundary q' =_{Fiber} (zx , absorb) in
    let align := rev (zy = zy) q (first expected) normalized in
    let witness := transport (zy = zy) Family (first expected) q align (second expected) in
    let aligned-pair := transport-lift (zy = zy) Family (first expected) q align (second expected) in
    let recover := first (equiv-pointed-fiber-boundary-to-source-loops D W post zx zy absorb) in
    let DoubleFiber := fib (zy = zy) Fiber boundary (zx , absorb) in
    let equation := ap DoubleFiber (zx = zx) expected (q , witness) recover aligned-pair in
    ( witness
    , concat (zx = zx) (recover (q , witness)) (recover expected) x-null
        (rev (zx = zx) (recover expected) (recover (q , witness)) equation)
        (equiv-pointed-fiber-boundary-recovers-source-loop D W post zx zy absorb x-null))

#end actual-loop-second-fiber
```
