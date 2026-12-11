# The actual loop map followed by the fiber boundary

The zero arrow into an actual supplied fiber represents the canonical
basepoint pair. The composite of the actual chosen loop map with the
realized boundary has that same pair, yielding its nullhomotopy.
See Cnossen, Definitions 1.3.13, 4.1.5 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def conjugate-reflexive-loop
  ( W : U)
  ( a b : W)
  ( p : a = b)
  : conjugate-loop-along-path W a b p refl = refl
  :=
    let back := rev W a b p in
    let tail := concat W b b a refl back in
    concat (a = a) (conjugate-loop-along-path W a b p refl) (concat W a b a p back) refl
      (concat-eq-right W a b a p tail back (left-unit-concat W b a back))
      (right-inverse-concat W a b p)

#section zero-classifier-and-loop-null

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y
#variable universal : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null

#def equiv-hom-fiber-classifies-zero uses (extext A seg-A k x z y zero-z i f null universal)
  ( t : A)
  : let E := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    first E (zero-morphism A seg-A z zero-z t k) =
      (zero-morphism A seg-A z zero-z t x , postcompose-zero-morphism extext A seg-A z zero-z t x y f)
  :=
    let Dz := hom A z x in
    let Vz := hom A z y in
    let D := hom A t x in
    let W := hom A t y in
    let post-z := postcomp-is-segal A seg-A x y f z in
    let post := postcomp-is-segal A seg-A x y f t in
    let zzx := zero-morphism A seg-A z zero-z z x in
    let zzy := zero-morphism A seg-A z zero-z z y in
    let ztx := zero-morphism A seg-A z zero-z t x in
    let zty := zero-morphism A seg-A z zero-z t y in
    let ztk := zero-morphism A seg-A z zero-z t k in
    let from-z := first (first zero-z k) in
    let to-z := first (second zero-z t) in
    let absorb-z := postcompose-zero-morphism extext A seg-A z zero-z z x y f in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let Fz := fib Dz Vz post-z zzy in
    let F := fib D W post zty in
    let contract := is-contr-map-is-equiv Dz Vz post-z
      (is-equiv-are-contr Dz Vz (first zero-z x) (first zero-z y) post-z) zzy in
    let E-z := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal z in
    let E-t := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    let pre-fiber := precompose-representable-fiber-data extext A seg-A z x y zero-z f t z to-z in
    let point-z := pointed-fiber-boundary Dz Vz post-z zzx zzy absorb-z refl in
    let b := pointed-fiber-boundary D W post ztx zty absorb in
    let pre := comp-is-segal A seg-A t z y to-z in
    let pre-absorb := precompose-zero-morphism extext A seg-A z zero-z t z y to-z in
    let back := rev W (pre zzy) zty pre-absorb in
    let normalized := conjugate-loop-along-path W zty (pre zzy) back refl in
    quadruple-concat F (first E-t ztk) (pre-fiber (first E-z from-z)) (pre-fiber point-z)
      (b normalized) (ztx , absorb)
      (equiv-hom-fiber-precomposition extext A seg-A z x y zero-z f k i null universal t z to-z from-z)
      (ap Fz F (first E-z from-z) point-z pre-fiber
        (all-elements-equal-is-contr Fz contract (first E-z from-z) point-z))
      (precompose-pointed-fiber-boundary extext A seg-A z x y zero-z f t z to-z refl)
      (ap (zty = zty) F (normalized) refl b (conjugate-reflexive-loop W zty (pre zzy) back))

#def chosen-loop-map-followed-by-boundary-is-zero uses (extext A seg-A k x z y zero-z i f null universal)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (u : A) → first (loop u) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let boundary := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    comp-is-segal A seg-A ox oy k actual boundary = zero-morphism A seg-A z zero-z ox k
  :=
    let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (u : A) → first (loop u) in
    let ox := O x in
    let oy := O y in
    let actual := ap-hom A A O x y f in
    let boundary := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let start := comp-is-segal A seg-A ox oy k actual boundary in
    let end := zero-morphism A seg-A z zero-z ox k in
    let E := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal ox in
    let D := hom A ox x in
    let W := hom A ox y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let zy := zero-morphism A seg-A z zero-z ox y in
    let post := postcomp-is-segal A seg-A x y f ox in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z ox x y f in
    let F := fib D W post zy in
    let q := represented-path-in-loop-square extext A seg-A z zero-z ox y oy (first (second (loop y))) actual in
    let point := pointed-fiber-boundary D W post zx zy absorb q in
    let witness := first (represented-chosen-loop-map-second-fiber extext A seg-A z zero-z fibers x y f) in
    let classified := triple-concat F (first E start) point (zx , absorb) (first E end)
      (represented-chosen-loop-boundary-at-test extext A seg-A k x z y zero-z i f null universal fibers ox actual)
      witness
      (rev F (first E end) (zx , absorb) (equiv-hom-fiber-classifies-zero ox)) in
    let H := hom A ox k in
    let inv := first (inv-equiv H F E) in
    triple-concat H start (inv (first E start)) (inv (first E end)) end
      (rev H (inv (first E start)) start (inv-equiv-cancel H F E start))
      (ap F H (first E start) (first E end) inv classified)
      (inv-equiv-cancel H F E end)

#end zero-classifier-and-loop-null
```
