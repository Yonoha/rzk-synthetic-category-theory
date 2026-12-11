# Represented action on the actual looped square path

Postcomposing a test arrow by the loop image of an original arrow
acts on represented loops by postcomposition conjugated by zero
absorption. On a specified original square, the represented path of
the actual loop image retains both Segal composition comparisons
and the action on the supplied path. This is a path calculation in
the loop-square recovery in Cnossen, Definitions 1.3.13 and 4.1.6
and Theorem 4.2.2. See also HoTT Book, Lemma 2.4.3 and §2.7.

```rzk
#lang rzk-1

#section represented-loop-square-path

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s

#def represented-action-on-actual-looped-square-path
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)))
  : let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let D := hom A x v in
    let H := hom A (O x) (O v) in
    let V := hom A t x in
    let W := hom A t v in
    let zero-x := zero-morphism A seg-A z zero-z t x in
    let zero-v := zero-morphism A seg-A z zero-z t v in
    let R := zero-v = zero-v in
    let pre := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) h in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let encode := ap-hom A A O x v in
    let represented := \ (e : H) → eval (comp-is-segal A seg-A t (O x) (O v) h e) in
    let action := \ (e : D) →
      let post := postcomp-is-segal A seg-A x v e t in
      let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x v e in
      conjugate-loop-along-path W zero-v (post zero-x) (rev W (post zero-x) zero-v absorb)
        (ap V W zero-x zero-x post pre) in
    let agrees := \ (e : D) → represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x v e h in
    let left := comp-is-segal A seg-A x y v f r in
    let right := comp-is-segal A seg-A x w v g s in
    let left-image := comp-is-segal A seg-A (O x) (O y) (O v) (ap-hom A A O x y f) (ap-hom A A O y v r) in
    let right-image := comp-is-segal A seg-A (O x) (O w) (O v) (ap-hom A A O x w g) (ap-hom A A O w v s) in
    let left-mark := ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f r in
    let right-mark := ap-hom-pullback-cone-composition A A seg-A seg-A O x w v g s in
    let right-back := rev H right-image (encode right) right-mark in
    let actual := ap-hom-square-path A A seg-A seg-A O x y w v f g r s p in
    ap H R left-image right-image represented actual =
    triple-concat R (represented left-image) (represented (encode left)) (represented (encode right))
      (represented right-image)
      (ap H R left-image (encode left) represented left-mark)
      (triple-concat R (represented (encode left)) (action left) (action right) (represented (encode right))
        (agrees left) (ap D R left right action p)
        (rev R (represented (encode right)) (action right) (agrees right)))
      (ap H R (encode right) right-image represented right-back)
  :=
    let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let D := hom A x v in
    let H := hom A (O x) (O v) in
    let V := hom A t x in
    let W := hom A t v in
    let zero-x := zero-morphism A seg-A z zero-z t x in
    let zero-v := zero-morphism A seg-A z zero-z t v in
    let R := zero-v = zero-v in
    let pre := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) h in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let encode := ap-hom A A O x v in
    let represented := \ (e : H) → eval (comp-is-segal A seg-A t (O x) (O v) h e) in
    let action := \ (e : D) →
      let post := postcomp-is-segal A seg-A x v e t in
      let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x v e in
      conjugate-loop-along-path W zero-v (post zero-x) (rev W (post zero-x) zero-v absorb)
        (ap V W zero-x zero-x post pre) in
    let agrees := \ (e : D) → represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x v e h in
    let left := comp-is-segal A seg-A x y v f r in
    let right := comp-is-segal A seg-A x w v g s in
    let left-image := comp-is-segal A seg-A (O x) (O y) (O v) (ap-hom A A O x y f) (ap-hom A A O y v r) in
    let right-image := comp-is-segal A seg-A (O x) (O w) (O v) (ap-hom A A O x w g) (ap-hom A A O w v s) in
    let left-mark := ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f r in
    let right-mark := ap-hom-pullback-cone-composition A A seg-A seg-A O x w v g s in
    let right-back := rev H right-image (encode right) right-mark in
    let actual := ap-hom-square-path A A seg-A seg-A O x y w v f g r s p in
    let mapped := ap D H left right encode p in
    let associated := concat H left-image (encode right) right-image
      (concat H left-image (encode left) (encode right) left-mark mapped) right-back in
    let value :=
      triple-concat R (represented left-image) (represented (encode left)) (represented (encode right))
        (represented right-image)
        (ap H R left-image (encode left) represented left-mark)
        (triple-concat R (represented (encode left)) (action left) (action right) (represented (encode right))
          (agrees left) (ap D R left right action p)
          (rev R (represented (encode right)) (action right) (agrees right)))
        (ap H R (encode right) right-image represented right-back) in
    concat (represented left-image = represented right-image)
      (ap H R left-image right-image represented actual)
      (ap H R left-image right-image represented associated) value
      (ap (left-image = right-image) (represented left-image = represented right-image)
        actual associated (ap H R left-image right-image represented)
        (rev-associative-concat H left-image (encode left) (encode right) right-image left-mark mapped right-back))
      (project-concatenated-path-through-homotopic-function D H R encode represented action agrees
        left right left-image right-image left-mark p right-back)

#end represented-loop-square-path
```
