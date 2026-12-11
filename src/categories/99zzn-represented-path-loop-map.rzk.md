# The represented path of the actual loop map

For an edge to a new target, the chosen loop map represents the
postcomposition of the original chosen nullhomotopy. The basepoint
change is the contraction into zero, the Segal associator, and the
actual naturality square. This calculation applies the one-edge
coherence to the universal loop comparison in Cnossen,
Definition 4.1.6, Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def conjugate-loop-along-path
  ( W : U)
  ( x y : W)
  ( p : x = y)
  ( l : y = y)
  : x = x
  := triple-concat W x y y x p l (rev W x y p)

#def conjugate-loop-along-concatenation
  ( W : U)
  ( x y z : W)
  ( p : x = y)
  ( q : y = z)
  ( l : z = z)
  : conjugate-loop-along-path W x y p (conjugate-loop-along-path W y z q l) =
      conjugate-loop-along-path W x z (concat W x y z p q) l
  :=
    ind-path W y
      (\ z' q' → (l' : z' = z') →
        conjugate-loop-along-path W x y p (conjugate-loop-along-path W y z' q' l') =
          conjugate-loop-along-path W x z' (concat W x y z' p q') l')
      (\ l' → ap (y = y) (x = x) (conjugate-loop-along-path W y y refl l') l'
        (conjugate-loop-along-path W x y p) (left-unit-concat W y y l')) z q l

#def conjugate-loop-commuting-path
  ( W : U)
  ( x y : W)
  ( p : x = y)
  ( l : x = x)
  ( r : y = y)
  ( e : concat W x x y l p = concat W x y y p r)
  : l = conjugate-loop-along-path W x y p r
  :=
    ind-path W x
      (\ y' p' → (r' : y' = y') →
        (e' : concat W x x y' l p' = concat W x y' y' p' r') →
        l = conjugate-loop-along-path W x y' p' r')
      (\ r' e' → e') y p r e

#section represented-path-of-loop-map

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-loop-map-zero-comparison uses (extext A seg-A z zero-z fibers)
  ( x y : A)
  ( f : hom A x y)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let ox := O x in
    zero-morphism A seg-A z zero-z ox y =
      comp-is-segal A seg-A ox x y (zero-morphism A seg-A z zero-z ox x) f
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let ox := O x in
    let oy := O y in
    let h := ap-hom A A O x y f in
    let zero-ox := second zero-z ox in
    let zy := first (first zero-z y) in
    let top := first (second zero-z oy) in
    let D := hom A ox z in
    let W := hom A ox y in
    let H := \ (v : D) → comp-is-segal A seg-A ox z y v zy in
    let c := first zero-ox in
    let d := comp-is-segal A seg-A ox oy z h top in
    let p := ap D W c d H (second zero-ox d) in
    let a := associative-is-segal extext A seg-A ox oy z y h top zy in
    let n := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f in
    triple-concat W (H c) (H d)
      (comp-is-segal A seg-A ox oy y h (zero-morphism A seg-A z zero-z oy y))
      (comp-is-segal A seg-A ox x y (zero-morphism A seg-A z zero-z ox x) f) p a n

#def represented-path-of-chosen-loop-map uses (extext A seg-A z zero-z fibers)
  ( x y : A)
  ( f : hom A x y)
  : let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let W := hom A ox y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let post := postcomp-is-segal A seg-A x y f ox in
    let post-path := ap (hom A ox x) W zx zx post (first (second (loop-square x))) in
    represented-path-in-loop-square extext A seg-A z zero-z ox y oy
      (first (second (loop-square y))) (ap-hom A A O x y f) =
      conjugate-loop-along-path W (zero-morphism A seg-A z zero-z ox y) (post zx)
        (chosen-loop-map-zero-comparison x y f) post-path
  :=
    let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let h := ap-hom A A O x y f in
    let zero-ox := second zero-z ox in
    let zy := first (first zero-z y) in
    let top := first (second zero-z oy) in
    let D := hom A ox z in
    let W := hom A ox y in
    let H := \ (v : D) → comp-is-segal A seg-A ox z y v zy in
    let c := first zero-ox in
    let d := comp-is-segal A seg-A ox oy z h top in
    let Z := H c in
    let C := H d in
    let zero-to-x := zero-morphism A seg-A z zero-z ox x in
    let zero-to-y := zero-morphism A seg-A z zero-z oy y in
    let pre := comp-is-segal A seg-A ox oy y h in
    let post := postcomp-is-segal A seg-A x y f ox in
    let L := pre zero-to-y in
    let R := post zero-to-x in
    let p := ap D W c d H (second zero-ox d) in
    let a := associative-is-segal extext A seg-A ox oy z y h top zy in
    let n := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f in
    let u := ap (hom A oy y) W zero-to-y zero-to-y pre (first (second (loop-square y))) in
    let v := ap (hom A ox x) W zero-to-x zero-to-x post (first (second (loop-square x))) in
    let inner := conjugate-loop-along-path W C L a in
    let outer := conjugate-loop-along-path W Z C p in
    let t := conjugate-loop-along-path W L R n v in
    let combine := concat W C L R a n in
    let e := chosen-loop-nullhomotopy-naturality extext A seg-A z zero-z fibers x y f in
    triple-concat (Z = Z)
      (outer (inner u)) (outer (inner t)) (outer (conjugate-loop-along-path W C R combine v))
      (conjugate-loop-along-path W Z R (chosen-loop-map-zero-comparison x y f) v)
      (ap (L = L) (Z = Z) u t (\ l → outer (inner l)) (conjugate-loop-commuting-path W L R n u v e))
      (ap (C = C) (Z = Z) (inner t) (conjugate-loop-along-path W C R combine v) outer
        (conjugate-loop-along-concatenation W C L R a n v))
      (conjugate-loop-along-concatenation W Z C R p combine v)

#end represented-path-of-loop-map
```
