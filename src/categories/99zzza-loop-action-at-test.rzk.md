# Represented loop maps at arbitrary test objects

An actual chosen loop map acts on represented paths by postcomposition
with the underlying arrow and inverse canonical postcomposition
absorption, at any test object. This combines the naturality of the
already represented loop with the two routes of zero absorption.
See Cnossen, Definition 4.1.6, Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def compose-conjugated-ap-loops
  ( U1 U2 U3 : U)
  ( f : U1 → U2)
  ( g : U2 → U3)
  ( a : U1)
  ( b : U2)
  ( c : U3)
  ( p : b = f a)
  ( q : c = g b)
  ( l : a = a)
  : conjugate-loop-along-path U3 c (g b) q
      (ap U2 U3 b b g (conjugate-loop-along-path U2 b (f a) p (ap U1 U2 a a f l))) =
    conjugate-loop-along-path U3 c (g (f a))
      (concat U3 c (g b) (g (f a)) q (ap U2 U3 b (f a) g p))
      (ap U1 U3 a a (\ v → g (f v)) l)
  :=
    let l1 := ap U1 U2 a a f l in
    let l2 := ap U2 U3 (f a) (f a) g l1 in
    let l3 := ap U1 U3 a a (\ v → g (f v)) l in
    let inner := conjugate-loop-along-path U2 b (f a) p l1 in
    let image-inner := ap U2 U3 b b g inner in
    let image-path := ap U2 U3 b (f a) g p in
    let image-conjugation := conjugate-loop-along-path U3 (g b) (g (f a)) image-path l2 in
    let outer := conjugate-loop-along-path U3 c (g b) q in
    let pasted := concat U3 c (g b) (g (f a)) q image-path in
    let conjugate := conjugate-loop-along-path U3 c (g (f a)) pasted in
    triple-concat (c = c) (outer image-inner) (outer image-conjugation) (conjugate l2) (conjugate l3)
      (ap (g b = g b) (c = c) image-inner image-conjugation outer
        (ap-conjugate-loop-along-path U2 U3 g b (f a) p l1))
      (conjugate-loop-along-concatenation U3 c (g b) (g (f a)) q image-path l2)
      (ap (g (f a) = g (f a)) (c = c) l2 l3 conjugate
        (rev (g (f a) = g (f a)) l3 l2 (ap-comp U1 U2 U3 a a f g l)))

#def conjugated-ap-loops-agree-for-homotopy
  ( V W : U)
  ( F G : V → W)
  ( H : homotopy V W F G)
  ( a : V)
  ( b : W)
  ( p : b = F a)
  ( q : b = G a)
  ( e : concat W b (F a) (G a) p (H a) = q)
  ( l : a = a)
  : conjugate-loop-along-path W b (F a) p (ap V W a a F l) =
    conjugate-loop-along-path W b (G a) q (ap V W a a G l)
  :=
    let left := ap V W a a F l in
    let right := ap V W a a G l in
    let change := conjugate-loop-along-path W (F a) (G a) (H a) right in
    let conjugate := conjugate-loop-along-path W b (F a) p in
    let paste := concat W b (F a) (G a) p (H a) in
    triple-concat (b = b) (conjugate left) (conjugate change)
      (conjugate-loop-along-path W b (G a) paste right)
      (conjugate-loop-along-path W b (G a) q right)
      (ap (F a = F a) (b = b) left change conjugate
        (conjugate-loop-commuting-path W (F a) (G a) (H a) left right (nat-htpy V W F G H a a l)))
      (conjugate-loop-along-concatenation W b (F a) (G a) p (H a) right)
      (ap (b = G a) (b = b) paste q (\ p' → conjugate-loop-along-path W b (G a) p' right) e)

#def concatenate-reverse-whiskered-path
  ( V W : U)
  ( F : V → W)
  ( x y : V)
  ( z : W)
  ( p : x = y)
  ( q : F y = z)
  : concat W z (F y) (F x) (rev W (F y) z q) (ap V W y x F (rev V x y p)) =
    rev W (F x) z (concat W (F x) (F y) z (ap V W x y F p) q)
  :=
    let left := rev W (F y) z q in
    let image := ap V W x y F p in
    let from := ap V W y x F (rev V x y p) in
    let to := rev W (F x) (F y) image in
    let result := rev W (F x) z (concat W (F x) (F y) z image q) in
    concat (z = F x) (concat W z (F y) (F x) left from) (concat W z (F y) (F x) left to) result
      (concat-eq-right W z (F y) (F x) left from to (ap-rev V W x y F p))
      (rev (z = F x) result (concat W z (F y) (F x) left to) (rev-concat W (F x) (F y) z image q))

#section represented-loop-postcomposition-at-test

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z

#def represented-path-of-chosen-loop-map-at-test uses (extext A seg-A z zero-z fibers)
  ( t x y : A)
  ( f : hom A x y)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)))
  : let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loops v) in
    let ox := O x in
    let oy := O y in
    let null-x := first (second (loops x)) in
    let null-y := first (second (loops y)) in
    let actual := ap-hom A A O x y f in
    let V := hom A t x in
    let W := hom A t y in
    let base-x := zero-morphism A seg-A z zero-z t x in
    let base-y := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let preimage := represented-path-in-loop-square extext A seg-A z zero-z t x ox null-x h in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    represented-path-in-loop-square extext A seg-A z zero-z t y oy null-y
      (comp-is-segal A seg-A t ox oy h actual) =
    conjugate-loop-along-path W base-y (post base-x) (rev W (post base-x) base-y absorb)
      (ap V W base-x base-x post preimage)
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loops v) in
    let ox := O x in
    let oy := O y in
    let null-x := first (second (loops x)) in
    let null-y := first (second (loops y)) in
    let actual := ap-hom A A O x y f in
    let V0 := hom A ox x in
    let V1 := hom A t x in
    let V2 := hom A ox y in
    let W := hom A t y in
    let base-0 := zero-morphism A seg-A z zero-z ox x in
    let base-1 := zero-morphism A seg-A z zero-z t x in
    let base-2 := zero-morphism A seg-A z zero-z ox y in
    let base := zero-morphism A seg-A z zero-z t y in
    let pre-x := comp-is-segal A seg-A t ox x h in
    let post-ox := postcomp-is-segal A seg-A x y f ox in
    let post-t := postcomp-is-segal A seg-A x y f t in
    let pre-y := comp-is-segal A seg-A t ox y h in
    let left := \ (v : V0) → post-t (pre-x v) in
    let right := \ (v : V0) → pre-y (post-ox v) in
    let assoc := \ (v : V0) → associative-is-segal extext A seg-A t ox x y h v f in
    let l1 := precompose-zero-morphism extext A seg-A z zero-z t ox x h in
    let l2 := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let r1 := postcompose-zero-morphism extext A seg-A z zero-z ox x y f in
    let r2 := precompose-zero-morphism extext A seg-A z zero-z t ox y h in
    let left-1 := rev V1 (pre-x base-0) base-1 l1 in
    let left-2 := rev W (post-t base-1) base l2 in
    let right-1 := rev V2 (post-ox base-0) base-2 r1 in
    let right-2 := rev W (pre-y base-2) base r2 in
    let b-left := concat W base (post-t base-1) (left base-0) left-2
      (ap V1 W base-1 (pre-x base-0) post-t left-1) in
    let b-right := concat W base (pre-y base-2) (right base-0) right-2
      (ap V2 W base-2 (post-ox base-0) pre-y right-1) in
    let left-tail := concat W (left base-0) (post-t base-1) base
      (ap V1 W (pre-x base-0) base-1 post-t l1) l2 in
    let right-tail := concat W (right base-0) (pre-y base-2) base
      (ap V2 W (post-ox base-0) base-2 pre-y r1) r2 in
    let a := assoc base-0 in
    let right-full := concat W (left base-0) (right base-0) base a right-tail in
    let b-left-agrees := quadruple-concat (base = left base-0) b-left
      (rev W (left base-0) base left-tail) (rev W (left base-0) base right-full)
      (concat W base (right base-0) (left base-0) (rev W (right base-0) base right-tail)
        (rev W (left base-0) (right base-0) a))
      (concat W base (right base-0) (left base-0) b-right (rev W (left base-0) (right base-0) a))
      (concatenate-reverse-whiskered-path V1 W post-t (pre-x base-0) base-1 base l1 l2)
      (ap (left base-0 = base) (base = left base-0) left-tail right-full (rev W (left base-0) base)
        (zero-absorption-interchange extext A seg-A z zero-z t ox x y h f))
      (rev-concat W (left base-0) (right base-0) base a right-tail)
      (concat-eq-left W base (right base-0) (left base-0) (rev W (right base-0) base right-tail) b-right
        (rev (base = right base-0) b-right (rev W (right base-0) base right-tail)
          (concatenate-reverse-whiskered-path V2 W pre-y (post-ox base-0) base-2 base r1 r2))
        (rev W (left base-0) (right base-0) a)) in
    let base-compatibility := concat (base = right base-0) (concat W base (left base-0) (right base-0) b-left a)
      (concat W base (left base-0) (right base-0)
        (concat W base (right base-0) (left base-0) b-right (rev W (left base-0) (right base-0) a)) a) b-right
      (concat-eq-left W base (left base-0) (right base-0) b-left
        (concat W base (right base-0) (left base-0) b-right (rev W (left base-0) (right base-0) a)) b-left-agrees a)
      (section-postconcat W base (left base-0) (right base-0) a b-right) in
    let conj-post := conjugate-loop-along-path W base (post-t base-1) left-2 in
    let conj-pre := conjugate-loop-along-path W base (pre-y base-2) right-2 in
    let act-pre := \ (l : base-2 = base-2) → conj-pre (ap V2 W base-2 base-2 pre-y l) in
    let act-post := \ (l : base-1 = base-1) → conj-post (ap V1 W base-1 base-1 post-t l) in
    let whiskered-x := ap V0 V1 base-0 base-0 pre-x null-x in
    let whiskered-f := ap V0 V2 base-0 base-0 post-ox null-x in
    let source-normal := conjugate-loop-along-path V1 base-1 (pre-x base-0) left-1 whiskered-x in
    let target-normal := conjugate-loop-along-path V2 base-2 (post-ox base-0) right-1 whiskered-f in
    let source-path := represented-path-in-loop-square extext A seg-A z zero-z t x ox null-x h in
    let target-path := represented-path-in-loop-square extext A seg-A z zero-z ox y oy null-y actual in
    let represented := represented-path-in-loop-square extext A seg-A z zero-z t y oy null-y
      (comp-is-segal A seg-A t ox oy h actual) in
    let left-loop := conjugate-loop-along-path W base (left base-0) b-left (ap V0 W base-0 base-0 left null-x) in
    let right-loop := conjugate-loop-along-path W base (right base-0) b-right (ap V0 W base-0 base-0 right null-x) in
    quintuple-concat (base = base) represented (act-pre target-path) (act-pre target-normal)
      right-loop (act-post source-normal) (act-post source-path)
      (represented-path-in-loop-square-precomposition extext A seg-A z zero-z t ox oy y null-y h actual)
      (ap (base-2 = base-2) (base = base) target-path target-normal act-pre
        (represented-path-of-chosen-loop-map-via-absorption extext A seg-A z zero-z fibers x y f))
      (compose-conjugated-ap-loops V0 V2 W post-ox pre-y base-0 base-2 base right-1 right-2 null-x)
      (concat (base = base) right-loop left-loop (act-post source-normal)
        (rev (base = base) left-loop right-loop
          (conjugated-ap-loops-agree-for-homotopy V0 W left right assoc base-0 base b-left b-right base-compatibility null-x))
        (rev (base = base) (act-post source-normal) left-loop
          (compose-conjugated-ap-loops V0 V1 W pre-x post-t base-0 base-1 base left-1 left-2 null-x)))
      (ap (base-1 = base-1) (base = base) source-normal source-path act-post
        (rev (base-1 = base-1) source-path source-normal
          (represented-path-in-loop-square-via-precomposition-absorption extext A seg-A z zero-z t x ox null-x h)))

#end represented-loop-postcomposition-at-test
```
