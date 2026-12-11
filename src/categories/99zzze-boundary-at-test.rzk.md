# Precomposition of the pointed boundary

The pointed boundary commutes with the actual precomposition of
representable fiber witnesses after the change of basepoint by
canonical zero absorption. Consequently the arrow from the actual
chosen loop to a supplied fiber represents the pointed boundary at
every test arrow. See Cnossen, Definitions 1.3.13, 4.1.5 and 4.1.6
and Theorem 4.2.2.

```rzk
#lang rzk-1

#def append-loop-before-basepoint-change
  ( W : U)
  ( a b c : W)
  ( p : a = b)
  ( q : b = c)
  ( l : b = b)
  : triple-concat W a b b c p l q =
    concat W a c c (concat W a b c p q)
      (conjugate-loop-along-path W c b (rev W b c q) l)
  :=
    let q-back := rev W b c q in
    let q-twice := rev W c b q-back in
    let tail := concat W b b c l q in
    let double-tail := concat W b b c l q-twice in
    let conj := conjugate-loop-along-path W c b q-back l in
    let right := concat W a c c (concat W a b c p q) conj in
    let left := concat W a b c p tail in
    let changed := triple-concat W a b b c p l q-twice in
    let grouped := concat W a b c p (concat W b c c q conj) in
    triple-concat (a = c) left changed grouped right
      (concat-eq-right W a b c p tail double-tail
        (concat-eq-right W b b c l q q-twice
          (rev (b = c) q-twice q (rev-rev W b c q))))
      (concat-eq-right W a b c p double-tail (concat W b c c q conj)
        (rev (b = c) (concat W b c c q conj) double-tail (section-preconcat W b c c q double-tail)))
      (rev-associative-concat W a b c c p q conj)

#section precompose-pointed-boundary

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables z x y : A
#variable zero-z : is-zero-object A z
#variable f : hom A x y

#def precompose-pointed-fiber-boundary uses (extext A seg-A z x y zero-z f)
  ( s t : A)
  ( g : hom A s t)
  ( q : zero-morphism A seg-A z zero-z t y = zero-morphism A seg-A z zero-z t y)
  : let D := hom A t x in
    let V := hom A t y in
    let E := hom A s x in
    let W := hom A s y in
    let tx := zero-morphism A seg-A z zero-z t x in
    let ty := zero-morphism A seg-A z zero-z t y in
    let sx := zero-morphism A seg-A z zero-z s x in
    let sy := zero-morphism A seg-A z zero-z s y in
    let post-t := postcomp-is-segal A seg-A x y f t in
    let post-s := postcomp-is-segal A seg-A x y f s in
    let pre := comp-is-segal A seg-A s t y g in
    let absorb-t := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let absorb-s := postcompose-zero-morphism extext A seg-A z zero-z s x y f in
    let base-path := precompose-zero-morphism extext A seg-A z zero-z s t y g in
    let lifted := conjugate-loop-along-path W sy (pre ty) (rev W (pre ty) sy base-path)
      (ap V W ty ty pre q) in
    precompose-representable-fiber-data extext A seg-A z x y zero-z f s t g
      (pointed-fiber-boundary D V post-t tx ty absorb-t q) =
    pointed-fiber-boundary E W post-s sx sy absorb-s lifted
  :=
    let D := hom A t x in
    let V := hom A t y in
    let E := hom A s x in
    let W := hom A s y in
    let tx := zero-morphism A seg-A z zero-z t x in
    let ty := zero-morphism A seg-A z zero-z t y in
    let sx := zero-morphism A seg-A z zero-z s x in
    let sy := zero-morphism A seg-A z zero-z s y in
    let post-t := postcomp-is-segal A seg-A x y f t in
    let post-s := postcomp-is-segal A seg-A x y f s in
    let pre := comp-is-segal A seg-A s t y g in
    let g-zero := comp-is-segal A seg-A s t x g tx in
    let w0 := post-s g-zero in
    let w1 := pre (post-t tx) in
    let w2 := pre ty in
    let absorb-t := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let absorb-s := postcompose-zero-morphism extext A seg-A z zero-z s x y f in
    let base-path := precompose-zero-morphism extext A seg-A z zero-z s t y g in
    let source-path := precompose-zero-morphism extext A seg-A z zero-z s t x g in
    let source-image := ap E W g-zero sx post-s source-path in
    let assoc := associative-is-segal extext A seg-A s t x y g tx f in
    let image-absorb := ap V W (post-t tx) ty pre absorb-t in
    let image-q := ap V W ty ty pre q in
    let input := concat V (post-t tx) ty ty absorb-t q in
    let input-image := ap V W (post-t tx) ty pre input in
    let lifted := conjugate-loop-along-path W sy w2 (rev W w2 sy base-path) image-q in
    let left := triple-concat W w0 w1 w2 sy assoc input-image base-path in
    let right := concat W (post-s sx) sy sy absorb-s lifted in
    let grouped := concat W w0 w1 sy assoc
      (concat W w1 w2 sy (concat W w1 w2 w2 image-absorb image-q) base-path) in
    let expanded := quadruple-concat W w0 w1 w2 w2 sy assoc image-absorb image-q base-path in
    let prefix := concat W w0 w1 w2 assoc image-absorb in
    let pre-path := concat W w0 w2 sy prefix base-path in
    let mixed-path := triple-concat W w0 w1 w2 sy assoc image-absorb base-path in
    let post-path := concat W w0 (post-s sx) sy source-image absorb-s in
    let expanded-grouped := triple-concat W w0 w2 w2 sy prefix image-q base-path in
    let expanded-path := triple-concat (w0 = sy) left grouped expanded expanded-grouped
      (concat-eq-right W w0 w1 sy assoc (concat W w1 w2 sy input-image base-path)
        (concat W w1 w2 sy (concat W w1 w2 w2 image-absorb image-q) base-path)
        (concat-eq-left W w1 w2 sy input-image (concat W w1 w2 w2 image-absorb image-q)
          (ap-concat V W (post-t tx) ty ty pre absorb-t q) base-path))
      (concat-eq-right W w0 w1 sy assoc
        (concat W w1 w2 sy (concat W w1 w2 w2 image-absorb image-q) base-path)
        (concat W w1 w2 sy image-absorb (concat W w2 w2 sy image-q base-path))
        (associative-concat W w1 w2 w2 sy image-absorb image-q base-path))
      (rev-associative-concat W w0 w1 w2 sy assoc image-absorb (concat W w2 w2 sy image-q base-path)) in
    let before-mixed := concat W w0 sy sy pre-path lifted in
    let after-mixed := concat W w0 sy sy mixed-path lifted in
    let after-post := concat W w0 sy sy post-path lifted in
    let paths := quintuple-concat (w0 = sy) left expanded-grouped before-mixed after-mixed after-post
      (concat W w0 (post-s sx) sy source-image right)
      expanded-path
      (append-loop-before-basepoint-change W w0 w2 sy prefix base-path image-q)
      (concat-eq-left W w0 sy sy pre-path mixed-path
        (associative-concat W w0 w1 w2 sy assoc image-absorb base-path) lifted)
      (concat-eq-left W w0 sy sy mixed-path post-path
        (rev (w0 = sy) post-path mixed-path (zero-absorption-interchange extext A seg-A z zero-z s t x y g f)) lifted)
      (associative-concat W w0 (post-s sx) sy sy source-image absorb-s lifted) in
    path-in-homotopy-fiber-from-source-path E W post-s sy g-zero sx source-path left right paths

#end precompose-pointed-boundary

#section chosen-loop-boundary-precomposition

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

#def represented-chosen-loop-boundary-at-test uses (extext A seg-A k x z y zero-z i f null universal fibers)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)))
  : let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let oy := first loop in
    let q := first (second loop) in
    let boundary := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let classify := first (equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t) in
    let D := hom A t x in
    let W := hom A t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    classify (comp-is-segal A seg-A t oy k h boundary) =
      pointed-fiber-boundary D W post zx zy absorb
        (represented-path-in-loop-square extext A seg-A z zero-z t y oy q h)
  :=
    let loop := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let oy := first loop in
    let q := first (second loop) in
    let lift := realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers in
    let boundary := first lift in
    let comparison := first (second lift) in
    let E-start := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal oy in
    let E-end := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    let f0 := comp-is-segal A seg-A t oy k h boundary in
    let D0 := hom A oy x in
    let V := hom A oy y in
    let D := hom A t x in
    let W := hom A t y in
    let zx0 := zero-morphism A seg-A z zero-z oy x in
    let zy0 := zero-morphism A seg-A z zero-z oy y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post0 := postcomp-is-segal A seg-A x y f oy in
    let post := postcomp-is-segal A seg-A x y f t in
    let F0 := fib D0 V post0 zy0 in
    let F1 := fib D W post zy in
    let pre-fiber := precompose-representable-fiber-data extext A seg-A z x y zero-z f t oy h in
    let absorb0 := postcompose-zero-morphism extext A seg-A z zero-z oy x y f in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let b0 := pointed-fiber-boundary D0 V post0 zx0 zy0 absorb0 q in
    let b1 := pointed-fiber-boundary D W post zx zy absorb in
    let pre := comp-is-segal A seg-A t oy y h in
    let pre-absorb := precompose-zero-morphism extext A seg-A z zero-z t oy y h in
    let path-normal := conjugate-loop-along-path W zy (pre zy0) (rev W (pre zy0) zy pre-absorb)
      (ap V W zy0 zy0 pre q) in
    let represented := represented-path-in-loop-square extext A seg-A z zero-z t y oy q h in
    quadruple-concat F1 (first E-end f0) (pre-fiber (first E-start boundary)) (pre-fiber b0)
      (b1 path-normal) (b1 represented)
      (equiv-hom-fiber-precomposition extext A seg-A z x y zero-z f k i null universal t oy h boundary)
      (ap F0 F1 (first E-start boundary) b0 pre-fiber comparison)
      (precompose-pointed-fiber-boundary extext A seg-A z x y zero-z f t oy h q)
      (ap (zy = zy) F1 path-normal represented b1
        (rev (zy = zy) represented path-normal
          (represented-path-in-loop-square-via-precomposition-absorption extext A seg-A z zero-z t y oy q h)))

#end chosen-loop-boundary-precomposition
```
