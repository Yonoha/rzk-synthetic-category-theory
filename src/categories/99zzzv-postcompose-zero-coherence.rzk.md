# Coherence of actual postcomposition absorption

The canonical absorption of the zero arrow after two composable maps
agrees with their two absorptions and the actual Segal associator.
The path calculation uses initiality for the two contracted paths
and the Segal pentagon for their whiskering. Canonical absorption
also respects paths of the postcomposing arrow. See Riehl–Shulman
Proposition 5.9, Cnossen Definition 4.1.1 and Theorem 4.2.2,
and HoTT Book §§2.1–2.2 and Lemma 2.4.3.

```rzk
#lang rzk-1

#section postcompose-zero-coherence

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def postcompose-zero-morphism-by-initial-contraction uses (extext A seg-A z zero-z)
  ( t x y : A)
  ( f : hom A x y)
  : let e := first (second zero-z t) in
    let out-x := first (first zero-z x) in
    let out-y := first (first zero-z y) in
    let c := comp-is-segal A seg-A z x y out-x f in
    let W := hom A t y in
    let pre := comp-is-segal A seg-A t z y e in
    let zero-x := zero-morphism A seg-A z zero-z t x in
    let zero-y := zero-morphism A seg-A z zero-z t y in
    postcompose-zero-morphism extext A seg-A z zero-z t x y f =
      concat W (comp-is-segal A seg-A t x y zero-x f) (pre c) zero-y
        (associative-is-segal extext A seg-A t z x y e out-x f)
        (ap (hom A z y) W c out-y pre (all-elements-equal-is-contr (hom A z y) (first zero-z y) c out-y))
  :=
    let e := first (second zero-z t) in
    let out-x := first (first zero-z x) in
    let out-y := first (first zero-z y) in
    let c := comp-is-segal A seg-A z x y out-x f in
    let W := hom A t y in
    let pre := comp-is-segal A seg-A t z y e in
    let zero-x := zero-morphism A seg-A z zero-z t x in
    let zero-y := zero-morphism A seg-A z zero-z t y in
    concat-eq-right W (comp-is-segal A seg-A t x y zero-x f) (pre c) zero-y
      (associative-is-segal extext A seg-A t z x y e out-x f)
      (zero-morphism-factorization A seg-A z zero-z t y e c)
      (ap (hom A z y) W c out-y pre (all-elements-equal-is-contr (hom A z y) (first zero-z y) c out-y))
      (zero-factorization-at-canonical-terminal-leg A seg-A z zero-z t y c)

#def postcompose-zero-morphism-path-naturality uses (extext A seg-A z zero-z)
  ( t x y : A)
  ( f g : hom A x y)
  ( p : f = g)
  : let D := hom A x y in
    let W := hom A t y in
    let post := comp-is-segal A seg-A t x y (zero-morphism A seg-A z zero-z t x) in
    let zero-y := zero-morphism A seg-A z zero-z t y in
    concat W (post f) (post g) zero-y (ap D W f g post p)
      (postcompose-zero-morphism extext A seg-A z zero-z t x y g) =
      postcompose-zero-morphism extext A seg-A z zero-z t x y f
  :=
    let D := hom A x y in
    let W := hom A t y in
    let post := comp-is-segal A seg-A t x y (zero-morphism A seg-A z zero-z t x) in
    let zero-y := zero-morphism A seg-A z zero-z t y in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y in
    ind-path D f
      (\ g' p' → concat W (post f) (post g') zero-y (ap D W f g' post p') (absorb g') = absorb f)
      (left-unit-concat W (post f) zero-y (absorb f)) g p

#def postcompose-zero-morphism-composite uses (extext A seg-A z zero-z)
  ( t x y w : A)
  ( f : hom A x y)
  ( g : hom A y w)
  : let V := hom A t y in
    let W := hom A t w in
    let zero-x := zero-morphism A seg-A z zero-z t x in
    let zero-y := zero-morphism A seg-A z zero-z t y in
    let zero-w := zero-morphism A seg-A z zero-z t w in
    let post := postcomp-is-segal A seg-A y w g t in
    let fg := comp-is-segal A seg-A x y w f g in
    let fzero := comp-is-segal A seg-A t x y zero-x f in
    concat W (post fzero) (post zero-y) zero-w
      (ap V W fzero zero-y post (postcompose-zero-morphism extext A seg-A z zero-z t x y f))
      (postcompose-zero-morphism extext A seg-A z zero-z t y w g)
    = concat W (post fzero) (comp-is-segal A seg-A t x w zero-x fg) zero-w
      (associative-is-segal extext A seg-A t x y w zero-x f g)
      (postcompose-zero-morphism extext A seg-A z zero-z t x w fg)
  :=
    let e := first (second zero-z t) in
    let from-x := first (first zero-z x) in
    let from-y := first (first zero-z y) in
    let from-w := first (first zero-z w) in
    let zero-x := zero-morphism A seg-A z zero-z t x in
    let zero-y := zero-morphism A seg-A z zero-z t y in
    let zero-w := zero-morphism A seg-A z zero-z t w in
    let V := hom A t y in
    let W := hom A t w in
    let L := hom A z y in
    let M := hom A z w in
    let pre-y := comp-is-segal A seg-A t z y e in
    let pre-w := comp-is-segal A seg-A t z w e in
    let post := postcomp-is-segal A seg-A y w g t in
    let post-zero := postcomp-is-segal A seg-A y w g z in
    let fg := comp-is-segal A seg-A x y w f g in
    let d-f := comp-is-segal A seg-A z x y from-x f in
    let d-g := post-zero from-y in
    let d-fg := comp-is-segal A seg-A z x w from-x fg in
    let fzero := comp-is-segal A seg-A t x y zero-x f in
    let x0 := post fzero in
    let x1 := post (pre-y d-f) in
    let x2 := post zero-y in
    let x3 := pre-w d-g in
    let y0 := comp-is-segal A seg-A t x w zero-x fg in
    let y1 := pre-w d-fg in
    let y2 := pre-w (post-zero d-f) in
    let kf := all-elements-equal-is-contr L (first zero-z y) d-f from-y in
    let kg := all-elements-equal-is-contr M (first zero-z w) d-g from-w in
    let kfg := all-elements-equal-is-contr M (first zero-z w) d-fg from-w in
    let low := associative-is-segal extext A seg-A z x y w from-x f g in
    let low-q := ap L M d-f from-y post-zero kf in
    let af := associative-is-segal extext A seg-A t z x y e from-x f in
    let af-end := ap L V d-f from-y pre-y kf in
    let pa := ap V W fzero (pre-y d-f) post af in
    let qa := ap V W (pre-y d-f) zero-y post af-end in
    let ag := associative-is-segal extext A seg-A t z y w e from-y g in
    let tail := ap M W d-g from-w pre-w kg in
    let a-short := associative-is-segal extext A seg-A t x y w zero-x f g in
    let b-short := associative-is-segal extext A seg-A t z x w e from-x fg in
    let c-long := ap M W (post-zero d-f) d-fg pre-w low in
    let b-long := associative-is-segal extext A seg-A t z y w e d-f g in
    let image-q := ap M W (post-zero d-f) d-g pre-w low-q in
    let end-path := ap M W d-fg from-w pre-w kfg in
    let absorb-f := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let absorb-g := postcompose-zero-morphism extext A seg-A z zero-z t y w g in
    let absorb-fg := postcompose-zero-morphism extext A seg-A z zero-z t x w fg in
    let fg-normal := concat W y0 y1 zero-w b-short end-path in
    let f-image := ap V W fzero zero-y post absorb-f in
    let image-normal := concat W x0 x1 x2 pa qa in
    let image-f := concat (x0 = x2) f-image
      (ap V W fzero zero-y post (concat V fzero (pre-y d-f) zero-y af af-end)) image-normal
      (ap (fzero = zero-y) (x0 = x2) absorb-f
        (concat V fzero (pre-y d-f) zero-y af af-end) (ap V W fzero zero-y post)
        (postcompose-zero-morphism-by-initial-contraction t x y f))
      (ap-concat V W fzero (pre-y d-f) zero-y post af af-end) in
    let start := concat W x0 x2 zero-w f-image absorb-g in
    let left-normal := quadruple-concat W x0 x1 x2 x3 zero-w pa qa ag tail in
    let first-step := triple-concat (x0 = zero-w) start
      (concat W x0 x2 zero-w image-normal absorb-g)
      (concat W x0 x2 zero-w image-normal (concat W x2 x3 zero-w ag tail)) left-normal
      (concat-eq-left W x0 x2 zero-w f-image image-normal image-f absorb-g)
      (concat-eq-right W x0 x2 zero-w image-normal absorb-g (concat W x2 x3 zero-w ag tail)
        (postcompose-zero-morphism-by-initial-contraction t y w g))
      (associative-concat W x0 x1 x2 zero-w pa qa (concat W x2 x3 zero-w ag tail)) in
    let q-ag := concat W x1 x2 x3 qa ag in
    let b-image := concat W x1 y2 x3 b-long image-q in
    let q-action := rev (x1 = x2) (ap L W d-f from-y (comp L V W post pre-y) kf) qa
      (ap-comp L V W d-f from-y pre-y post kf) in
    let img-action := ap-comp L M W d-f from-y post-zero pre-w kf in
    let middle-path := naturality-of-homotopy-with-specified-path-actions L W
      (comp L V W post pre-y) (comp L M W pre-w post-zero)
      (\ h → associative-is-segal extext A seg-A t z y w e h g)
      d-f from-y kf qa image-q q-action img-action in
    let middle-left := triple-concat W x0 x1 x3 zero-w pa q-ag tail in
    let middle-right := triple-concat W x0 x1 x3 zero-w pa b-image tail in
    let long-before := quadruple-concat W x0 x1 y2 x3 zero-w pa b-long image-q tail in
    let second-step := quadruple-concat (x0 = zero-w) left-normal middle-left middle-right long-before
      (quadruple-concat W x0 x1 y2 y1 zero-w pa b-long c-long end-path)
      (concat-eq-right W x0 x1 zero-w pa (triple-concat W x1 x2 x3 zero-w qa ag tail)
        (concat W x1 x3 zero-w q-ag tail) (rev-associative-concat W x1 x2 x3 zero-w qa ag tail))
      (concat-eq-right W x0 x1 zero-w pa (concat W x1 x3 zero-w q-ag tail)
        (concat W x1 x3 zero-w b-image tail) (concat-eq-left W x1 x3 zero-w q-ag b-image middle-path tail))
      (concat-eq-right W x0 x1 zero-w pa (concat W x1 x3 zero-w b-image tail)
        (triple-concat W x1 y2 x3 zero-w b-long image-q tail)
        (associative-concat W x1 y2 x3 zero-w b-long image-q tail))
      (concat-eq-right W x0 x1 zero-w pa
        (concat W x1 y2 zero-w b-long (concat W y2 x3 zero-w image-q tail))
        (concat W x1 y2 zero-w b-long (concat W y2 y1 zero-w c-long end-path))
        (concat-eq-right W x1 y2 zero-w b-long (concat W y2 x3 zero-w image-q tail)
          (concat W y2 y1 zero-w c-long end-path)
          (triple-concat (y2 = zero-w)
            (concat W y2 x3 zero-w image-q tail)
            (ap M W (post-zero d-f) from-w pre-w (concat M (post-zero d-f) d-g from-w low-q kg))
            (ap M W (post-zero d-f) from-w pre-w (concat M (post-zero d-f) d-fg from-w low kfg))
            (concat W y2 y1 zero-w c-long end-path)
            (rev (y2 = zero-w)
              (ap M W (post-zero d-f) from-w pre-w (concat M (post-zero d-f) d-g from-w low-q kg))
              (concat W y2 x3 zero-w image-q tail)
              (ap-concat M W (post-zero d-f) d-g from-w pre-w low-q kg))
            (ap ((post-zero d-f) = from-w) (y2 = zero-w)
              (concat M (post-zero d-f) d-g from-w low-q kg)
              (concat M (post-zero d-f) d-fg from-w low kfg)
              (ap M W (post-zero d-f) from-w pre-w)
              (all-paths-equal-is-contr M (first zero-z w) (post-zero d-f) from-w
                (concat M (post-zero d-f) d-g from-w low-q kg) (concat M (post-zero d-f) d-fg from-w low kfg)))
            (ap-concat M W (post-zero d-f) d-fg from-w pre-w low kfg)))) in
    let long := triple-concat W x0 x1 y2 y1 pa b-long c-long in
    let short := concat W x0 y0 y1 a-short b-short in
    let regroup := concat W x0 x1 zero-w pa (concat W x1 y1 zero-w
      (concat W x1 y2 y1 b-long c-long) end-path) in
    let pentagon := segal-associator-pentagon extext A seg-A t z x y w e from-x f g in
    let third-step := quintuple-concat (x0 = zero-w)
      (quadruple-concat W x0 x1 y2 y1 zero-w pa b-long c-long end-path)
      regroup (concat W x0 y1 zero-w long end-path)
      (concat W x0 y1 zero-w short end-path)
      (concat W x0 y0 zero-w a-short fg-normal)
      (concat W x0 y0 zero-w a-short absorb-fg)
      (concat-eq-right W x0 x1 zero-w pa (triple-concat W x1 y2 y1 zero-w b-long c-long end-path)
        (concat W x1 y1 zero-w (concat W x1 y2 y1 b-long c-long) end-path)
        (rev-associative-concat W x1 y2 y1 zero-w b-long c-long end-path))
      (rev-associative-concat W x0 x1 y1 zero-w pa (concat W x1 y2 y1 b-long c-long) end-path)
      (concat-eq-left W x0 y1 zero-w long short (rev (x0 = y1) short long pentagon) end-path)
      (associative-concat W x0 y0 y1 zero-w a-short b-short end-path)
      (concat-eq-right W x0 y0 zero-w a-short fg-normal absorb-fg
        (rev (y0 = zero-w) absorb-fg fg-normal (postcompose-zero-morphism-by-initial-contraction t x w fg))) in
    triple-concat (x0 = zero-w) start left-normal
      (quadruple-concat W x0 x1 y2 y1 zero-w pa b-long c-long end-path)
      (concat W x0 y0 zero-w a-short absorb-fg) first-step second-step third-step

#end postcompose-zero-coherence
```
