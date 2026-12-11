# The marked certificate attached to the zero absorption zigzag

```rzk
#lang rzk-1

#def reverse-absorption-zigzag-certificate
  ( W : U)
  ( a b c : W)
  ( m : a = b)
  ( n : c = b)
  : concat W b a c (rev W a b m) (zig-zag-concat W a b c m n) = rev W c b n
  :=
    retraction-preconcat W a b c m (rev W c b n)

#def zigzag-certificate-from-specified-absorption
  ( W : U)
  ( a b c : W)
  ( m : a = b)
  ( n : c = b)
  ( q : a = c)
  ( k : q = zig-zag-concat W a b c m n)
  : concat W b a c (rev W a b m) q = rev W c b n
  :=
    let red := zig-zag-concat W a b c m n in
    let pre := concat W b a c (rev W a b m) in
    concat (b = c) (pre q) (pre red) (rev W c b n)
      (ap (a = c) (b = c) q red pre k)
      (reverse-absorption-zigzag-certificate W a b c m n)

#section chosen-marked-loop-map-comparison

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y : A
#variable f : hom A x y

#def zero-absorption-certificate-for-chosen-loop-map
  uses (extext A seg-A z zero-z fibers x y f)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let q := O y in
    let W := hom A t y in
    let k := ap-hom A A O x y f in
    let b := zero-morphism A seg-A z zero-z t y in
    let L := comp-is-segal A seg-A t q y k (zero-morphism A seg-A z zero-z q y) in
    let R := postcomp-is-segal A seg-A x y f t (zero-morphism A seg-A z zero-z t x) in
    let m := precompose-zero-morphism extext A seg-A z zero-z t q y k in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let nat := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f in
    concat W b L R (rev W L b m) nat = rev W R b n
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let q := O y in
    let W := hom A t y in
    let k := ap-hom A A O x y f in
    let b := zero-morphism A seg-A z zero-z t y in
    let L := comp-is-segal A seg-A t q y k (zero-morphism A seg-A z zero-z q y) in
    let R := postcomp-is-segal A seg-A x y f t (zero-morphism A seg-A z zero-z t x) in
    let m := precompose-zero-morphism extext A seg-A z zero-z t q y k in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let nat := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f in
    zigzag-certificate-from-specified-absorption W L b R m n nat
      (zero-naturality-path-agrees-with-absorption extext A seg-A z zero-z O (identity A) x y f)

#def represented-original-loop-action-through-zero-naturality
  uses (extext A seg-A z zero-z fibers x y f)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let W := hom A t y in
    let b := zero-morphism A seg-A z zero-z t y in
    let F := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t y) in
    F (ap-hom A A O x y f) = marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x y f
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let q := O y in
    let W := hom A t y in
    let k := ap-hom A A O x y f in
    let b := zero-morphism A seg-A z zero-z t y in
    let bx := zero-morphism A seg-A z zero-z t x in
    let by := zero-morphism A seg-A z zero-z q y in
    let raw-x := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)) in
    let raw-y := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)) in
    let pre := comp-is-segal A seg-A t q y k in
    let post := postcomp-is-segal A seg-A x y f t in
    let L := pre by in
    let R := post bx in
    let m := precompose-zero-morphism extext A seg-A z zero-z t q y k in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let nat := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f in
    let ell := ap (hom A q y) W by by pre raw-y in
    let rr := ap (hom A t x) W bx bx post raw-x in
    let mr := rev W L b m in
    let nr := rev W R b n in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t y) in
    let target := marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x y f in
    triple-concat (b = b) (eval k)
      (conjugate-loop-along-path W b L mr ell) (conjugate-loop-along-path W b R nr rr) target
      (represented-path-in-loop-square-via-precomposition-absorption extext A seg-A z zero-z t y q raw-y k)
      (conjugated-action-from-naturality-equation W b L R ell rr nat mr nr
        zero-absorption-certificate-for-chosen-loop-map
        (chosen-loop-nullhomotopy-naturality extext A seg-A z zero-z fibers x y f))
      (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t x y f raw-x)

#end chosen-marked-loop-map-comparison
```
