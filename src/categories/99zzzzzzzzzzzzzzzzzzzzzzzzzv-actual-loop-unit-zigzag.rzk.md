# The actual loop identity naturality compares the two marked units

```rzk
#lang rzk-1

#def actual-loop-identity-naturality-through-marked-units
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  ( x : A)
  : let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x in
    let t := first loops in
    let ell := first (second loops) in
    let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let L := comp-is-segal A seg-A t t x (id-hom A t) in
    let R := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let h := id-comp-is-segal A seg-A t x in
    let k := comp-id-is-segal A seg-A t x in
    let m := precompose-zero-morphism extext A seg-A z zero-z t t x (id-hom A t) in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t x x (id-hom A x) in
    let hm := precompose-zero-morphism-at-identity extext A seg-A t z x zero-z in
    let hn := postcompose-zero-morphism-at-identity extext A seg-A z zero-z t x in
    let p := rev W (L b) b m in
    let q := rev W (R b) b n in
    let left := ap W W b b L ell in
    let right := ap W W b b R ell in
    let l0 := conjugate-loop-along-path W b (L b) p left in
    let r0 := conjugate-loop-along-path W b (R b) q right in
    let identity-action := conjugate-loop-along-path W b b refl (ap W W b b (identity W) ell) in
    let unitL := actual-marked-precomposition-unit extext A seg-A z zero-z t x in
    let unitR := actual-marked-postcomposition-unit extext A seg-A z zero-z t x in
    let cut := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x x (id-hom A x) in
    let marker := second (unit-zigzag-pointed-certificate W b L R h k m n hm hn) in
    conjugated-action-from-naturality-equation W b (L b) (R b) left right cut p q marker
      (chosen-loop-nullhomotopy-naturality extext A seg-A z zero-z fibers x x (id-hom A x)) =
    zig-zag-concat (b = b) l0 identity-action r0
      (conjugated-ap-loops-agree-for-homotopy W W L (identity W) h b b p refl (second unitL) ell)
      (conjugated-ap-loops-agree-for-homotopy W W R (identity W) k b b q refl (second unitR) ell)
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x in
    let t := first loops in
    let ell := first (second loops) in
    let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let L := comp-is-segal A seg-A t t x (id-hom A t) in
    let R := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let h := id-comp-is-segal A seg-A t x in
    let k := comp-id-is-segal A seg-A t x in
    let m := precompose-zero-morphism extext A seg-A z zero-z t t x (id-hom A t) in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t x x (id-hom A x) in
    let hm := precompose-zero-morphism-at-identity extext A seg-A t z x zero-z in
    let hn := postcompose-zero-morphism-at-identity extext A seg-A z zero-z t x in
    let p := rev W (L b) b m in
    let q := rev W (R b) b n in
    let left := ap W W b b L ell in
    let right := ap W W b b R ell in
    let l0 := conjugate-loop-along-path W b (L b) p left in
    let r0 := conjugate-loop-along-path W b (R b) q right in
    let identity-action := conjugate-loop-along-path W b b refl (ap W W b b (identity W) ell) in
    let unitL := actual-marked-precomposition-unit extext A seg-A z zero-z t x in
    let unitR := actual-marked-postcomposition-unit extext A seg-A z zero-z t x in
    let cut := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x x (id-hom A x) in
    let marker := second (unit-zigzag-pointed-certificate W b L R h k m n hm hn) in
    let F := conjugated-action-from-naturality-equation W b (L b) (R b) left right cut p q marker in
    let actual := chosen-loop-nullhomotopy-naturality extext A seg-A z zero-z fibers x x (id-hom A x) in
    let generic := nat-htpy W W L R (\ (v : W) → zig-zag-concat W (L v) v (R v) (h v) (k v)) b b ell in
    let D := concat W (L b) (L b) (R b) left cut = concat W (L b) (R b) (R b) cut right in
    let first-step := ap D (l0 = r0) actual generic F
      (chosen-loop-nullhomotopy-naturality-at-identity extext A seg-A z zero-z fibers x) in
    let goal := zig-zag-concat (b = b) l0 identity-action r0
      (conjugated-ap-loops-agree-for-homotopy W W L (identity W) h b b p refl (second unitL) ell)
      (conjugated-ap-loops-agree-for-homotopy W W R (identity W) k b b q refl (second unitR) ell) in
    concat (l0 = r0) (F actual) (F generic) goal first-step
      (conjugated-action-of-unit-certificates-from-naturality W b L R h k m n hm hn funext ell)
```
