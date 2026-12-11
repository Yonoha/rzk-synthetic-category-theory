# Unit normalization for actual pointed loop actions

```rzk
#lang rzk-1

#def postcompose-zero-morphism-at-identity
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( t x : A)
  : postcompose-zero-morphism extext A seg-A z zero-z t x x (id-hom A x) =
    comp-id-is-segal A seg-A t x (zero-morphism A seg-A z zero-z t x)
  :=
    let H := hom A z x in
    let D := hom A t z in
    let V := hom A t x in
    let from := first (first zero-z x) in
    let to-zero := first (second zero-z t) in
    let id := id-hom A x in
    let a := comp-is-segal A seg-A z x x from id in
    let pre := comp-is-segal A seg-A t z x to-zero in
    let zer := pre from in
    let start := comp-is-segal A seg-A t x x zer id in
    let mid := pre a in
    let assoc := associative-is-segal extext A seg-A t z x x to-zero from id in
    let old := zero-morphism-factorization A seg-A z zero-z t x to-zero a in
    let c := all-elements-equal-is-contr D (second zero-z t) to-zero to-zero in
    let ap-c := ap D V to-zero to-zero (\ h → comp-is-segal A seg-A t z x h a) c in
    let d := all-elements-equal-is-contr H (first zero-z x) a from in
    let u := comp-id-is-segal A seg-A z x from in
    let via-d := ap H V a from pre d in
    let via-u := ap H V a from pre u in
    let cancel := ap (to-zero = to-zero) (mid = mid) c refl
      (ap D V to-zero to-zero (\ h → comp-is-segal A seg-A t z x h a))
      (all-paths-equal-is-contr D (second zero-z t) to-zero to-zero c refl) in
    let cleaned := triple-concat (mid = zer) old (concat V mid mid zer refl via-d) via-d via-u
      (concat-eq-left V mid mid zer ap-c refl cancel via-d)
      (left-unit-concat V mid zer via-d)
      (ap (a = from) (mid = zer) d u (ap H V a from pre)
        (all-paths-equal-is-contr H (first zero-z x) a from d u)) in
    concat (start = zer)
      (concat V start mid zer assoc old)
      (concat V start mid zer assoc via-u)
      (comp-id-is-segal A seg-A t x zer)
      (concat-eq-right V start mid zer assoc old via-u cleaned)
      (segal-associator-right-identity-coherence extext A seg-A t z x to-zero from)

#def pointed-postcomposition-action-at-identity
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( t x : A)
  ( ell : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let H := hom A t x in
    let zx := zero-morphism A seg-A z zero-z t x in
    let P := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x x (id-hom A x) in
    change-cone-path-endpoints H (P zx) (P zx) zx zx (ap H H zx zx P ell) m m = ell
  :=
    let H := hom A t x in
    let zx := zero-morphism A seg-A z zero-z t x in
    let C := zx = zx in
    let id := id-hom A x in
    let P := postcomp-is-segal A seg-A x x id t in
    let q := comp-id-is-segal A seg-A t x in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x x id in
    let p := rev H (P zx) zx m in
    let move := change-cone-path-endpoints H (P zx) (P zx) zx zx (ap H H zx zx P ell) m m in
    let from := conjugate-loop-along-path H zx (P zx) p (ap H H zx zx P ell) in
    let to := conjugate-loop-along-path H zx zx refl (ap H H zx zx (identity H) ell) in
    let h := postcompose-zero-morphism-at-identity extext A seg-A z zero-z t x in
    let same := concat C (concat H zx (P zx) zx p (q zx)) (concat H zx (P zx) zx p m) refl
      (ap (P zx = zx) C (q zx) m (concat H zx (P zx) zx p)
        (rev (P zx = zx) m (q zx) h))
      (left-inverse-concat H (P zx) zx m) in
    quadruple-concat C move from to (ap H H zx zx (identity H) ell) ell
      (rev C from move (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t x x id ell))
      (conjugated-ap-loops-agree-for-homotopy H H P (identity H) q zx zx p refl same ell)
      (left-unit-concat H zx zx (ap H H zx zx (identity H) ell))
      (ap-id H zx zx ell)
```
