# The chosen loop nullhomotopy comparison on the identity arrow

```rzk
#lang rzk-1

#def chosen-loop-nullhomotopy-naturality-at-identity
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  ( x : A)
  : let data := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x in
    let t := first data in
    let W := hom A t x in
    let zero := zero-morphism A seg-A z zero-z t x in
    let ell := first (second data) in
    let L := comp-is-segal A seg-A t t x (id-hom A t) in
    let R := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let K := \ (a : W) → zig-zag-concat W (L a) a (R a)
      (id-comp-is-segal A seg-A t x a) (comp-id-is-segal A seg-A t x a) in
    chosen-loop-nullhomotopy-naturality extext A seg-A z zero-z fibers x x (id-hom A x) =
      nat-htpy W W L R K zero zero ell
  :=
    let data := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x in
    let t := first data in
    let W := hom A t x in
    let zero := zero-morphism A seg-A z zero-z t x in
    let ell := first (second data) in
    let L := comp-is-segal A seg-A t t x (id-hom A t) in
    let R := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let h : (q : Δ¹ → W) → L (q 1₂) = R (q 0₂) :=
      \ q → comp-eq-square-is-segal A seg-A (\ (s , r) → q r s) in
    constant-edge-naturality-is-unit-naturality W W L R h extext zero zero ell
```
