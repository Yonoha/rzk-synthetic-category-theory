# The marked precomposition and postcomposition unit certificates

```rzk
#lang rzk-1

#def pointed-map-unit-certification
  ( W : U)
  ( F : W → W)
  ( q : (a : W) → F a = a)
  ( b : W)
  ( m : F b = b)
  ( coherent : m = q b)
  : pointed-map-homotopy-type W W b b (F , rev W (F b) b m) (identity W , refl)
  :=
    let mark := rev W (F b) b m in
    let begin := concat W b (F b) b mark (q b) in
    let same := concat W b (F b) b mark m in
    let change := ap (F b = b) (b = b) (q b) m (concat W b (F b) b mark)
      (rev (F b = b) m (q b) coherent) in
    (q , concat (b = b) begin same refl change (left-inverse-concat W (F b) b m))

#def actual-marked-precomposition-unit
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( t x : A)
  : let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let F := comp-is-segal A seg-A t t x (id-hom A t) in
    let m := precompose-zero-morphism extext A seg-A z zero-z t t x (id-hom A t) in
    pointed-map-homotopy-type W W b b (F , rev W (F b) b m) (identity W , refl)
  :=
    let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let F := comp-is-segal A seg-A t t x (id-hom A t) in
    let m := precompose-zero-morphism extext A seg-A z zero-z t t x (id-hom A t) in
    pointed-map-unit-certification W F (id-comp-is-segal A seg-A t x) b m
      (precompose-zero-morphism-at-identity extext A seg-A t z x zero-z)

#def actual-marked-postcomposition-unit
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( t x : A)
  : let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let F := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x x (id-hom A x) in
    pointed-map-homotopy-type W W b b (F , rev W (F b) b m) (identity W , refl)
  :=
    let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let F := postcomp-is-segal A seg-A x x (id-hom A x) t in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x x (id-hom A x) in
    pointed-map-unit-certification W F (comp-id-is-segal A seg-A t x) b m
      (postcompose-zero-morphism-at-identity extext A seg-A z zero-z t x)
```
