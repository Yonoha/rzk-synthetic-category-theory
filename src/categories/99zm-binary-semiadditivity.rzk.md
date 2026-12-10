# The binary coproduct comparison is an isomorphism

In a pointed Segal type with a chosen bicartesian square structure,
the square on the coordinate inclusions makes the binary product a
coproduct as well. The two coproduct universal properties then detect
the canonical comparison as an isomorphism. This proves the binary
comparison in the semiadditivity condition of Cnossen, *Stable Homotopy
Theory and Higher Algebra*, Definition 4.2.15 and Lemma 4.2.17.

```rzk
#lang rzk-1

#def is-iso-coproduct-to-product-comparison
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( stable : has-chosen-bicartesian-square-structure extext A seg-A)
  ( x y coproduct prod : A)
  ( ix : hom A x coproduct)
  ( iy : hom A y coproduct)
  ( px : hom A prod x)
  ( py : hom A prod y)
  ( universal-coproduct : has-binary-coproduct-hom-mapping-property A seg-A x y coproduct ix iy)
  ( universal-product : has-binary-product-hom-mapping-property A seg-A prod x y px py)
  : is-iso-arrow A seg-A coproduct prod
      (first (coproduct-to-product-comparison A seg-A z zero-z x y coproduct prod
        ix iy px py universal-coproduct universal-product))
  :=
    let comparison := coproduct-to-product-comparison A seg-A z zero-z x y coproduct prod
      ix iy px py universal-coproduct universal-product in
    let c := first comparison in
    let jx := comp-is-segal A seg-A x coproduct prod ix c in
    let jy := comp-is-segal A seg-A y coproduct prod iy c in
    let qx := comp-is-segal A seg-A coproduct prod x c px in
    let qy := comp-is-segal A seg-A coproduct prod y c py in
    let rx := restrict-to-binary-coproduct-legs A seg-A x y coproduct x ix iy qx in
    let ry := restrict-to-binary-coproduct-legs A seg-A x y coproduct y ix iy qy in
    let x-target : product (hom A x x) (hom A y x) :=
      (id-hom A x , zero-morphism A seg-A z zero-z y x) in
    let y-target : product (hom A x y) (hom A y y) :=
      (zero-morphism A seg-A z zero-z x y , id-hom A y) in
    let (x-components , y-components) := second comparison in
    let component :
      (a b : A) → (i : hom A a coproduct) → (p : hom A prod b) → (k : hom A a b) →
      (comp-is-segal A seg-A a coproduct b i (comp-is-segal A seg-A coproduct prod b c p) = k) →
        comp-is-segal A seg-A a prod b (comp-is-segal A seg-A a coproduct prod i c) p = k :=
      \ a b i p k path →
        concat (hom A a b)
          (comp-is-segal A seg-A a prod b (comp-is-segal A seg-A a coproduct prod i c) p)
          (comp-is-segal A seg-A a coproduct b i (comp-is-segal A seg-A coproduct prod b c p))
          k (associative-is-segal extext A seg-A a coproduct prod b i c p) path in
    let xx := component x x ix px (id-hom A x)
      (first-path-product (hom A x x) (hom A y x) rx x-target x-components) in
    let xy := component x y ix py (zero-morphism A seg-A z zero-z x y)
      (first-path-product (hom A x y) (hom A y y) ry y-target y-components) in
    let yx := component y x iy px (zero-morphism A seg-A z zero-z y x)
      (second-path-product (hom A x x) (hom A y x) rx x-target x-components) in
    let yy := component y y iy py (id-hom A y)
      (second-path-product (hom A x y) (hom A y y) ry y-target y-components) in
    let zx : hom A z x := first (first zero-z x) in
    let zy : hom A z y := first (first zero-z y) in
    let commutes := all-elements-equal-is-contr (hom A z prod) (first zero-z prod)
      (comp-is-segal A seg-A z x prod zx jx) (comp-is-segal A seg-A z y prod zy jy) in
    let pushout :=
      second (product-coordinate-square-is-pullback-and-stable-pushout extext A seg-A
        z zero-z x y prod zx zy jx jy px py xx xy yx yy commutes universal-product) stable in
    let prod-coproduct :=
      has-binary-coproduct-from-pushout-under-initial extext A seg-A z x y prod (first zero-z)
        zx zy jx jy commutes pushout in
    let precomposition-equiv : (t : A) → Equiv (hom A prod t) (hom A coproduct t) :=
      \ t →
        let H := hom A prod t in
        let K := hom A coproduct t in
        let L := product (hom A x t) (hom A y t) in
        let precompose : H → K := \ f → comp-is-segal A seg-A coproduct prod t c f in
        let restrict-coproduct := restrict-to-binary-coproduct-legs A seg-A x y coproduct t ix iy in
        let restrict-prod := restrict-to-binary-coproduct-legs A seg-A x y prod t jx jy in
        let agree : (f : H) → restrict-coproduct (precompose f) = restrict-prod f :=
          \ f →
            path-product (hom A x t) (hom A y t)
              (first (restrict-coproduct (precompose f))) (first (restrict-prod f))
              (second (restrict-coproduct (precompose f))) (second (restrict-prod f))
              (rev-associative-is-segal extext A seg-A x coproduct prod t ix c f)
              (rev-associative-is-segal extext A seg-A y coproduct prod t iy c f) in
        ( precompose
        , is-equiv-right-factor H K L precompose restrict-coproduct (universal-coproduct t)
            (is-equiv-homotopy H L (\ f → restrict-coproduct (precompose f)) restrict-prod agree
              (prod-coproduct t))) in
    let iso := iso-from-covariant-hom-equivalences A seg-A coproduct prod precomposition-equiv in
    transport (hom A coproduct prod) (\ f → is-iso-arrow A seg-A coproduct prod f)
      (first iso) c (comp-id-is-segal A seg-A coproduct prod c) (second iso)
```
