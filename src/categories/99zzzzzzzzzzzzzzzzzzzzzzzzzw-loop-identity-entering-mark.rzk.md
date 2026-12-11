# The entering mark of the actual loop comparison at the identity

```rzk
#lang rzk-1

#def loop-identity-entering-mark
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( t x : A)
  : let D := hom A t z in
    let W := hom A t x in
    let terminal := second zero-z t in
    let to-z := first terminal in
    let out := first (first zero-z x) in
    let id := id-hom A t in
    let d := comp-is-segal A seg-A t t z id to-z in
    let H := postcomp-is-segal A seg-A z x out t in
    let b := H to-z in
    let L := comp-is-segal A seg-A t t x id in
    let p := ap D W to-z d H (second terminal d) in
    let a := associative-is-segal extext A seg-A t t z x id to-z out in
    let abs := precompose-zero-morphism extext A seg-A z zero-z t t x id in
    concat W b (H d) (L b) p a = rev W (L b) b abs
  :=
    let D := hom A t z in
    let W := hom A t x in
    let terminal := second zero-z t in
    let to-z := first terminal in
    let out := first (first zero-z x) in
    let id := id-hom A t in
    let d := comp-is-segal A seg-A t t z id to-z in
    let H := postcomp-is-segal A seg-A z x out t in
    let b := H to-z in
    let L := comp-is-segal A seg-A t t x id in
    let p := ap D W to-z d H (second terminal d) in
    let a := associative-is-segal extext A seg-A t t z x id to-z out in
    let u := id-comp-is-segal A seg-A t z to-z in
    let v := id-comp-is-segal A seg-A t x b in
    let q := ap D W d to-z H u in
    let abs := precompose-zero-morphism extext A seg-A z zero-z t t x id in
    let back := rev W (L b) b v in
    let work := concat W (H d) b (L b) q back in
    let combine := concat W b (H d) b p q in
    let cancel := rev (b = b) refl combine
      (ap-of-path-in-contractible-type-composite D W terminal H to-z d to-z refl (second terminal d) u) in
    let step := ap (b = b) (b = L b) combine refl (\ k → concat W b b (L b) k back) cancel in
    let last := ap (L b = b) (b = L b) v abs (rev W (L b) b)
      (rev (L b = b) abs v (precompose-zero-morphism-at-identity extext A seg-A t z x zero-z)) in
    quintuple-concat (b = L b)
      (concat W b (H d) (L b) p a)
      (concat W b (H d) (L b) p work)
      (concat W b b (L b) combine back)
      (concat W b b (L b) refl back) back (rev W (L b) b abs)
      (ap (H d = L b) (b = L b) a work (concat W b (H d) (L b) p)
        (segal-associator-on-left-identity extext A seg-A t z x to-z out))
      (rev-associative-concat W b (H d) b (L b) p q back)
      step (left-unit-concat W b (L b) back) last
```
