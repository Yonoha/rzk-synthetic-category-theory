# The direct loop comparison through the specified composite witness

```rzk
#lang rzk-1

#def followed-image-comparison-along-path
  ( V W C : U)
  ( F : V → W)
  ( evaluate : W → C)
  ( G : V → C)
  ( H : (x : V) → evaluate (F x) = G x)
  ( a : W)
  ( x y : V)
  ( c : a = F x)
  ( p : x = y)
  : concat C (evaluate a) (G x) (G y)
      (concat C (evaluate a) (evaluate (F x)) (G x) (ap W C a (F x) evaluate c) (H x))
      (ap V C x y G p) =
    concat C (evaluate a) (evaluate (F y)) (G y)
      (ap W C a (F y) evaluate (concat W a (F x) (F y) c (ap V W x y F p))) (H y)
  :=
    ind-path V x
      (\ y' p' → concat C (evaluate a) (G x) (G y')
        (concat C (evaluate a) (evaluate (F x)) (G x) (ap W C a (F x) evaluate c) (H x))
        (ap V C x y' G p') =
      concat C (evaluate a) (evaluate (F y')) (G y')
        (ap W C a (F y') evaluate (concat W a (F x) (F y') c (ap V W x y' F p'))) (H y'))
      refl y p

#def direct-loop-composite-comparison-at-left-unit
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  ( y v : A)
  ( g : hom A y v)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O y in
    let V := hom A y v in
    let W := hom A t (O v) in
    let c := zero-morphism A seg-A z zero-z t v in
    let C := c = c in
    let ell := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)) in
    let step := square-action-on-an-apex-loop extext A seg-A z zero-z fibers y v ell in
    let F := ap-hom A A O y v in
    let E := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let K := comp-is-segal A seg-A y y v (id-hom A y) g in
    let h := comp-is-segal A seg-A t t (O v) (id-hom A t) (F g) in
    let d := first (second (second (composite-loop-certificate-data extext A seg-A z zero-z fibers y v g y (id-hom A y)))) in
    concat C (E h) (step K) (step g) d (ap V C K g step (id-comp-is-segal A seg-A y v g)) =
      concat C (E h) (E (F g)) (step g)
        (ap W C h (F g) E (id-comp-is-segal A seg-A t (O v) (F g)))
        (represented-original-arrow-at-loop-apex extext A seg-A z zero-z fibers y v g)
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O y in
    let V := hom A y v in
    let W := hom A t (O v) in
    let c := zero-morphism A seg-A z zero-z t v in
    let C := c = c in
    let ell := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)) in
    let step := square-action-on-an-apex-loop extext A seg-A z zero-z fibers y v ell in
    let F := ap-hom A A O y v in
    let E := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let K := comp-is-segal A seg-A y y v (id-hom A y) g in
    let h := comp-is-segal A seg-A t t (O v) (id-hom A t) (F g) in
    let q := ap-hom-pullback-cone-composition A A seg-A seg-A O y y v (id-hom A y) g in
    let unit-path := id-comp-is-segal A seg-A y v g in
    let HW := id-comp-is-segal A seg-A t (O v) (F g) in
    let H := represented-original-arrow-at-loop-apex extext A seg-A z zero-z fibers y v in
    let d := concat C (E h) (E (F K)) (step K) (ap W C h (F K) E q) (H K) in
    let through := concat W h (F K) (F g) q (ap V W K g F unit-path) in
    let move := \ (p : h = F g) → concat C (E h) (E (F g)) (step g) (ap W C h (F g) E p) (H g) in
    concat (E h = step g)
      (concat C (E h) (step K) (step g) d (ap V C K g step unit-path))
      (move through) (move HW)
      (followed-image-comparison-along-path V W C F E step H h K g q unit-path)
      (ap (h = F g) (E h = step g) through HW move
        (ap-hom-composition-comparison-at-left-unit A A seg-A seg-A O y v g))
```
