# The pure identity-test path of the actual chosen loop square

The commutation path of the actual chosen loop square maps to the
source-loop encoding at the identity, with the leg comparisons fixed
by the actual recognizer. The calculation records the two boundary
paths produced by the inverse-equivalence cancellation.

```rzk
#lang rzk-1

#def image-of-specified-identity-mark
  ( X Y : U)
  ( E : Equiv X Y)
  ( a b c : X)
  ( q : Y)
  ( p : first E a = q)
  ( e : first E b = q)
  ( unit-path : b = c)
  : let f := first E in
    let selected := equiv-ap-is-equiv X Y f (second E) a b in
    let from := concat Y (f a) q (f b) p (rev Y (f b) q e) in
    let alpha := first (inv-equiv (a = b) (f a = f b) selected) from in
    ap X Y a c f (concat X a b c alpha unit-path) =
      concat Y (f a) q (f c) p
        (concat Y q (f b) (f c) (rev Y (f b) q e) (ap X Y b c f unit-path))
  :=
    let f := first E in
    let selected := equiv-ap-is-equiv X Y f (second E) a b in
    let back := rev Y (f b) q e in
    let from := concat Y (f a) q (f b) p back in
    let alpha := first (inv-equiv (a = b) (f a = f b) selected) from in
    let unit-img := ap X Y b c f unit-path in
    let full := ap X Y a c f (concat X a b c alpha unit-path) in
    let v := concat Y (f a) (f b) (f c) (ap X Y a b f alpha) unit-img in
    let w := concat Y (f a) (f b) (f c) from unit-img in
    let result := concat Y (f a) q (f c) p (concat Y q (f b) (f c) back unit-img) in
    triple-concat (f a = f c) full v w result (ap-concat X Y a b c f alpha unit-path)
      (ap (f a = f b) (f a = f c) (ap X Y a b f alpha) from
        (\ p0 → concat Y (f a) (f b) (f c) p0 unit-img)
        (inv-equiv-cancel' (a = b) (f a = f b) selected from))
      (associative-concat Y (f a) q (f b) (f c) p back unit-img)

#def cancel-projected-identity-test-mark
  ( X Y W : U)
  ( F : X → Y)
  ( M : Y → W)
  ( a b : X)
  ( q : Y)
  ( t : F a = q)
  ( h : q = F b)
  ( e : a = b)
  ( matches : ap X Y a b F e = concat Y (F a) q (F b) t h)
  : let l := ap Y W (F a) q M t in
    concat W (M q) (M (F a)) (M (F b)) (rev W (M (F a)) (M q) l)
      (ap X W a b (\ x → M (F x)) e) =
    ap Y W q (F b) M h
  :=
    let l := ap Y W (F a) q M t in
    let r := ap Y W q (F b) M h in
    let first-img := ap X W a b (\ x → M (F x)) e in
    let second-img := ap Y W (F a) (F b) M (ap X Y a b F e) in
    let third-img := ap Y W (F a) (F b) M (concat Y (F a) q (F b) t h) in
    let fourth-img := concat W (M (F a)) (M q) (M (F b)) l r in
    let prepend := concat W (M q) (M (F a)) (M (F b)) (rev W (M (F a)) (M q) l) in
    quadruple-concat (M q = M (F b)) (prepend first-img) (prepend second-img) (prepend third-img)
      (prepend fourth-img) r
      (ap (M (F a) = M (F b)) (M q = M (F b)) first-img second-img prepend (ap-comp X Y W a b F M e))
      (ap (M (F a) = M (F b)) (M q = M (F b)) second-img third-img prepend
        (ap (F a = F b) (M (F a) = M (F b)) (ap X Y a b F e) (concat Y (F a) q (F b) t h)
          (ap Y W (F a) (F b) M) matches))
      (ap (M (F a) = M (F b)) (M q = M (F b)) third-img fourth-img prepend
        (ap-concat Y W (F a) q (F b) M t h))
      (retraction-preconcat W (M (F a)) (M q) (M (F b)) l r)

#section chosen-loop-square-pure-path

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def chosen-loop-square-path-from-actual-identity-cone
  uses (funext extext A seg-A z zero-z fibers x y w f g)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let t := O x in
    let dy := first-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let dw := second-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let oy := ap-hom A A O x y f in
    let ow := ap-hom A A O x w g in
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let zz := zero-morphism A seg-A z zero-z t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let ty := first-simultaneous-loop-boundary X Y W F G (zz x) (zz y) (zz w) af ag in
    let tw := second-simultaneous-loop-boundary X Y W F G (zz x) (zz y) (zz w) af ag in
    let eval := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t in
    let E := equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers x y w f g t in
    let e := first (eval x) (id-hom A t) in
    let K := source-loop-to-simultaneous-boundary-cone X Y W F G (zz x) (zz y) (zz w) af ag e in
    let kl := ty (first (second K)) in
    let kr := tw (first K) in
    let ml := ty (first (eval y) oy) in
    let mr := tw (first (eval w) ow) in
    let T := simultaneous-pointed-fiber X Y W F G (zz y) (zz w) in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let pure := first E (ow , (oy , q)) in
    let Id := id-hom A t in
    let ym := comp-is-segal A seg-A t t (O y) Id oy in
    let wm := comp-is-segal A seg-A t t (O w) Id ow in
    let qy := first (second K) in
    let qw := first K in
    let py := first (eval y) in
    let pw := first (eval w) in
    let νy := concat (zz y = zz y) qy (py ym) (py oy)
      (rev (zz y = zz y) (py ym) qy
        (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x y f Id))
      (ap (hom A t (O y)) (zz y = zz y) ym oy py (id-comp-is-segal A seg-A t (O y) oy)) in
    let νw := concat (zz w = zz w) qw (pw wm) (pw ow)
      (rev (zz w = zz w) (pw wm) qw
        (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x w g Id))
      (ap (hom A t (O w)) (zz w = zz w) wm ow pw (id-comp-is-segal A seg-A t (O w) ow)) in
    second (second pure) = change-cone-path-endpoints T kl kr ml mr (second (second K))
      (ap (zz y = zz y) T qy (py oy) ty νy) (ap (zz w = zz w) T qw (pw ow) tw νw)
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let t := O x in
    let dy := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let dw := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let oy := ap-hom A A O x y f in
    let ow := ap-hom A A O x w g in
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let zz := zero-morphism A seg-A z zero-z t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let ty := first-simultaneous-loop-boundary X Y W F G (zz x) (zz y) (zz w) af ag in
    let tw := second-simultaneous-loop-boundary X Y W F G (zz x) (zz y) (zz w) af ag in
    let eval := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t in
    let E := equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers x y w f g t in
    let e := first (eval x) (id-hom A t) in
    let K := source-loop-to-simultaneous-boundary-cone X Y W F G (zz x) (zz y) (zz w) af ag e in
    let kl := ty (first (second K)) in
    let kr := tw (first K) in
    let ml := ty (first (eval y) oy) in
    let mr := tw (first (eval w) ow) in
    let T := simultaneous-pointed-fiber X Y W F G (zz y) (zz w) in
    let BaseY := hom A t (O y) in
    let BaseW := hom A t (O w) in
    let M := hom A t a in
    let Q := zz y = zz y in
    let R := zz w = zz w in
    let C := pullback-hom-cones A seg-A (O y) (O w) a (first dy) (first dw) t in
    let P := simultaneous-loop-boundary-cones X Y W F G (zz x) (zz y) (zz w) af ag in
    let raw := first (first (actual-loop-span-test-equivalence extext A seg-A z zero-z fibers x y w f g t)) (id-hom A t) in
    let image := first E raw in
    let top := \ (u : P) → first (second u) in
    let low := \ (u : P) → first u in
    let a0 := first (second raw) in
    let a1 := first raw in
    let pu := second (second raw) in
    let fy := postcomp-is-segal A seg-A (O y) a (first dy) t in
    let fw := postcomp-is-segal A seg-A (O w) a (first dw) t in
    let py := first (eval y) in
    let pw := first (eval w) in
    let dec := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let h := inv-equiv-cancel' C P E K in
    let β0 := ap P Q image K top h in
    let β1 := ap P R image K low h in
    let (u0 , u1) := chosen-loop-span-test-identity-marks extext A seg-A z zero-z fibers x y w f g in
    let left0 := ap Q T (py a0) (top K) ty β0 in
    let right0 := ap R T (pw a1) (low K) tw β1 in
    let left1 := ap BaseY T a0 oy (\ v0 → ty (py v0)) u0 in
    let right1 := ap BaseW T a1 ow (\ v0 → tw (pw v0)) u1 in
    let left := concat T kl (ty (py a0)) ml (rev T (ty (py a0)) kl left0) left1 in
    let right := concat T kr (tw (pw a1)) mr (rev T (tw (pw a1)) kr right0) right1 in
    let ay := \ (h0 : BaseY) → rev T (dec (fy h0)) (ty (py h0)) (second dy t h0) in
    let aw := second dw t in
    let Id := id-hom A t in
    let ym := comp-is-segal A seg-A t t (O y) Id oy in
    let wm := comp-is-segal A seg-A t t (O w) Id ow in
    let qy := top K in
    let qw := low K in
    let hy := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x y f Id in
    let hw := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x w g Id in
    let uy := id-comp-is-segal A seg-A t (O y) oy in
    let uw := id-comp-is-segal A seg-A t (O w) ow in
    let νy := concat Q qy (py ym) (py oy) (rev Q (py ym) qy hy) (ap BaseY Q ym oy py uy) in
    let νw := concat R qw (pw wm) (pw ow) (rev R (pw wm) qw hw) (ap BaseW R wm ow pw uw) in
    let my := ap Q T qy (py oy) ty νy in
    let mw := ap R T qw (pw ow) tw νw in
    let mark-y := image-of-specified-identity-mark BaseY Q (eval y) a0 ym oy qy β0 hy uy in
    let mark-w := image-of-specified-identity-mark BaseW R (eval w) a1 wm ow qw β1 hw uw in
    let path-y := cancel-projected-identity-test-mark BaseY Q T py ty a0 oy qy β0 νy u0 mark-y in
    let path-w := cancel-projected-identity-test-mark BaseW R T pw tw a1 ow qw β1 νw u1 mark-w in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let pure := first E (ow , (oy , q)) in
    let put := change-cone-path-endpoints T kl kr ml mr (second (second K)) in
    triple-concat (ml = mr) (second (second pure)) (put left right) (put my right) (put my mw)
      (cospan-image-path-of-a-specified-cone BaseY BaseW M Q R T fy fw ty tw py pw dec ay aw
        a0 a1 pu oy ow u0 u1 K h)
      (ap (kl = ml) (ml = mr) left my (\ m → put m right) path-y)
      (ap (kr = mr) (ml = mr) right mw (put my) path-w)


#end chosen-loop-square-pure-path
```
