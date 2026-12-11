# The action of the original square on the actual chosen test path

The image of the chosen looped square under the recovered isomorphism
acts by the original square path on a represented loop. The two
endpoint comparisons keep the recognizer's actual leg marks and the
two marked ends of the mixed source slide.

```rzk
#lang rzk-1

#section chosen-square-action-at-identity

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p

#def recovered-chosen-square-action-at-identity
  uses (funext extext A seg-A z zero-z fibers x y w v f g r s p universal)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let t := O x in
    let k := first (recovered-loop-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let M := hom A t a in
    let K := hom A t (O v) in
    let zz := zero-morphism A seg-A z zero-z t in
    let C := zz v = zz v in
    let hy := ap-hom A A O x y f in
    let hw := ap-hom A A O x w g in
    let dy := first-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let dw := second-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let bf := comp-is-segal A seg-A t (O y) a hy dy in
    let bg := comp-is-segal A seg-A t (O w) a hw dw in
    let ef := comp-is-segal A seg-A t (O y) (O v) hy (ap-hom A A O y v r) in
    let eg := comp-is-segal A seg-A t (O w) (O v) hw (ap-hom A A O w v s) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t in
    let eval := first (E v) in
    let post := postcomp-is-segal A seg-A a (O v) k t in
    let comp-eval := \ (h : M) → eval (post h) in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let ml := first-recovered-square-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t hy in
    let mr := second-recovered-square-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t hw in
    let actual := change-cone-path-endpoints C (eval (post bf)) (eval (post bg)) (eval ef) (eval eg)
      (ap M C bf bg comp-eval q) (ap K C (post bf) ef eval ml) (ap K C (post bg) eg eval mr) in
    let ell := first (E x) (id-hom A t) in
    let V := hom A t v in
    let move := \ (j : hom A x v) →
      let S := postcomp-is-segal A seg-A x v j t in
      let abs := postcompose-zero-morphism extext A seg-A z zero-z t x v j in
      change-cone-path-endpoints V (S (zz x)) (S (zz x)) (zz v) (zz v)
        (ap (hom A t x) V (zz x) (zz x) S ell) abs abs in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    Σ (l : eval ef = move L) , Σ (r0 : eval eg = move R) ,
      actual = path-with-endpoint-comparisons C (eval ef) (move L) (move R) (eval eg) l
        (ap (hom A x v) C L R move p) r0
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let t := O x in
    let k := first (recovered-loop-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let M := hom A t a in
    let K := hom A t (O v) in
    let zz := zero-morphism A seg-A z zero-z t in
    let C := zz v = zz v in
    let hy := ap-hom A A O x y f in
    let hw := ap-hom A A O x w g in
    let dy := first-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let dw := second-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let bf := comp-is-segal A seg-A t (O y) a hy dy in
    let bg := comp-is-segal A seg-A t (O w) a hw dw in
    let ef := comp-is-segal A seg-A t (O y) (O v) hy (ap-hom A A O y v r) in
    let eg := comp-is-segal A seg-A t (O w) (O v) hw (ap-hom A A O w v s) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t in
    let eval := first (E v) in
    let post := postcomp-is-segal A seg-A a (O v) k t in
    let comp-eval := \ (h : M) → eval (post h) in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let ml := first-recovered-square-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t hy in
    let mr := second-recovered-square-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t hw in
    let actual := change-cone-path-endpoints C (eval (post bf)) (eval (post bg)) (eval ef) (eval eg)
      (ap M C bf bg comp-eval q) (ap K C (post bf) ef eval ml) (ap K C (post bg) eg eval mr) in
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let S := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let D := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    let ty := first-simultaneous-loop-boundary X Y W F G (zz x) (zz y) (zz w) af ag in
    let tw := second-simultaneous-loop-boundary X Y W F G (zz x) (zz y) (zz w) af ag in
    let ey := ty (first (E y) hy) in
    let ew := tw (first (E w) hw) in
    let ell := first (E x) (id-hom A t) in
    let raw := source-loop-to-simultaneous-boundary-cone X Y W F G (zz x) (zz y) (zz w) af ag ell in
    let qy := first (second raw) in
    let qw := first raw in
    let raw-y := ty qy in
    let raw-w := tw qw in
    let id := id-hom A t in
    let cy := comp-is-segal A seg-A t t (O y) id hy in
    let cw := comp-is-segal A seg-A t t (O w) id hw in
    let py := first (E y) in
    let pw := first (E w) in
    let Ly := zz y = zz y in
    let Lw := zz w = zz w in
    let sy := concat Ly qy (py cy) (py hy)
      (rev Ly (py cy) qy (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x y f id))
      (ap (hom A t (O y)) Ly cy hy py (id-comp-is-segal A seg-A t (O y) hy)) in
    let sw := concat Lw qw (pw cw) (pw hw)
      (rev Lw (pw cw) qw (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x w g id))
      (ap (hom A t (O w)) Lw cw hw pw (id-comp-is-segal A seg-A t (O w) hw)) in
    let il := ap Ly S qy (py hy) ty sy in
    let ir := ap Lw S qw (pw hw) tw sw in
    let side-y := represented-recovery-side-mark extext A seg-A z zero-z fibers x y w v f g r s p universal
      t y r hy ey (recovered-loop-of-first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal t hy) in
    let side-w := represented-recovery-side-mark extext A seg-A z zero-z fibers x y w v f g r s p universal
      t w s hw ew (recovered-loop-of-second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal t hw) in
    let mark-y := ap S C raw-y ey D il in
    let mark-w := ap S C raw-w ew D ir in
    let lly := concat C (D raw-y) (D ey) (eval ef) mark-y side-y in
    let llw := concat C (D raw-w) (D ew) (eval eg) mark-w side-w in
    let pure := first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers x y w f g t)
      (hw , (hy , q)) in
    let put := \ (q0 : ey = ew) → change-cone-path-endpoints C (D ey) (D ew) (eval ef) (eval eg)
      (ap S C ey ew D q0) side-y side-w in
    let path := second (second raw) in
    let adjusted := change-cone-path-endpoints S raw-y raw-w ey ew path il ir in
    let from := ap S C raw-y raw-w D path in
    let shifted := change-cone-path-endpoints C (D raw-y) (D raw-w) (D ey) (D ew) from mark-y mark-w in
    let wrap := \ (q0 : D ey = D ew) → change-cone-path-endpoints C (D ey) (D ew) (eval ef) (eval eg) q0 side-y side-w in
    let target := change-cone-path-endpoints C (D raw-y) (D raw-w) (eval ef) (eval eg) from lly llw in
    let to-slide := quadruple-concat (eval ef = eval eg) actual (put (second (second pure))) (put adjusted) (wrap shifted) target
      (represented-square-path-of-actual-recovered-marks funext extext A seg-A z zero-z fibers x y w v f g r s p universal t hy hw q)
      (ap (ey = ew) (eval ef = eval eg) (second (second pure)) adjusted put
        (chosen-loop-square-path-from-actual-identity-cone funext extext A seg-A z zero-z fibers x y w f g))
      (ap (D ey = D ew) (eval ef = eval eg) (ap S C ey ew D adjusted) shifted wrap
        (ap-change-cone-path-endpoints S C D raw-y raw-w ey ew path il ir))
      (rev (eval ef = eval eg) target (wrap shifted)
        (change-cone-path-endpoints-composite C (D raw-y) (D raw-w) (D ey) (D ew) (eval ef) (eval eg)
          from mark-y mark-w side-y side-w)) in
    let a0 := mixed-transport-start X Y W F G (zz y) (zz w) (zz x) (zz x) ell af ag in
    let b0 := mixed-transport-finish X Y W F G (zz y) (zz w) (zz x) (zz x) ell af ag in
    let wing-l := ap (F (zz x) = zz y) S (first (second raw-y)) (first (second a0))
      (\ q0 → (zz x , (q0 , ag))) (canonical-left-sliding-mark X Y W F G (zz x) (zz y) (zz w) af ag ell) in
    let wing-r := ap (G (zz x) = zz w) S (second (second b0)) (second (second raw-w))
      (\ q0 → (zz x , (af , q0))) (canonical-right-sliding-mark X Y W F G (zz x) (zz y) (zz w) af ag ell) in
    let mid := mixed-transport-source-path X Y W F G (zz y) (zz w) (zz x) (zz x) ell af ag in
    let all := triple-concat S raw-y a0 b0 raw-w wing-l mid wing-r in
    let change := \ (q0 : raw-y = raw-w) → change-cone-path-endpoints C (D raw-y) (D raw-w)
      (eval ef) (eval eg) (ap S C raw-y raw-w D q0) lly llw in
    let from-raw := ap (raw-y = raw-w) (eval ef = eval eg) path all change
      (component-path-of-actual-encoded-source-slide X Y W F G (zz x) (zz y) (zz w) af ag ell) in
    let move := \ (j : hom A x v) →
      let P := postcomp-is-segal A seg-A x v j t in
      let abs := postcompose-zero-morphism extext A seg-A z zero-z t x v j in
      change-cone-path-endpoints V (P (zz x)) (P (zz x)) (zz v) (zz v)
        (ap X V (zz x) (zz x) P ell) abs abs in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let action := ap (hom A x v) C L R move p in
    let (l , (r0 , hc)) := reversed-recovery-on-the-actual-zero-source-slide extext A seg-A z zero-z
      t x y w v f g r s p universal ell in
    let l' := triple-concat C (eval ef) (D raw-y) (D a0) (move L)
      (rev C (D raw-y) (eval ef) lly) (ap S C raw-y a0 D wing-l) l in
    let r' := triple-concat C (eval eg) (D raw-w) (D b0) (move R)
      (rev C (D raw-w) (eval eg) llw)
      (rev C (D b0) (D raw-w) (ap S C b0 raw-w D wing-r)) r0 in
    (l' , (r' , triple-concat (eval ef = eval eg) actual target (change all)
      (path-with-endpoint-comparisons C (eval ef) (move L) (move R) (eval eg) l' action r')
      to-slide from-raw
      (normalize-marked-image-through-a-slide S C D raw-y a0 b0 raw-w (eval ef) (eval eg) (move L) (move R)
        wing-l mid wing-r l r0 action hc lly llw)))

#end chosen-square-action-at-identity
```
