# The projected classifier paths of a loop-span square

The two leg paths of the original based classifier of a decoded
loop-span test are computed by the actual projected loop actions.
For the restriction of a test arrow, these agree with the projected
classifier paths of the represented arrow. The comparison is over
the actual original mapping-cone type of Cnossen, Definitions 1.3.13
and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section actual-loop-span-original-classifier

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

#def original-classifier-leg-paths-of-actual-loop-span-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t : A)
  : let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let oy := ap-hom A A O x y f in
    let ow := ap-hom A A O x w g in
    let Y := hom A t y in
    let W := hom A t w in
    let C := pullback-hom-cones A seg-A y w v r s t in
    let c := normalized-zero-cone-of-original-pullback extext A seg-A z zero-z y w v r s t in
    let E := equiv-based-loops-of-original-pullback-classifier extext A seg-A z zero-z x y w v f g r s p universal t in
    (q : comp-is-segal A seg-A (O x) (O y) a oy dy = comp-is-segal A seg-A (O x) (O w) a ow dw) →
    (h : hom A t (O x)) →
    let cone := restrict-hom-to-pullback-cone extext A seg-A (O x) (O y) (O w) a oy ow dy dw q t h in
    let decoded := first (equiv-actual-loop-span-test-cones-to-source-loop extext A seg-A z zero-z fibers x y w f g t) cone in
    let represented := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) h in
    let dp := first E decoded in
    let rp := first E represented in
    product
      (ap C Y c c (\ q' → first (second q')) dp = ap C Y c c (\ q' → first (second q')) rp)
      (ap C W c c (\ q' → first q') dp = ap C W c c (\ q' → first q') rp)
  :=
    let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let oy := ap-hom A A O x y f in
    let ow := ap-hom A A O x w g in
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let C := pullback-hom-cones A seg-A y w v r s t in
    let c := normalized-zero-cone-of-original-pullback extext A seg-A z zero-z y w v r s t in
    let E := equiv-based-loops-of-original-pullback-classifier extext A seg-A z zero-z x y w v f g r s p universal t in
    let zero := zero-morphism A seg-A z zero-z t in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let top := \ (l : zero x = zero x) → conjugate-loop-along-path Y (zero y) (F (zero x)) (rev Y (F (zero x)) (zero y) af)
      (ap X Y (zero x) (zero x) F l) in
    let left := \ (l : zero x = zero x) → conjugate-loop-along-path W (zero w) (G (zero x)) (rev W (G (zero x)) (zero w) ag)
      (ap X W (zero x) (zero x) G l) in
    let mark := projections-of-original-pullback-based-loop-classifier extext A seg-A z zero-z x y w v f g r s p universal t in
    \ q h →
      let cone := restrict-hom-to-pullback-cone extext A seg-A (O x) (O y) (O w) a oy ow dy dw q t h in
      let decoded := first (equiv-actual-loop-span-test-cones-to-source-loop extext A seg-A z zero-z fibers x y w f g t) cone in
      let represented := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) h in
      let dp := first E decoded in
      let rp := first E represented in
      let (dy-path , dw-path) := projections-of-encoded-source-loop-of-actual-span-test
        extext A seg-A z zero-z fibers x y w f g t cone in
      let represented-y := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t y) (first (second cone)) in
      let represented-w := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t w) (first cone) in
      let tp := \ (j : c = c) → ap C Y c c (\ q' → first (second q')) j in
      let lp := \ (j : c = c) → ap C W c c (\ q' → first q') j in
      ( quadruple-concat (zero y = zero y) (tp dp) (top decoded) represented-y (top represented) (tp rp)
         (first (mark decoded))
         (rev (zero y = zero y) represented-y (top decoded) dy-path)
         (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x y f h)
         (rev (zero y = zero y) (tp rp) (top represented) (first (mark represented)))
      , quadruple-concat (zero w = zero w) (lp dp) (left decoded) represented-w (left represented) (lp rp)
         (second (mark decoded))
         (rev (zero w = zero w) represented-w (left decoded) dw-path)
         (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x w g h)
         (rev (zero w = zero w) (lp rp) (left represented) (second (mark represented))))

#end actual-loop-span-original-classifier
```
