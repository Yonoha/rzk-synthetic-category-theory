# Recovery of a path with the actual looped span boundaries

The evaluated image under the recovered isomorphism uses the actual
comparison paths on both supplied looped legs. Its central path is
the reverse recovery on the mapped simultaneous boundary path.

```rzk
#lang rzk-1

#section recovered-loop-square-path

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
#variable t : A

#def looped-span-apex-of-recovery uses (extext A seg-A z zero-z fibers x y w f g)
  : A
  := recovered-leg-mixed-apex extext A seg-A z zero-z fibers x y w f g

#def looped-object-of-recovery uses (extext A seg-A z zero-z fibers)
  ( a : A)
  : A
  := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a)

#def recovered-loop-isomorphism uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  : Iso A seg-A looped-span-apex-of-recovery (looped-object-of-recovery v)
  := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal)

#def first-looped-boundary-of-recovery uses (extext A seg-A z zero-z fibers x y w f g)
  : hom A (looped-object-of-recovery y) looped-span-apex-of-recovery
  := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g)

#def second-looped-boundary-of-recovery uses (extext A seg-A z zero-z fibers x y w f g)
  : hom A (looped-object-of-recovery w) looped-span-apex-of-recovery
  := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g)

#variable hy : hom A t (looped-object-of-recovery y)
#variable hw : hom A t (looped-object-of-recovery w)

#def first-recovered-square-mark
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal t hy)
  : let O := looped-object-of-recovery in
    let a := looped-span-apex-of-recovery in
    let dy := first-looped-boundary-of-recovery in
    let k := first recovered-loop-isomorphism in
    let leg := ap-hom A A O y v r in
    comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O y) a hy dy) k =
      comp-is-segal A seg-A t (O y) (O v) hy leg
  :=
    let O := looped-object-of-recovery in
    let a := looped-span-apex-of-recovery in
    let dy := first-looped-boundary-of-recovery in
    let k := first recovered-loop-isomorphism in
    let leg := ap-hom A A O y v r in
    let m := comp-is-segal A seg-A (O y) a (O v) dy k in
    let src := comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O y) a hy dy) k in
    let H := hom A t (O v) in
    let pre := comp-is-segal A seg-A t (O y) (O v) hy in
    let mark := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism-on-legs
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    concat H src (pre m) (pre leg)
      (associative-is-segal extext A seg-A t (O y) a (O v) hy dy k)
      (ap (hom A (O y) (O v)) H m leg pre mark)

#def second-recovered-square-mark
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal t hw)
  : let O := looped-object-of-recovery in
    let a := looped-span-apex-of-recovery in
    let dw := second-looped-boundary-of-recovery in
    let k := first recovered-loop-isomorphism in
    let leg := ap-hom A A O w v s in
    comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O w) a hw dw) k =
      comp-is-segal A seg-A t (O w) (O v) hw leg
  :=
    let O := looped-object-of-recovery in
    let a := looped-span-apex-of-recovery in
    let dw := second-looped-boundary-of-recovery in
    let k := first recovered-loop-isomorphism in
    let leg := ap-hom A A O w v s in
    let m := comp-is-segal A seg-A (O w) a (O v) dw k in
    let src := comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O w) a hw dw) k in
    let H := hom A t (O v) in
    let pre := comp-is-segal A seg-A t (O w) (O v) hw in
    let mark := second (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism-on-legs
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    concat H src (pre m) (pre leg)
      (associative-is-segal extext A seg-A t (O w) a (O v) hw dw k)
      (ap (hom A (O w) (O v)) H m leg pre mark)

#def actual-first-recovered-square-mark-computation
  uses (funext extext A seg-A z zero-z fibers x y w v f g r s p universal t hy)
  : let realized := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let test := first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g in
    let boundary := recovered-loop-of-first-mixed-span-boundary-test extext A seg-A z zero-z fibers
      x y w v f g r s p universal in
    computed-recovered-leg-path extext A seg-A z zero-z fibers x y w v f g r s p universal y r
      (first realized) test (second realized) boundary t hy = first-recovered-square-mark
  :=
    let realized := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let test := first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g in
    let boundary := recovered-loop-of-first-mixed-span-boundary-test extext A seg-A z zero-z fibers
      x y w v f g r s p universal in
    computed-recovered-leg-path-is-whiskering funext extext A seg-A z zero-z fibers x y w v f g r s p universal
      y r (first realized) test (second realized) boundary t hy

#def actual-second-recovered-square-mark-computation
  uses (funext extext A seg-A z zero-z fibers x y w v f g r s p universal t hw)
  : let realized := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let test := second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g in
    let boundary := recovered-loop-of-second-mixed-span-boundary-test extext A seg-A z zero-z fibers
      x y w v f g r s p universal in
    computed-recovered-leg-path extext A seg-A z zero-z fibers x y w v f g r s p universal w s
      (first realized) test (second realized) boundary t hw = second-recovered-square-mark
  :=
    let realized := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let test := second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g in
    let boundary := recovered-loop-of-second-mixed-span-boundary-test extext A seg-A z zero-z fibers
      x y w v f g r s p universal in
    computed-recovered-leg-path-is-whiskering funext extext A seg-A z zero-z fibers x y w v f g r s p universal
      w s (first realized) test (second realized) boundary t hw


#def represented-square-path-of-actual-recovered-marks
  uses (funext extext A seg-A z zero-z fibers x y w v f g r s p universal t hy hw)
  ( q : comp-is-segal A seg-A t (looped-object-of-recovery y) looped-span-apex-of-recovery hy first-looped-boundary-of-recovery =
    comp-is-segal A seg-A t (looped-object-of-recovery w) looped-span-apex-of-recovery hw second-looped-boundary-of-recovery)
  : let O := looped-object-of-recovery in
    let a := looped-span-apex-of-recovery in
    let k := first recovered-loop-isomorphism in
    let M := hom A t a in
    let K := hom A t (O v) in
    let zz := zero-morphism A seg-A z zero-z t v in
    let C := zz = zz in
    let W := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let D := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    let lyr := recovered-loop-of-first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal t hy in
    let lwr := recovered-loop-of-second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal t hw in
    let UY := comp-is-segal A seg-A t (O y) a hy first-looped-boundary-of-recovery in
    let UW := comp-is-segal A seg-A t (O w) a hw second-looped-boundary-of-recovery in
    let VY := comp-is-segal A seg-A t (O y) (O v) hy (ap-hom A A O y v r) in
    let VW := comp-is-segal A seg-A t (O w) (O v) hw (ap-hom A A O w v s) in
    let ty := first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t hy in
    let tw := second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t hw in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let post := postcomp-is-segal A seg-A a (O v) k t in
    let S := first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones
      extext A seg-A z zero-z fibers x y w f g t) (hw , (hy , q)) in
    let ay := represented-recovery-side-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t y r hy ty lyr in
    let aw := represented-recovery-side-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t w s hw tw lwr in
    change-cone-path-endpoints C (eval (post UY)) (eval (post UW)) (eval VY) (eval VW)
      (ap M C UY UW (\ h → eval (post h)) q)
      (ap K C (post UY) VY eval first-recovered-square-mark)
      (ap K C (post UW) VW eval second-recovered-square-mark) =
    change-cone-path-endpoints C (D ty) (D tw) (eval VY) (eval VW)
      (ap W C ty tw D (second (second S))) ay aw
  :=
    let O := looped-object-of-recovery in
    let a := looped-span-apex-of-recovery in
    let k := first recovered-loop-isomorphism in
    let M := hom A t a in
    let K := hom A t (O v) in
    let zz := zero-morphism A seg-A z zero-z t v in
    let C := zz = zz in
    let W := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let D := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    let H := represented-recovered-test-comparison extext A seg-A z zero-z fibers x y w v f g r s p universal t in
    let lyr := recovered-loop-of-first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal t hy in
    let lwr := recovered-loop-of-second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal t hw in
    let dy := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let dw := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let UY := comp-is-segal A seg-A t (O y) a hy (first dy) in
    let UW := comp-is-segal A seg-A t (O w) a hw (first dw) in
    let VY := comp-is-segal A seg-A t (O y) (O v) hy (ap-hom A A O y v r) in
    let VW := comp-is-segal A seg-A t (O w) (O v) hw (ap-hom A A O w v s) in
    let ty := first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t hy in
    let tw := second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t hw in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let post := postcomp-is-segal A seg-A a (O v) k t in
    let F := \ (h : M) → eval (post h) in
    let E := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let S := first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones
      extext A seg-A z zero-z fibers x y w f g t) (hw , (hy , q)) in
    let ay := represented-recovery-side-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t y r hy ty lyr in
    let aw := represented-recovery-side-mark extext A seg-A z zero-z fibers x y w v f g r s p universal t w s hw tw lwr in
    let certy := second dy t hy in
    let certw := second dw t hw in
    let py := ap K C (post UY) VY eval first-recovered-square-mark in
    let pw := ap K C (post UW) VW eval second-recovered-square-mark in
    let ly := recovered-leg-path-at-test extext A seg-A z zero-z fibers x y w v f g r s p universal
      t y r hy UY ty certy lyr in
    let lw := recovered-leg-path-at-test extext A seg-A z zero-z fibers x y w v f g r s p universal
      t w s hw UW tw certw lwr in
    let cy := triple-concat C (F UY) (D (E UY)) (D ty) (eval VY) (H UY) (ap W C (E UY) ty D certy) ay in
    let cw := triple-concat C (F UW) (D (E UW)) (D tw) (eval VW) (H UW) (ap W C (E UW) tw D certw) aw in
    let ky := concat (F UY = eval VY) py (ap K C (post UY) VY eval ly) cy
      (ap (post UY = VY) (F UY = eval VY) first-recovered-square-mark ly (ap K C (post UY) VY eval)
        (rev (post UY = VY) ly first-recovered-square-mark (actual-first-recovered-square-mark-computation)))
      (represented-recovered-leg-path-computation extext A seg-A z zero-z fibers x y w v f g r s p universal
        t y r hy ty lyr UY certy) in
    let kw := concat (F UW = eval VW) pw (ap K C (post UW) VW eval lw) cw
      (ap (post UW = VW) (F UW = eval VW) second-recovered-square-mark lw (ap K C (post UW) VW eval)
        (rev (post UW = VW) lw second-recovered-square-mark (actual-second-recovered-square-mark-computation)))
      (represented-recovered-leg-path-computation extext A seg-A z zero-z fibers x y w v f g r s p universal
        t w s hw tw lwr UW certw) in
    let put := change-cone-path-endpoints C (F UY) (F UW) (eval VY) (eval VW) (ap M C UY UW F q) in
    let Q := change-cone-path-endpoints W (E UY) (E UW) ty tw (ap M W UY UW E q) certy certw in
    let end := \ (q' : ty = tw) → change-cone-path-endpoints C (D ty) (D tw) (eval VY) (eval VW)
      (ap W C ty tw D q') ay aw in
    quadruple-concat (eval VY = eval VW) (put py pw) (put cy pw) (put cy cw) (end Q) (end (second (second S)))
      (ap (F UY = eval VY) (eval VY = eval VW) py cy (\ m → put m pw) ky)
      (ap (F UW = eval VW) (eval VY = eval VW) pw cw (put cy) kw)
      (marked-path-recovery-naturality M W C E D F H UY UW q ty tw certy certw (eval VY) (eval VW) ay aw)
      (ap (ty = tw) (eval VY = eval VW) Q (second (second S)) end
        (rev-associative-concat W ty (E UY) (E UW) tw
          (rev W (E UY) ty certy) (ap M W UY UW E q) certw))

#end recovered-loop-square-path

#def represented-loop-at-identity-is-chosen-null
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( o y : A)
  ( path : zero-morphism A seg-A z zero-z o y = zero-morphism A seg-A z zero-z o y)
  : represented-path-in-loop-square extext A seg-A z zero-z o y o path (id-hom A o) = path
  :=
    let W := hom A o y in
    let id := id-hom A o in
    let zero := zero-morphism A seg-A z zero-z o y in
    let C := zero = zero in
    let pre := comp-is-segal A seg-A o o y id in
    let unit-path := id-comp-is-segal A seg-A o y in
    let abs := precompose-zero-morphism extext A seg-A z zero-z o o y id in
    let mark := rev W (pre zero) zero abs in
    let from := conjugate-loop-along-path W zero (pre zero) mark (ap W W zero zero pre path) in
    let mv := ap W W zero zero (identity W) path in
    let simple := conjugate-loop-along-path W zero zero refl mv in
    let normalized := represented-path-in-loop-square extext A seg-A z zero-z o y o path id in
    let h := precompose-zero-morphism-at-identity extext A seg-A o z y zero-z in
    let same := concat C (concat W zero (pre zero) zero mark (unit-path zero))
      (concat W zero (pre zero) zero mark abs) refl
      (ap (pre zero = zero) C (unit-path zero) abs (concat W zero (pre zero) zero mark)
        (rev (pre zero = zero) abs (unit-path zero) h))
      (left-inverse-concat W (pre zero) zero abs) in
    quadruple-concat C normalized from simple mv path
      (represented-path-in-loop-square-via-precomposition-absorption extext A seg-A z zero-z o y o path id)
      (conjugated-ap-loops-agree-for-homotopy W W pre (identity W) unit-path zero zero mark refl same path)
      (left-unit-concat W zero zero mv)
      (ap-id W zero zero path)
```
