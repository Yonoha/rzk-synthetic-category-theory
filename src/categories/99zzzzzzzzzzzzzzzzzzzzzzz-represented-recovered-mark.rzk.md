# Exact represented marks for the recovered legs

After evaluation in the chosen loop object, the actual recovered
leg comparison is the comparison of the recovery maps followed by
the induced path of the selected boundary mark and the represented
action of the original leg.

```rzk
#lang rzk-1

#section represented-recovered-leg-data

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

#def represented-recovered-test-comparison
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal t)
  : let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let a := recovered-leg-mixed-apex extext A seg-A z zero-z fibers x y w f g in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let enc := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let D := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    (h : hom A t a) → eval (comp-is-segal A seg-A t a (O v) h (first κ)) = D (enc h)
  :=
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let a := recovered-leg-mixed-apex extext A seg-A z zero-z fibers x y w f g in
    let T := hom A t a in
    let V := hom A t v in
    let zero := zero-morphism A seg-A z zero-z t v in
    let C := zero = zero in
    let inv := rev V zero zero in
    let (κ , comp) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let classify := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let recovered := first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback extext A seg-A z zero-z fibers x y w v f g r s p universal t) in
    let base := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    \ (h : T) →
      concat C (eval (comp-is-segal A seg-A t a (O v) h (first κ))) (inv (recovered h)) (inv (base (classify h)))
        (comp t h) (ap C C (recovered h) (base (classify h)) inv
          (recovered-loop-of-simultaneous-test-agrees extext A seg-A z zero-z fibers x y w v f g r s p universal t h))

#variable u : A
#variable j : hom A u v
#variable h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u))
#variable test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t
#variable edge-value : recovery-boundary-from-marked-test extext A seg-A z zero-z fibers x y w v f g r s p universal t u j h test

#def represented-recovery-side-mark
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal t u j h test edge-value)
  : let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let leg := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal test =
      first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) leg
  :=
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let C := Z v = Z v in
    let inv := rev V (Z v) (Z v) in
    let R := postcomp-is-segal A seg-A u v j t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    let image := ap (hom A t u) V (Z u) (Z u) R q in
    let base := rev V (R (Z u)) (Z v) absorb in
    let neg := conjugate-loop-along-path V (Z v) (R (Z u)) base (rev V (R (Z u)) (R (Z u)) image) in
    let pos := conjugate-loop-along-path V (Z v) (R (Z u)) base image in
    let observed := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t test in
    let leg := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    let out := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) leg in
    triple-concat C (inv observed) (inv neg) pos out (ap C C observed neg inv edge-value)
      (reverse-conjugate-of-reversed-loop V (Z v) (R (Z u)) base image)
      (rev C out pos (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t u v j h))

#def represented-recovered-leg-path-computation
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal t u j h test edge-value)
  ( d : hom A t (recovered-leg-mixed-apex extext A seg-A z zero-z fibers x y w f g))
  ( cert : first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) d = test)
  : let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let a := recovered-leg-mixed-apex extext A seg-A z zero-z fibers x y w f g in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let V := hom A t v in
    let zero := zero-morphism A seg-A z zero-z t v in
    let C := zero = zero in
    let K := hom A t (O v) in
    let D := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    let Tests := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let classify := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let E := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let actual := comp-is-segal A seg-A t a (O v) d (first κ) in
    let leg := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    let H := recovered-leg-path-at-test extext A seg-A z zero-z fibers x y w v f g r s p universal
      t u j h d test cert edge-value in
    ap K C actual leg E H =
      triple-concat C (E actual) (D (classify d)) (D test) (E leg)
        (represented-recovered-test-comparison d) (ap Tests C (classify d) test D cert)
        represented-recovery-side-mark
  :=
    let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let a := recovered-leg-mixed-apex extext A seg-A z zero-z fibers x y w f g in
    let (κ , comp) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let C := Z v = Z v in
    let inv := rev V (Z v) (Z v) in
    let K := hom A t (O v) in
    let D := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    let raw := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    let Tests := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let classify := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let eval := first E in
    let actual := comp-is-segal A seg-A t a (O v) d (first κ) in
    let leg := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    let original := first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback extext A seg-A z zero-z fibers x y w v f g r s p universal t) d in
    let R := postcomp-is-segal A seg-A u v j t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    let image := ap (hom A t u) V (Z u) (Z u) R q in
    let base := rev V (R (Z u)) (Z v) absorb in
    let neg := conjugate-loop-along-path V (Z v) (R (Z u)) base (rev V (R (Z u)) (R (Z u)) image) in
    let pos := conjugate-loop-along-path V (Z v) (R (Z u)) base image in
    let e0 := comp t d in
    let e1 := recovered-loop-of-simultaneous-test-agrees extext A seg-A z zero-z fibers x y w v f g r s p universal t d in
    let e2 := ap Tests C (classify d) test raw cert in
    let e3 := edge-value in
    let e4 := reverse-conjugate-of-reversed-loop V (Z v) (R (Z u)) base image in
    let e5 := rev C (eval leg) pos (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t u v j h) in
    let H := recovered-leg-path-at-test extext A seg-A z zero-z fibers x y w v f g r s p universal t u j h d test cert edge-value in
    let transported := quadruple-concat C (eval actual) (inv original) (inv neg) pos (eval leg) e0
      (ap C C original neg inv (concat C original (raw test) neg (concat C original (raw (classify d)) (raw test) e1 e2) e3))
      e4 e5 in
    let grouped := triple-concat C (eval actual) (D (classify d)) (D test) (eval leg)
      (represented-recovered-test-comparison d) (ap C C (raw (classify d)) (raw test) inv e2) represented-recovery-side-mark in
    let result := triple-concat C (eval actual) (D (classify d)) (D test) (eval leg)
      (represented-recovered-test-comparison d) (ap Tests C (classify d) test D cert) represented-recovery-side-mark in
    triple-concat (eval actual = eval leg) (ap K C actual leg eval H) transported grouped result
      (ap-reflection-path-computation K C eval (is-emb-is-equiv K C eval (second E)) actual leg transported)
      (group-computed-recovery-boundary C inv original (raw (classify d)) (raw test) neg (eval actual) pos (eval leg)
        e0 e1 e2 e3 e4 e5)
      (ap (D (classify d) = D test) (eval actual = eval leg)
        (ap C C (raw (classify d)) (raw test) inv e2) (ap Tests C (classify d) test D cert)
        (\ b0 → triple-concat C (eval actual) (D (classify d)) (D test) (eval leg)
          (represented-recovered-test-comparison d) b0 represented-recovery-side-mark)
        (rev-ap-comp Tests C C (classify d) test raw inv cert))

#end represented-recovered-leg-data
```
