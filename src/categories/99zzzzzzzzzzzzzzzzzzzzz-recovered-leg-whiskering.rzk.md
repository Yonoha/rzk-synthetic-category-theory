# Whiskering the actual recovered leg comparisons

The pointwise comparison with the recovered loop is exactly the
whiskering of the comparison at the identity. This uses the canonical
left unit computation of the Segal associator and Yoneda's injectivity
on paths. It retains the comparison paths used to normalize the
supplied looped square.

```rzk
#lang rzk-1

#section recovered-leg-whiskering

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

#def recovery-boundary-from-marked-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t u : A)
  ( j : hom A u v)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)))
  ( test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  : U
  :=
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t test =
      conjugate-loop-along-path V (Z v) (R (Z u)) (rev V (R (Z u)) (Z v) c)
        (rev V (R (Z u)) (R (Z u)) (ap (hom A t u) V (Z u) (Z u) R q))

#variable u : A
#variable j : hom A u v

#def recovered-leg-source-loop uses (extext A seg-A z zero-z fibers u)
  : A
  := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)

#def recovered-leg-mixed-apex uses (extext A seg-A z zero-z fibers x y w f g)
  : A
  :=
    let (b , (i , _)) := fibers x y f in
    first (fibers b w (comp-is-segal A seg-A b x w i g))

#variable delta : hom A recovered-leg-source-loop recovered-leg-mixed-apex
#variable test : (t : A) → hom A t recovered-leg-source-loop →
  simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t
#variable cert : (t : A) → (h : hom A t recovered-leg-source-loop) →
  first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t)
    (comp-is-segal A seg-A t recovered-leg-source-loop recovered-leg-mixed-apex h delta) = test t h
#variable boundary : (t : A) → (h : hom A t recovered-leg-source-loop) →
  recovery-boundary-from-marked-test t u j h (test t h)

#def computed-recovered-leg-path
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal u j delta test cert boundary)
  : let a := recovered-leg-mixed-apex in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    (t : A) → (h : hom A t (O u)) →
      comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O u) a h delta) (first κ) =
      comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j)
  :=
    let a := recovered-leg-mixed-apex in
    let ou := recovered-leg-source-loop in
    \ t h → recovered-leg-path-at-test extext A seg-A z zero-z fibers x y w v f g r s p universal
      t u j h (comp-is-segal A seg-A t ou a h delta) (test t h) (cert t h) (boundary t h)

#def recovered-leg-path-at-source-identity
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal u j delta test cert boundary)
  : let a := recovered-leg-mixed-apex in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    comp-is-segal A seg-A (O u) a (O v) delta (first κ) = ap-hom A A O u v j
  :=
    let a := recovered-leg-mixed-apex in
    let ou := recovered-leg-source-loop in
    let id := id-hom A ou in
    let d := comp-is-segal A seg-A ou ou a id delta in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g ou in
    let F := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g ou) in
    let m := id-comp-is-segal A seg-A ou a delta in
    let cert0 := concat C (F delta) (F d) (test ou id)
      (rev C (F d) (F delta) (ap (hom A ou a) C d delta F m)) (cert ou id) in
    oriented-loop-recovery-agrees-with-leg-at-identity extext A seg-A z zero-z fibers x y w v f g r s p
      universal u j delta (test ou id) cert0 (boundary ou id)

#def whiskered-recovered-leg-path
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal u j delta test cert boundary)
  : let a := recovered-leg-mixed-apex in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    (t : A) → (h : hom A t (O u)) →
      comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O u) a h delta) (first κ) =
      comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j)
  :=
    let a := recovered-leg-mixed-apex in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let m := comp-is-segal A seg-A (O u) a (O v) delta (first κ) in
    let n := ap-hom A A O u v j in
    \ t h →
      let pre := comp-is-segal A seg-A t (O u) (O v) h in
      let actual := comp-is-segal A seg-A t a (O v) (comp-is-segal A seg-A t (O u) a h delta) (first κ) in
      concat (hom A t (O v)) actual (pre m) (pre n)
        (associative-is-segal extext A seg-A t (O u) a (O v) h delta (first κ))
        (ap (hom A (O u) (O v)) (hom A t (O v)) m n pre recovered-leg-path-at-source-identity)

#def computed-recovered-leg-path-is-whiskering
  uses (funext extext A seg-A z zero-z fibers x y w v f g r s p universal u j delta test cert boundary)
  ( t : A)
  ( h : hom A t recovered-leg-source-loop)
  : computed-recovered-leg-path t h = whiskered-recovered-leg-path t h
  :=
    let a := recovered-leg-mixed-apex in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let ou := O u in
    let ov := O v in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let P := \ (t' : A) → hom A t' ov in
    let F := \ (t' : A) (h' : hom A t' ou) →
      comp-is-segal A seg-A t' a ov (comp-is-segal A seg-A t' ou a h' delta) (first κ) in
    let leg := ap-hom A A O u v j in
    let G := \ (t' : A) (h' : hom A t' ou) → comp-is-segal A seg-A t' ou ov h' leg in
    let id := id-hom A ou in
    let H := hom A ou a in
    let K := P ou in
    let post := postcomp-is-segal A seg-A a ov (first κ) ou in
    let d := comp-is-segal A seg-A ou ou a id delta in
    let end := G ou id in
    let finish-unit := id-comp-is-segal A seg-A ou ov leg in
    let m := id-comp-is-segal A seg-A ou a delta in
    let l := ap H K d delta post m in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g ou in
    let raw := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g ou) in
    let cert0 := concat C (raw delta) (raw d) (test ou id)
      (rev C (raw d) (raw delta) (ap H C d delta raw m)) (cert ou id) in
    let native := computed-recovered-leg-path ou id in
    let native0 := recovered-leg-path-at-test extext A seg-A z zero-z fibers x y w v f g r s p universal
      ou u j id delta (test ou id) cert0 (boundary ou id) in
    let ori := recovered-leg-path-at-source-identity in
    let fixed := whiskered-recovered-leg-path ou id in
    let append := \ (q : post d = end) → concat K (post d) end leg q finish-unit in
    let shifted := concat K (post d) (post delta) end l native0 in
    let factored := concat K (post d) (post delta) leg l (concat K (post delta) end leg native0 finish-unit) in
    let canonical := concat K (post d) (post delta) leg l ori in
    let at-id := quadruple-concat (post d = leg) (append native) (append shifted) factored canonical (append fixed)
      (ap (post d = end) (post d = leg) native shifted append
        (recovered-leg-path-change-test-arrow extext A seg-A z zero-z fibers x y w v f g r s p universal
          ou u j id (test ou id) (boundary ou id) d delta m (cert ou id)))
      (associative-concat K (post d) (post delta) end leg l native0 finish-unit)
      (ap (post delta = leg) (post d = leg) (concat K (post delta) end leg native0 finish-unit) ori
        (concat K (post d) (post delta) leg l)
        (recovered-leg-path-at-identity-normalized extext A seg-A z zero-z fibers x y w v f g r s p
          universal u j delta (test ou id) cert0 (boundary ou id)))
      (rev (post d = leg) (append fixed) canonical
        (whiskered-path-at-left-identity-normalized extext A seg-A ou a ov delta (first κ) leg ori)) in
    contravariant-representable-homotopy-agrees-from-identity funext A seg-A ou P
      (is-contravariant-representable-is-segal A seg-A ov) F G
      computed-recovered-leg-path whiskered-recovered-leg-path
      (right-cancel-concat K (post d) end leg native fixed finish-unit at-id) t h

#end recovered-leg-whiskering
```
