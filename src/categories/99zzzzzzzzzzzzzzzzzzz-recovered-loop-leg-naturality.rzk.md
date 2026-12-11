# The represented comparisons on both recovered legs

The comparison of the recovered loop with a supplied leg can be computed
on each test arrow into the loop of that leg's source. This retains the
actual comparison path before changing from the identity test to a
general test. See Cnossen, Definitions 1.3.13 and 4.1.6, Theorem 4.2.2,
and Riehl–Shulman §9.

```rzk
#lang rzk-1

#def append-to-reflected-path-of-four-steps
  ( X Y : U)
  ( F : X → Y)
  ( emb : is-emb X Y F)
  ( x y z : X)
  ( a b c : Y)
  ( p : F x = a)
  ( q : a = b)
  ( r : b = c)
  ( s : c = F y)
  ( h : y = z)
  : concat X x y z
      (inv-ap-is-emb X Y F emb x y (quadruple-concat Y (F x) a b c (F y) p q r s)) h =
    inv-ap-is-emb X Y F emb x z
      (quintuple-concat Y (F x) a b c (F y) (F z) p q r s (ap X Y y z F h))
  :=
    let base := inv-ap-is-emb X Y F emb x y (quadruple-concat Y (F x) a b c (F y) p q r s) in
    ind-path X y
      (\ z' h' → concat X x y z' base h' = inv-ap-is-emb X Y F emb x z'
        (quintuple-concat Y (F x) a b c (F y) (F z') p q r s (ap X Y y z' F h')))
      refl z h

#section recovered-loop-leg-comparison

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

#def recovered-leg-path-at-test uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t u : A)
  ( j : hom A u v)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)))
  ( d : let (b , (i , _)) := fibers x y f in
    hom A t (first (fibers b w (comp-is-segal A seg-A b x w i g))))
  ( test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  ( computes : first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) d = test)
  ( boundary : let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t test =
    conjugate-loop-along-path V (Z v) (R (Z u)) (rev V (R (Z u)) (Z v) c)
      (rev V (R (Z u)) (R (Z u)) (ap (hom A t u) V (Z u) (Z u) R q)))
  : let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    comp-is-segal A seg-A t a (O v) d (first κ) =
    comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j)
  :=
    let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let (κ , compare) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let Path := Z v = Z v in
    let inverse := rev V (Z v) (Z v) in
    let K := hom A t (O v) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let enc := first E in
    let original := first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
      extext A seg-A z zero-z fibers x y w v f g r s p universal t) d in
    let extract := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    let classifier := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let norm := extract test in
    let normalize := concat Path original (extract (classifier d)) norm
      (recovered-loop-of-simultaneous-test-agrees extext A seg-A z zero-z fibers x y w v f g r s p universal t d)
      (ap C Path (classifier d) test extract computes) in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    let image := ap (hom A t u) V (Z u) (Z u) R q in
    let base := rev V (R (Z u)) (Z v) c in
    let neg := conjugate-loop-along-path V (Z v) (R (Z u)) base (rev V (R (Z u)) (R (Z u)) image) in
    let pos := conjugate-loop-along-path V (Z v) (R (Z u)) base image in
    let actual := comp-is-segal A seg-A t a (O v) d (first κ) in
    let leg := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    let equal := quadruple-concat Path (enc actual) (inverse original) (inverse neg) pos (enc leg)
      (compare t d)
      (ap Path Path original neg inverse (concat Path original norm neg normalize boundary))
      (reverse-conjugate-of-reversed-loop V (Z v) (R (Z u)) base image)
      (rev Path (enc leg) pos (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t u v j h)) in
    inv-ap-is-emb K Path enc (is-emb-is-equiv K Path enc (second E)) actual leg equal


#def recovered-leg-path-change-test-arrow
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t u : A)
  ( j : hom A u v)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)))
  ( test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  ( boundary : let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t test =
    conjugate-loop-along-path V (Z v) (R (Z u)) (rev V (R (Z u)) (Z v) c)
      (rev V (R (Z u)) (R (Z u)) (ap (hom A t u) V (Z u) (Z u) R q)))
  : let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let H := hom A t a in
    let K := hom A t (O v) in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let F := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let post := postcomp-is-segal A seg-A a (O v) (first κ) t in
    let end := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    (d e : H) → (m : d = e) → (cert : F d = test) →
      let cert' := concat C (F e) (F d) test
        (rev C (F d) (F e) (ap H C d e F m)) cert in
      recovered-leg-path-at-test t u j h d test cert boundary =
        concat K (post d) (post e) end (ap H K d e post m)
          (recovered-leg-path-at-test t u j h e test cert' boundary)
  :=
    let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let H := hom A t a in
    let K := hom A t (O v) in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let F := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let post := postcomp-is-segal A seg-A a (O v) (first κ) t in
    let end := comp-is-segal A seg-A t (O u) (O v) h (ap-hom A A O u v j) in
    let path := \ (d : H) (cert : F d = test) → recovered-leg-path-at-test t u j h d test cert boundary in
    \ d e m cert →
      let P := post d = end in
      let c0 := concat C (F d) (F d) test refl cert in
      let at-refl := path d c0 in
      let eq0 := ap (F d = test) P c0 cert (path d) (left-unit-concat C (F d) test cert) in
      let base := concat P (path d cert) at-refl (concat K (post d) (post d) end refl at-refl)
        (rev P at-refl (path d cert) eq0)
        (rev P (concat K (post d) (post d) end refl at-refl) at-refl
          (left-unit-concat K (post d) end at-refl)) in
      ind-path H d
        (\ e' m' → let cert' := concat C (F e') (F d) test
          (rev C (F d) (F e') (ap H C d e' F m')) cert in
          path d cert = concat K (post d) (post e') end (ap H K d e' post m') (path e' cert'))
        base e m


#def recovered-leg-path-at-identity-normalized
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( u : A)
  ( j : hom A u v)
  ( d : let (b , (i , _)) := fibers x y f in
    let t := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    hom A t (first (fibers b w (comp-is-segal A seg-A b x w i g))))
  ( test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g
    (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)))
  ( computes : let t := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) d = test)
  ( boundary : let (t , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t u t null (id-hom A t) in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t test =
      conjugate-loop-along-path V (Z v) (R (Z u)) (rev V (R (Z u)) (Z v) c)
        (rev V (R (Z u)) (R (Z u)) (ap (hom A t u) V (Z u) (Z u) R q)))
  : let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let t := O u in
    let leg := ap-hom A A O u v j in
    let actual := comp-is-segal A seg-A t a (O v) d (first κ) in
    let pre-id := comp-is-segal A seg-A t t (O v) (id-hom A t) in
    concat (hom A t (O v)) actual (pre-id leg) leg
      (recovered-leg-path-at-test t u j (id-hom A t) d test computes boundary)
      (id-comp-is-segal A seg-A t (O v) leg) =
      oriented-loop-recovery-agrees-with-leg-at-identity extext A seg-A z zero-z fibers x y w v f g r s p
        universal u j d test computes boundary
  :=
    let O := \ (k : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers k) in
    let t := O u in
    let h := id-hom A t in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let (κ , compare) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let Path := Z v = Z v in
    let inverse := rev V (Z v) (Z v) in
    let K := hom A t (O v) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let enc := first E in
    let original := first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
      extext A seg-A z zero-z fibers x y w v f g r s p universal t) d in
    let extract := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    let classifier := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let norm := extract test in
    let normalize := concat Path original (extract (classifier d)) norm
      (recovered-loop-of-simultaneous-test-agrees extext A seg-A z zero-z fibers x y w v f g r s p universal t d)
      (ap C Path (classifier d) test extract computes) in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t u) h in
    let image := ap (hom A t u) V (Z u) (Z u) R q in
    let base := rev V (R (Z u)) (Z v) c in
    let neg := conjugate-loop-along-path V (Z v) (R (Z u)) base (rev V (R (Z u)) (R (Z u)) image) in
    let pos := conjugate-loop-along-path V (Z v) (R (Z u)) base image in
    let actual := comp-is-segal A seg-A t a (O v) d (first κ) in
    let leg := ap-hom A A O u v j in
    let id-leg := comp-is-segal A seg-A t t (O v) h leg in
    append-to-reflected-path-of-four-steps K Path enc (is-emb-is-equiv K Path enc (second E))
      actual id-leg leg (inverse original) (inverse neg) pos
      (compare t d)
      (ap Path Path original neg inverse (concat Path original norm neg normalize boundary))
      (reverse-conjugate-of-reversed-loop V (Z v) (R (Z u)) base image)
      (rev Path (enc id-leg) pos (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t u v j h))
      (id-comp-is-segal A seg-A t (O v) leg)

#end recovered-loop-leg-comparison
```
