# The recovered isomorphism preserves the actual looped span legs

Reverse the path in the recovered loop test. The opposite orientations
of the two projections in the simultaneous decoder then give the actual
loop images of both outgoing arrows. Contravariant Yoneda identifies the
chosen mixed fiber with the loop of the supplied fourth vertex and the
test at the identity proves the two actual equalities of arrows.

See Cnossen, Definitions 1.3.13 and 4.1.6, Lemma 4.1.7 and Theorem 4.2.2,
Riehl–Shulman §9, and HoTT Book §§2.1–2.2.

```rzk
#lang rzk-1

#def reverse-conjugate-of-reversed-loop
  ( W : U)
  ( x y : W)
  ( p : x = y)
  ( l : y = y)
  : rev W x x (conjugate-loop-along-path W x y p (rev W y y l)) =
    conjugate-loop-along-path W x y p l
  :=
    ind-path W x
      (\ z q → (m : z = z) → rev W x x (conjugate-loop-along-path W x z q (rev W z z m)) =
        conjugate-loop-along-path W x z q m)
      (\ m →
        let M := x = x in
        let inverse := rev W x x in
        let n := inverse m in
        let trivial-conj := conjugate-loop-along-path W x x refl in
        triple-concat M (inverse (trivial-conj n)) (inverse n) m (trivial-conj m)
          (ap M M (trivial-conj n) n inverse (left-unit-concat W x x n))
          (rev-rev W x x m)
          (rev M (trivial-conj m) m (left-unit-concat W x x m))) y p l

#section oriented-actual-loop-recovery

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

#def oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let ov := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    Σ (κ : Iso A seg-A a ov) , (t : A) → (h : hom A t a) →
      let Z := zero-morphism A seg-A z zero-z t v in
      first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v)
        (comp-is-segal A seg-A t a ov h (first κ)) =
      rev (hom A t v) Z Z (first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
        extext A seg-A z zero-z fibers x y w v f g r s p universal t) h)
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let ov := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let H := \ (t : A) → hom A t a in
    let K := \ (t : A) → hom A t ov in
    let Z := \ (t : A) → zero-morphism A seg-A z zero-z t v in
    let Path := \ (t : A) → Z t = Z t in
    let loop := \ (t : A) → equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let mixed := \ (t : A) → equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
      extext A seg-A z zero-z fibers x y w v f g r s p universal t in
    let oriented := \ (t : A) → equiv-comp (H t) (Path t) (Path t) (mixed t)
      (equiv-rev (hom A t v) (Z t) (Z t)) in
    let decode := \ (t : A) → inv-equiv (K t) (Path t) (loop t) in
    let E := \ (t : A) → equiv-comp (H t) (Path t) (K t) (oriented t) (decode t) in
    let (κ , computes) := isomorphism-from-contravariant-representable-equivalences A seg-A a ov E in
    (κ , \ (t : A) (h : H t) →
      let dest := first (oriented t) h in
      let m := comp-is-segal A seg-A t a ov h (first κ) in
      let n := first (decode t) dest in
      concat (Path t) (first (loop t) m) (first (loop t) n) dest
        (ap (K t) (Path t) m n (first (loop t)) (computes t h))
        (inv-equiv-cancel' (K t) (Path t) (loop t) dest))

#def oriented-loop-recovery-agrees-with-leg-at-identity
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( u : A)
  ( j : hom A u v)
  ( δ : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    hom A (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)) a)
  ( test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g
    (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)))
  ( computes : let t := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) δ = test)
  ( boundary : let (t , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t u t null (id-hom A t) in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t test =
    conjugate-loop-along-path V (Z v) (R (Z u)) (rev V (R (Z u)) (Z v) c)
      (rev V (R (Z u)) (R (Z u)) (ap (hom A t u) V (Z u) (Z u) R q)))
  : let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := first oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism in
    comp-is-segal A seg-A (O u) a (O v) δ (first κ) = ap-hom A A O u v j
  :=
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let (t , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let (κ , compare) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let Path := Z v = Z v in
    let inverse := rev V (Z v) (Z v) in
    let K := hom A t (O v) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let enc := first E in
    let original := first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
      extext A seg-A z zero-z fibers x y w v f g r s p universal t) δ in
    let extract := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    let classifier := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let norm := extract test in
    let normalize := concat Path original (extract (classifier δ)) norm
      (recovered-loop-of-simultaneous-test-agrees extext A seg-A z zero-z fibers x y w v f g r s p universal t δ)
      (ap C Path (classifier δ) test extract computes) in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t u t null (id-hom A t) in
    let image := ap (hom A t u) V (Z u) (Z u) R q in
    let base := rev V (R (Z u)) (Z v) c in
    let neg := conjugate-loop-along-path V (Z v) (R (Z u)) base (rev V (R (Z u)) (R (Z u)) image) in
    let pos := conjugate-loop-along-path V (Z v) (R (Z u)) base image in
    let actual := comp-is-segal A seg-A t a (O v) δ (first κ) in
    let leg := ap-hom A A O u v j in
    let leg-at-id := comp-is-segal A seg-A t t (O v) (id-hom A t) leg in
    let leg-action := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t u v j (id-hom A t) in
    let equal := quintuple-concat Path (enc actual) (inverse original) (inverse neg) pos (enc leg-at-id) (enc leg)
      (compare t δ)
      (ap Path Path original neg inverse (concat Path original norm neg normalize boundary))
      (reverse-conjugate-of-reversed-loop V (Z v) (R (Z u)) base image)
      (rev Path (enc leg-at-id) pos leg-action)
      (ap K Path leg-at-id leg enc (id-comp-is-segal A seg-A t (O v) leg)) in
    inv-ap-is-emb K Path enc (is-emb-is-equiv K Path enc (second E)) actual leg equal

#def oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism-on-legs
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let δy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let δw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let κ := first oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism in
    product
      (comp-is-segal A seg-A (O y) a (O v) δy (first κ) = ap-hom A A O y v r)
      (comp-is-segal A seg-A (O w) a (O v) δw (first κ) = ap-hom A A O w v s)
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let (δy , fy) := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let (δw , fw) := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g in
    let enc := \ (t : A) → first (equiv-hom-mixed-span-fiber-to-simultaneous-tests
      extext A seg-A z zero-z fibers x y w f g t) in
    let unit-test := \ (t : A) (δ : hom A t a) →
      ap (hom A t a) (C t) (comp-is-segal A seg-A t t a (id-hom A t) δ) δ (enc t)
        (id-comp-is-segal A seg-A t a δ) in
    let norm := \ (t : A) (δ : hom A t a) (test : C t)
        (formula : enc t (comp-is-segal A seg-A t t a (id-hom A t) δ) = test) →
      concat (C t) (enc t δ) (enc t (comp-is-segal A seg-A t t a (id-hom A t) δ)) test
        (rev (C t) (enc t (comp-is-segal A seg-A t t a (id-hom A t) δ)) (enc t δ) (unit-test t δ)) formula in
    let hy := id-hom A (O y) in
    let hw := id-hom A (O w) in
    let testy := first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g (O y) hy in
    let testw := second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g (O w) hw in
    (oriented-loop-recovery-agrees-with-leg-at-identity y r δy testy (norm (O y) δy testy (fy (O y) hy))
      (recovered-loop-of-first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal (O y) hy) ,
     oriented-loop-recovery-agrees-with-leg-at-identity w s δw testw (norm (O w) δw testw (fw (O w) hw))
      (recovered-loop-of-second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w v f g r s p universal (O w) hw))

#end oriented-actual-loop-recovery
```
