# The specified zero absorption on both arms

The same composite and the same proof of absorption occur twice.
After induction on the three base paths, the remaining composite
absorption and its comparison form a contractible fiber. This allows
the two actual boundary computations to be used together.

```rzk
#lang rzk-1

#def contractible-composite-comparison
  ( W : U)
  ( b : W)
  : is-contr (Σ (u : b = b) , refl =_{b = b} concat W b b b refl u)
  :=
    let B := b = b in
    let E := equiv-preconcat W b b b refl in
    let F := \ (u : B) → refl =_{B} first E u in
    let G := \ (u : B) → first E u = refl in
    is-contr-equiv-is-contr' (Σ (u : B) , F u) (Σ (u : B) , G u)
      (total-equiv-family-of-equiv B F G (\ u → equiv-rev B refl (first E u)))
      (is-contr-map-is-equiv B B (first E) (second E) refl)

#section mark-absorption

#variables Y W : U
#variable R : Y → W
#variable y : Y
#variable d : y = y

#def agreement-after-diagonal-absorption uses (Y W R y d)
  ( s : Y)
  ( a : s = y)
  ( v z : W)
  ( g : R s = v)
  ( c : R y = z)
  ( j : v = z)
  ( h : concat W (R s) (R y) z (ap Y W s y R a) c = concat W (R s) v z g j)
  : U
  :=
    let r := R s in
    let t := R y in
    let i := ap Y W s y R a in
    let raw := diagonal-raw W r v g in
    let eq := compare-cone-path-along-zero-absorptions W r r t t v v z g refl g i i c c j j
      h h (left-unit-concat W v z j) in
    let base := normalized-cone-path-from-absorption-square W r r t t z raw i i c c eq in
    let arm := normalized-cone-loop-after-leg-loops Y Y W R R s y s y z a a c c raw base in
    let b := concat Y s y y a d in
    let inv := rev Y y y d in
    let w := concat Y s y y b inv in
    let q := rev (s = y) w a (retraction-postconcat Y s y y d a) in
    let eval := diagonal-evaluation Y W R s y y v z z g c c in
    let D := diagonal-evaluation-at-factor Y W R s y y v z z g c c in
    let P := z = z in
    let conj := conjugate-loop-along-path W z t (rev W t z c) in
    let cancel := conjugate-reflexive-loop W z t (rev W t z c) in
    let l := ap Y W y y R inv in
    let k := rev W t t (ap Y W y y R d) in
    let N := conj k in
    let p := conj l in
    let right := eval a (concat Y s y y a inv) in
    product
      (concat P (eval b a) (eval b w) N (ap (s = y) P a w (eval b) q) (D b d) =
        concat P (eval b a) (concat W z z z N (conj refl)) N
          (arm d refl) (concat-eq-right W z z z N (conj refl) refl cancel))
      (D a d =
        quadruple-concat P right (concat W z z z (conj refl) p) (concat W z z z refl p) p N
          (arm refl inv) (concat-eq-left W z z z (conj refl) refl cancel p) (left-unit-concat W z z p)
          (ap (t = t) P l k conj (ap-rev Y W y y R d)))

#def both-marks-after-diagonal-absorption uses (Y W R y d)
  ( s : Y)
  ( a : s = y)
  ( v z : W)
  ( g : R s = v)
  ( c : R y = z)
  ( j : v = z)
  ( h : concat W (R s) (R y) z (ap Y W s y R a) c = concat W (R s) v z g j)
  : agreement-after-diagonal-absorption s a v z g c j h
  :=
    let b := R y in
    let C := Σ (u : b = b) , refl =_{b = b} concat W b b b refl u in
    let P := \ (u : C) → agreement-after-diagonal-absorption y refl b b refl refl (first u) (second u) in
    let base : P (refl , refl) :=
      (first-trivial-arm Y W R y y d , second-trivial-arm Y W R y y d) in
    let rest := \ (s' : Y) (a' : s' = y) (v' z' : W) (g' : R s' = v') (c' : b = z') →
      (j' : v' = z') →
      (h' : concat W (R s') b z' (ap Y W s' y R a') c' = concat W (R s') v' z' g' j') →
      agreement-after-diagonal-absorption s' a' v' z' g' c' j' h' in
    let contract : rest y refl b b refl refl :=
      \ j' h' → transport C P (refl , refl) (j' , h')
        (all-elements-equal-is-contr C (contractible-composite-comparison W b) (refl , refl) (j' , h')) base in
    let absorb := \ (z' : W) (c' : b = z') →
      ind-path W b (\ z0 c0 → rest y refl b z0 refl c0) contract z' c' in
    let unit-case := \ (v' : W) (g' : b = v') →
      ind-path W b (\ v0 g0 → (z' : W) → (c' : b = z') → rest y refl v0 z' g0 c')
        absorb v' g' in
    ind-path-end Y y (\ s' a' → (v' : W) → (g' : R s' = v') → (z' : W) → (c' : b = z') →
      rest s' a' v' z' g' c') unit-case s a v g z c j h

#end mark-absorption
```
