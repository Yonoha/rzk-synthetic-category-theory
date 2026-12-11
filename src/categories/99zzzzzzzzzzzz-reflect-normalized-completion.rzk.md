# Reflecting the normalized square path to the original pullback completion

The full chosen completion lifts the chosen loop-span square. The
actual loop image of a supplied completion is compared with a
normalized square on the same two mixed-fiber boundaries. Equality
of the normalized square path with the chosen path therefore
identifies the entire looped completions. Reflection through the
equivalence of actual completion types recovers equality of the
original dependent completions. This uses the normalization equality
as specified input. See Cnossen, Definitions 1.3.13 and 4.1.6 and the
converse proof of Theorem 4.2.2, and HoTT Book, §§2.7 and 4.7.

```rzk
#lang rzk-1

#section transport-actual-completion

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def eq-actual-pullback-completions-from-carried-cocone
  uses (funext extext A seg-A x y w f g)
  : let C := span-cocone-data A seg-A x y w f g in
    let PB := is-pullback-span-cocone A seg-A x y w f g extext in
    (a b : A) → (c : C a) → (d : C b) → (u : PB a c) → (v : PB b d) →
    (e : a = b) → (e' : transport A C a b e c = d) →
    (a , (c , u)) =_{actual-pullback-completion-type A seg-A extext x y w f g} (b , (d , v))
  :=
    let C := span-cocone-data A seg-A x y w f g in
    let PB := is-pullback-span-cocone A seg-A x y w f g extext in
    let B := \ (a : A) → Σ (c : C a) , PB a c in
    \ a b c d u v e e' →
      let Goal := \ (b' : A) (e'' : a = b') →
        (d' : C b') → (v' : PB b' d') → (c' : transport A C a b' e'' c = d') →
        (a , (c , u)) =_{Σ (t : A) , B t} (b' , (d' , v')) in
      let Base := \ (d' : C a) (v' : PB a d') (c' : c = d') →
        eq-pair A B (a , (c , u)) (a , (d' , v'))
          (refl , eq-pair (C a) (PB a) (c , u) (d' , v')
            (c' , first (is-prop-is-pullback-span-cocone funext A seg-A extext x y w f g a d'
              (transport (C a) (PB a) c d' c' u) v'))) in
      ind-path A a Goal Base b e d v e'

#end transport-actual-completion

#section reflect-actual-completion

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A (first rezk-A) z zero-z
#variable loop-equiv : is-equiv A A
  (\ (u : A) → first (chosen-loop-square-from-fibers extext A (first rezk-A) z zero-z fibers u))
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A (first rezk-A) x y v f r =
  comp-is-segal A (first rezk-A) x w v g s
#variable universal : has-pullback-hom-mapping-property extext A (first rezk-A) x y w v f g r s p

#def eq-actual-completions-from-normalized-looped-square-path
  uses (funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  : let seg-A := first rezk-A in
    let chosen := actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext in
    let norm := normalized-supplied-looped-pullback-cocone
      extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal in
    let (v0 , (_ , (c0 , (_ , proof0)))) :=
      chosen-span-pullback-completion-from-loop-equivalence funext extext A seg-A z zero-z fibers loop-equiv x y w f g in
    (eq : first norm = first chosen) →
    (v0 , (c0 , proof0)) =_{actual-pullback-completion-type A seg-A extext x y w f g}
      (v , ((s , (r , p)) , universal))
  :=
    let seg-A := first rezk-A in
    let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Ff := ap-hom A A O x y f in
    let Fg := ap-hom A A O x w g in
    let P := comp-is-segal A seg-A (O x) (O y) a Ff dy = comp-is-segal A seg-A (O x) (O w) a Fg dw in
    let C := span-cocone-data A seg-A (O x) (O y) (O w) Ff Fg in
    let S := actual-pullback-completion-type A seg-A extext x y w f g in
    let T := actual-pullback-completion-type A seg-A extext (O x) (O y) (O w) Ff Fg in
    let E := equiv-actual-pullback-completion-types A A seg-A seg-A extext funext O loop-equiv x y w f g in
    let encode := first E in
    let (q , proof) := actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext in
    let norm := normalized-supplied-looped-pullback-cocone
      extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal in
    let (v0 , (matching , (c0 , (cert , proof0)))) :=
      chosen-span-pullback-completion-from-loop-equivalence funext extext A seg-A z zero-z fibers loop-equiv x y w f g in
    let canonical : C a := (dw , (dy , q)) in
    let norm-c : C a := (dw , (dy , first norm)) in
    let src : S := (v0 , (c0 , proof0)) in
    let dest : S := (v , ((s , (r , p)) , universal)) in
    let mid : T := (a , (canonical , proof)) in
    let back := rev A (O v0) a matching in
    let loop-c0 := ap-span-cocone A A seg-A seg-A O x y w f g v0 c0 in
    let loop-c := ap-span-cocone A A seg-A seg-A O x y w f g v (s , (r , p)) in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let onward := eq-iso-is-rezk A rezk-A a (O v) κ in
    let before := eq-actual-pullback-completions-from-carried-cocone funext extext A seg-A (O x) (O y) (O w) Ff Fg
      a (O v0) canonical loop-c0 proof (second (second (encode src))) back
      (rev (C (O v0)) loop-c0 (transport A C a (O v0) back canonical) cert) in
    \ eq →
      let move := ap P (C a) q (first norm) (\ h → (dw , (dy , h))) (rev P (first norm) q eq) in
      let start := transport A C a (O v) onward canonical in
      let next := transport A C a (O v) onward norm-c in
      let shift := ap (C a) (C (O v)) canonical norm-c (transport A C a (O v) onward) move in
      let after := eq-actual-pullback-completions-from-carried-cocone funext extext A seg-A (O x) (O y) (O w) Ff Fg
        a (O v) canonical loop-c proof (second (second (encode dest))) onward
        (concat (C (O v)) start next loop-c shift (first (second (second norm)))) in
      inv-ap-is-emb S T encode (is-emb-is-equiv S T encode (second E)) src dest
        (concat T (encode src) mid (encode dest) (rev T mid (encode src) before) after)

#end reflect-actual-completion
```
