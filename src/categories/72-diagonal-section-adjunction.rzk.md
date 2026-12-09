# Adjunctions for restriction to a diagonal

The same diagonal transport works on the full triangle and on its
outer horn. In both cases restriction to the diagonal has a fully
faithful right adjoint. The unit is induced by the chosen
transverse cocartesian lift, and is the identity on an extended
section.

```rzk
#lang rzk-1

#def is-equiv-on-homs-into-extended-object
  ( A C : U)
  ( seg-A : is-segal A)
  ( seg-C : is-segal C)
  ( x x' y : A)
  ( u : hom A x x')
  ( v : hom A y y)
  ( v-id : v = id-hom A y)
  ( c d : C)
  ( restrict : hom A x y → hom C c d)
  ( extend : hom C c d → hom A x' y)
  ( restrict-triangle : (h : hom C c d) → hom2 C c c d (id-hom C c) h
    (restrict (comp-is-segal A seg-A x x' y u (extend h))))
  ( natural-square : (k : hom A x y) → ((t , s) : (2 × 2)) → A
    [t ≡ 0₂ ↦ k s, s ≡ 0₂ ↦ u t, s ≡ 1₂ ↦ v t, t ≡ 1₂ ↦ extend (restrict k) s])
  : is-equiv (hom A x y) (hom C c d) restrict
  :=
    let D : U := hom C c d in
    let E : U := hom A x y in
    let transpose : D → E := \ h → comp-is-segal A seg-A x x' y u (extend h) in
    let retract : (k : E) → transpose (restrict k) = k :=
      \ k → comp-from-square-with-identity-right-side A seg-A x x' y k u (extend (restrict k))
        v (natural-square k) v-id in
    let section : (h : D) → restrict (transpose h) = h := \ h →
      let id-c : hom C c c := id-hom C c in
      let F : U := Σ (j : D) , hom2 C c c d id-c h j in
      let given : F := (restrict (transpose h) , restrict-triangle h) in
      let identity-composite : F := (h , id-comp-witness C c d h) in
      ap F D given identity-composite (\ p → first p)
        (all-elements-equal-is-contr F (seg-C c c d id-c h) given identity-composite) in
    ((transpose , retract) , (transpose , section))

#def diagonal-neighborhood
  ( rho : 2 → TOPE)
  : (2 × 2) → TOPE
  := \ (t , s) → s ≤ t ∧ (rho t ∨ t ≡ s)

#section diagonal-section-adjunction

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable base : Δ² → B
#variable S : U
#variable rho : 2 → TOPE

#def functor-sections-on-diagonal uses (B P base S) : U :=
  (t : Δ¹) → P (base (t , t)) → S

#def functor-sections-on-diagonal-neighborhood uses (B P base S rho) : U :=
  (p : diagonal-neighborhood rho) → P (base p) → S

#def restrict-functor-sections-to-diagonal uses (B P base S rho)
  : functor-sections-on-diagonal-neighborhood → functor-sections-on-diagonal
  := \ h t → h (t , t)

#def extend-functor-sections-from-diagonal uses (funext extext B P inner-P rezk-P lifts base S rho)
  : functor-sections-on-diagonal → functor-sections-on-diagonal-neighborhood
  :=
    \ h p x → h (first p) (first (diagonal-transport-lifts funext extext B P inner-P rezk-P lifts base p x))

#def unit-of-diagonal-section-extension uses (funext extext B P inner-P rezk-P lifts base S rho)
  ( h : functor-sections-on-diagonal-neighborhood)
  : hom functor-sections-on-diagonal-neighborhood h
      (extend-functor-sections-from-diagonal (restrict-functor-sections-to-diagonal h))
  :=
    \ r p x → h (first p , sup (second p) (inf (first p) r))
      (point-along-diagonal-transport funext extext B P inner-P rezk-P lifts base p r x)

#def unit-is-identity-on-extension-from-diagonal uses (funext extext B P inner-P rezk-P lifts base S rho)
  ( g : functor-sections-on-diagonal)
  : unit-of-diagonal-section-extension (extend-functor-sections-from-diagonal g) =
    id-hom functor-sections-on-diagonal-neighborhood (extend-functor-sections-from-diagonal g)
  :=
    let A : U := functor-sections-on-diagonal-neighborhood in
    let image : A := extend-functor-sections-from-diagonal g in
    let eta := unit-of-diagonal-section-extension image in
    let K : diagonal-neighborhood rho → U := \ p → (x : P (base p)) → hom S (image p x) (image p x) in
    let Fields : U := (p : diagonal-neighborhood rho) → K p in
    let field : Fields := \ p x r → eta r p x in
    let id-field : Fields := \ p x → id-hom S (image p x) in
    let to-arrow : Fields → hom A image image := \ f r p x → f p x r in
    ap Fields (hom A image image) field id-field to-arrow
      (naiveextext-extext extext (2 × 2) (diagonal-neighborhood rho) (\ _ → BOT) K (\ _ → recBOT) field id-field
        (\ p → eq-htpy funext (P (base p)) (\ x → hom S (image p x) (image p x)) (field p) (id-field p)
          (\ x → naiveextext-extext extext 2 Δ¹ ∂Δ¹ (\ _ → S) (\ _ → image p x)
            (field p x) (id-field p x)
            (\ r → ap (P (base (first p , first p))) S
              (first (diagonal-transport-lifts funext extext B P inner-P rezk-P lifts base
                (first p , sup (second p) (inf (first p) r))
                (point-along-diagonal-transport funext extext B P inner-P rezk-P lifts base p r x)))
              (first (diagonal-transport-lifts funext extext B P inner-P rezk-P lifts base p x))
              (g (first p)) (endpoint-agreement-along-diagonal-transport
                funext extext B P inner-P rezk-P lifts base p x r)))))

#def is-equiv-restrict-homs-into-diagonal-extension uses (funext extext B P inner-P rezk-P lifts base S rho)
  ( seg-A : is-segal functor-sections-on-diagonal-neighborhood)
  ( seg-C : is-segal functor-sections-on-diagonal)
  ( h : functor-sections-on-diagonal-neighborhood)
  ( g : functor-sections-on-diagonal)
  : is-equiv (hom functor-sections-on-diagonal-neighborhood h (extend-functor-sections-from-diagonal g))
      (hom functor-sections-on-diagonal (restrict-functor-sections-to-diagonal h) g)
      (ap-hom functor-sections-on-diagonal-neighborhood functor-sections-on-diagonal
        restrict-functor-sections-to-diagonal h (extend-functor-sections-from-diagonal g))
  :=
    let A : U := functor-sections-on-diagonal-neighborhood in
    let C : U := functor-sections-on-diagonal in
    let ev : A → C := restrict-functor-sections-to-diagonal in
    let extend : C → A := extend-functor-sections-from-diagonal in
    let eta : hom A h (extend (ev h)) := unit-of-diagonal-section-extension h in
    let restrict-hom := ap-hom A C ev h (extend g) in
    let extend-hom := ap-hom C A extend (ev h) g in
    is-equiv-on-homs-into-extended-object A C seg-A seg-C h (extend (ev h)) (extend g)
      eta (unit-of-diagonal-section-extension (extend g)) (unit-is-identity-on-extension-from-diagonal g)
      (ev h) g restrict-hom extend-hom
      (\ e p → ev (witness-comp-is-segal A seg-A h (extend (ev h)) (extend g) eta (extend-hom e) p))
      (\ k (t , s) → unit-of-diagonal-section-extension (k s) t)

#def is-segal-functor-sections-on-diagonal-neighborhood uses (funext extext B P base S rho)
  ( seg-S : is-segal S)
  : is-segal functor-sections-on-diagonal-neighborhood
  :=
    is-segal-extension-type extext (2 × 2) (diagonal-neighborhood rho) (\ p → P (base p) → S)
      (\ p → is-segal-function-type funext (P (base p)) (\ _ → S) (\ _ → seg-S))

#def diagonal-section-restriction-adjunction uses (funext extext B P inner-P rezk-P lifts base S rho)
  ( seg-S : is-segal S)
  : is-transposing-adj functor-sections-on-diagonal-neighborhood functor-sections-on-diagonal
      restrict-functor-sections-to-diagonal extend-functor-sections-from-diagonal
  :=
    let C : U := functor-sections-on-diagonal in
    let A : U := functor-sections-on-diagonal-neighborhood in
    let ev : A → C := restrict-functor-sections-to-diagonal in
    let extend : C → A := extend-functor-sections-from-diagonal in
    let seg-A : is-segal A := is-segal-functor-sections-on-diagonal-neighborhood seg-S in
    let seg-C : is-segal C :=
      is-segal-extension-type extext 2 Δ¹ (\ t → P (base (t , t)) → S)
        (\ t → is-segal-function-type funext (P (base (t , t))) (\ _ → S) (\ _ → seg-S)) in
    \ h g → inv-equiv (hom A h (extend g)) (hom C (ev h) g)
      (ap-hom A C ev h (extend g) , is-equiv-restrict-homs-into-diagonal-extension seg-A seg-C h g)


#def fully-faithful-diagonal-section-extension-from-segal uses (funext extext B P inner-P rezk-P lifts base S rho)
  ( seg-A : is-segal functor-sections-on-diagonal-neighborhood)
  ( seg-C : is-segal functor-sections-on-diagonal)
  ( f g : functor-sections-on-diagonal)
  : is-equiv (hom functor-sections-on-diagonal f g)
      (hom functor-sections-on-diagonal-neighborhood
        (extend-functor-sections-from-diagonal f) (extend-functor-sections-from-diagonal g))
      (ap-hom functor-sections-on-diagonal functor-sections-on-diagonal-neighborhood
        extend-functor-sections-from-diagonal f g)
  :=
    let C : U := functor-sections-on-diagonal in
    let A : U := functor-sections-on-diagonal-neighborhood in
    let ev : A → C := restrict-functor-sections-to-diagonal in
    let extend : C → A := extend-functor-sections-from-diagonal in
    let X : U := hom C f g in
    let Y : U := hom A (extend f) (extend g) in
    is-equiv-right-factor X Y X (ap-hom C A extend f g) (ap-hom A C ev (extend f) (extend g))
      (is-equiv-restrict-homs-into-diagonal-extension seg-A seg-C (extend f) g)
      (is-equiv-identity X)

#end diagonal-section-adjunction
```
