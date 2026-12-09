# Right adjoint to endpoint evaluation on sections

Fix an arrow in the base of a cocartesian family. Precomposition
with the transports to its last fiber sends a map on that fiber
to a section of the family of function types along the arrow.
Evaluation at the last endpoint is left adjoint to this extension
for a Segal target.

```rzk
#lang rzk-1

#def comp-from-square-with-identity-right-side
  ( A : U)
  ( seg-A : is-segal A)
  ( a b c : A)
  ( bottom : hom A a c)
  ( left : hom A a b)
  ( top : hom A b c)
  ( right : hom A c c)
  ( sq : ((t , s) : (2 × 2)) → A
    [t ≡ 0₂ ↦ bottom s, s ≡ 0₂ ↦ left t, s ≡ 1₂ ↦ right t, t ≡ 1₂ ↦ top s])
  ( right-id : right = id-hom A c)
  : comp-is-segal A seg-A a b c left top = bottom
  :=
    let H : U := hom A a c in
    let by-top := comp-is-segal A seg-A a b c left top in
    let by-bottom := comp-is-segal A seg-A a c c bottom right in
    let by-id := comp-is-segal A seg-A a c c bottom (id-hom A c) in
    triple-concat H by-top by-bottom by-id bottom
      (rev H by-bottom by-top (comp-eq-square-is-segal A seg-A (\ p → sq p)))
      (ap (hom A c c) H right (id-hom A c) (comp-is-segal A seg-A a c c bottom) right-id)
      (comp-id-is-segal A seg-A a c bottom)

#section endpoint-transport-sections

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variables a b : B
#variable u : hom B a b

#def suffix-lifts-for-endpoint-sections uses (funext extext B P inner-P rezk-P lifts a b u)
  ( t : Δ¹)
  : (x : P (u t)) → cocartesian-lift B (u t) b (\ r → u (sup t r)) P x
  := \ x → endpoint-fixed-cocartesian-suffix-lifts funext extext B P inner-P rezk-P lifts a b u t x

#def point-along-endpoint-transport uses (funext extext B P inner-P rezk-P lifts a b u)
  ( t r : Δ¹)
  ( x : P (u t))
  : P (u (sup t r))
  := first (second (suffix-lifts-for-endpoint-sections t x)) r

#def remaining-transport-lift uses (funext extext B P inner-P rezk-P lifts a b u)
  ( t r : Δ¹)
  ( x : P (u t))
  : cocartesian-lift B (u (sup t r)) b (\ s → u (sup (sup t r) s)) P
      (point-along-endpoint-transport t r x)
  :=
    let lift := suffix-lifts-for-endpoint-sections t x in
    ( first lift
    , ( \ s → point-along-endpoint-transport t (sup r s) x
      , is-cocartesian-subarrow-of-cocartesian-lift funext extext B P inner-P rezk-P lifts (u t) b
          (\ s → u (sup t s)) x lift (r , 1₂)))

#def is-contr-pair-of-lift-comparisons
  uses (funext extext B P inner-P rezk-P)
  ( p q : B)
  ( v : hom B p q)
  ( x : P p)
  ( m n : cocartesian-lift B p q v P x)
  : is-contr (Eq-Σ (P q) (\ y → dhom B p q v P x y)
      (first m , first (second m)) (first n , first (second n)))
  :=
    let E : P q → U := \ y → dhom B p q v P x y in
    let Unmarked : U := total-type (P q) E in
    let mark : Unmarked → U := \ (y , f) → is-cocartesian-arrow B p q v P x y f in
    let Marked : U := total-type Unmarked mark in
    let flatten := associative-Σ (P q) E (\ y f → is-cocartesian-arrow B p q v P x y f) in
    let cm := first flatten m in
    let cn := first flatten n in
    let projection : Marked → Unmarked := projection-total-type Unmarked mark in
    let mono := is-emb-subtype-projection Unmarked mark
      (\ (y , f) → is-prop-is-cocartesian-arrow funext B P p q v x y f) in
    let contr-marked : is-contr Marked :=
      is-contr-equiv-is-contr (cocartesian-lift B p q v P x) Marked flatten
        (is-contr-cocartesian-lift funext extext B P inner-P p q v x (rezk-P q) m) in
    let contr-unmarked-path : is-contr (projection cm = projection cn) :=
      is-contr-equiv-is-contr (cm = cn) (projection cm = projection cn)
        (ap Marked Unmarked cm cn projection , mono cm cn)
        (is-prop-is-contr Marked contr-marked cm cn) in
    is-contr-equiv-is-contr (projection cm = projection cn)
      (Eq-Σ (P q) E (projection cm) (projection cn))
      (extensionality-Σ (P q) E (projection cm) (projection cn)) contr-unmarked-path

#def endpoint-agreement-along-coherent-transport uses (funext extext B P inner-P rezk-P lifts a b u)
  ( t : Δ¹)
  ( x : P (u t))
  : (r : Δ¹) →
    (first (suffix-lifts-for-endpoint-sections (sup t r) (point-along-endpoint-transport t r x)) =
      first (suffix-lifts-for-endpoint-sections t x))
    [r ≡ 0₂ ↦ refl, r ≡ 1₂ ↦ refl]
  :=
    let E : (r : Δ¹) → P b → U := \ r y →
      dhom B (u (sup t r)) b (\ s → u (sup (sup t r) s)) P (point-along-endpoint-transport t r x) y in
    let chosen : (r : Δ¹) → total-type (P b) (E r) := \ r →
      let lift := suffix-lifts-for-endpoint-sections (sup t r) (point-along-endpoint-transport t r x) in
      (first lift , first (second lift)) in
    let remaining : (r : Δ¹) → total-type (P b) (E r) := \ r →
      let lift := remaining-transport-lift t r x in (first lift , first (second lift)) in
    let C : Δ¹ → U := \ r → Eq-Σ (P b) (E r) (chosen r) (remaining r) in
    let at0 : C 0₂ := (refl , refl) in
    let at1 : C 1₂ := (refl , refl) in
    let comparisons := first (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext)
      2 Δ¹ ∂Δ¹ C
      (\ r → is-contr-pair-of-lift-comparisons (u (sup t r)) b (\ s → u (sup (sup t r) s)) (point-along-endpoint-transport t r x)
        (suffix-lifts-for-endpoint-sections (sup t r) (point-along-endpoint-transport t r x)) (remaining-transport-lift t r x))
      (\ r → recOR (r ≡ 0₂ ↦ at0 , r ≡ 1₂ ↦ at1))) in
    \ r → first (comparisons r)

#variable S : U

#def interval-functor-sections uses (B P a b u S) : U := (t : Δ¹) → P (u t) → S

#def is-rezk-interval-functor-sections uses (funext extext B P a b u S)
  ( rezk-S : is-rezk S)
  : is-rezk interval-functor-sections
  :=
    is-rezk-extension-type funext extext 2 Δ¹ (\ t → P (u t) → S)
      (\ t → is-rezk-function-type funext extext (P (u t)) (\ _ → S) (\ _ → rezk-S))

#def evaluate-at-last-fiber uses (B P a b u S)
  : interval-functor-sections → P b → S
  := \ h → h 1₂

#def extend-from-last-fiber-by-precomposition uses (funext extext B P inner-P rezk-P lifts a b u S)
  : (P b → S) → interval-functor-sections
  := \ g t x → g (first (suffix-lifts-for-endpoint-sections t x))

#def unit-of-extension-from-last-fiber uses (funext extext B P inner-P rezk-P lifts a b u S)
  ( h : interval-functor-sections)
  : hom interval-functor-sections h (extend-from-last-fiber-by-precomposition (evaluate-at-last-fiber h))
  := \ r t x → h (sup t r) (point-along-endpoint-transport t r x)

#def unit-is-identity-on-extension-from-last-fiber uses (funext extext B P inner-P rezk-P lifts a b u S)
  ( g : P b → S)
  : unit-of-extension-from-last-fiber (extend-from-last-fiber-by-precomposition g) =
    id-hom interval-functor-sections (extend-from-last-fiber-by-precomposition g)
  :=
    let G : U := interval-functor-sections in
    let image : G := extend-from-last-fiber-by-precomposition g in
    let eta-at-image := unit-of-extension-from-last-fiber image in
    let K : Δ¹ → U := \ t → (x : P (u t)) → hom S (image t x) (image t x) in
    let Fields : U := (t : Δ¹) → K t in
    let field : Fields := \ t x r → eta-at-image r t x in
    let id-field : Fields := \ t x → id-hom S (image t x) in
    let to-arrow : Fields → hom G image image := \ f r t x → f t x r in
    ap Fields (hom G image image) field id-field to-arrow
      (naiveextext-extext extext 2 Δ¹ (\ _ → BOT) K (\ _ → recBOT) field id-field
        (\ t → eq-htpy funext (P (u t)) (\ x → hom S (image t x) (image t x)) (field t) (id-field t)
          (\ x → naiveextext-extext extext 2 Δ¹ ∂Δ¹ (\ _ → S) (\ _ → image t x)
            (field t x) (id-field t x)
            (\ r → ap (P b) S
              (first (suffix-lifts-for-endpoint-sections (sup t r) (point-along-endpoint-transport t r x)))
              (first (suffix-lifts-for-endpoint-sections t x)) g
              (endpoint-agreement-along-coherent-transport t x r)))))

#def is-equiv-evaluate-at-last-fiber-on-homs-into-extension uses (funext extext B P inner-P rezk-P lifts a b u S)
  ( seg-A : is-segal interval-functor-sections)
  ( seg-C : is-segal (P b → S))
  ( h : interval-functor-sections)
  ( g : P b → S)
  : is-equiv (hom interval-functor-sections h (extend-from-last-fiber-by-precomposition g))
      (hom (P b → S) (evaluate-at-last-fiber h) g)
      (ap-hom interval-functor-sections (P b → S) evaluate-at-last-fiber h (extend-from-last-fiber-by-precomposition g))
  :=
    let A : U := interval-functor-sections in
    let C : U := P b → S in
    let ev : A → C := evaluate-at-last-fiber in
    let extend : C → A := extend-from-last-fiber-by-precomposition in
    let eta-transformation : nat-trans A (\ _ → A) (identity A) (\ j → extend (ev j)) :=
      \ t j → unit-of-extension-from-last-fiber j t in
    let Z : U := hom C (ev h) g in
    let W : U := hom A h (extend g) in
    let eta : hom A h (extend (ev h)) := unit-of-extension-from-last-fiber h in
    let eval-edge : W → Z := ap-hom A C ev h (extend g) in
    let transport-edge : Z → W := \ e →
      comp-is-segal A seg-A h (extend (ev h)) (extend g) eta (ap-hom C A extend (ev h) g e) in
    let retract : (e : Z) → eval-edge (transport-edge e) = e := \ e →
      let arrow := ap-hom C A extend (ev h) g e in
      let triangle := witness-comp-is-segal A seg-A h (extend (ev h)) (extend g) eta arrow in
      let left-id : hom C (ev h) (ev h) := id-hom C (ev h) in
      let F : U := Σ (k : Z) , hom2 C (ev h) (ev h) g left-id e k in
      let with-witness : F := (eval-edge (transport-edge e) , \ p → ev (triangle p)) in
      let desired : F := (e , id-comp-witness C (ev h) g e) in
      ap F Z with-witness desired (\ v → first v)
        (all-elements-equal-is-contr F (seg-C (ev h) (ev h) g left-id e) with-witness desired) in
    let section : (e : W) → transport-edge (eval-edge e) = e := \ e →
      let right-edge := unit-of-extension-from-last-fiber (extend g) in
      comp-from-square-with-identity-right-side A seg-A h (extend (ev h)) (extend g)
        e eta (ap-hom C A extend (ev h) g (eval-edge e)) right-edge
        (\ (t , s) → eta-transformation t (e s))
        (unit-is-identity-on-extension-from-last-fiber g) in
    ((transport-edge , section) , (transport-edge , retract))

#def is-fully-faithful-extension-from-last-fiber-from-segal uses (funext extext B P inner-P rezk-P lifts a b u S)
  ( seg-A : is-segal interval-functor-sections)
  ( seg-C : is-segal (P b → S))
  ( g h : P b → S)
  : is-equiv (hom (P b → S) g h)
      (hom interval-functor-sections (extend-from-last-fiber-by-precomposition g) (extend-from-last-fiber-by-precomposition h))
      (ap-hom (P b → S) interval-functor-sections extend-from-last-fiber-by-precomposition g h)
  :=
    let A : U := interval-functor-sections in
    let C : U := P b → S in
    let extend : C → A := extend-from-last-fiber-by-precomposition in
    let source : U := hom C g h in
    let target : U := hom A (extend g) (extend h) in
    let map : source → target := ap-hom C A extend g h in
    let eval : target → source := ap-hom A C evaluate-at-last-fiber (extend g) (extend h) in
    is-equiv-right-factor source target source map eval
      (is-equiv-evaluate-at-last-fiber-on-homs-into-extension seg-A seg-C (extend g) h)
      (is-equiv-identity source)

#def is-segal-interval-functor-sections uses (funext extext B P a b u S)
  ( seg-S : is-segal S)
  : is-segal interval-functor-sections
  :=
    is-segal-extension-type extext 2 Δ¹ (\ t → P (u t) → S)
      (\ t → is-segal-function-type funext (P (u t)) (\ _ → S) (\ _ → seg-S))

#def last-fiber-evaluation-adjunction uses (funext extext B P inner-P rezk-P lifts a b u S)
  ( seg-S : is-segal S)
  : is-transposing-adj interval-functor-sections (P b → S)
      evaluate-at-last-fiber extend-from-last-fiber-by-precomposition
  :=
    let A : U := interval-functor-sections in
    let C : U := P b → S in
    let seg-A := is-segal-interval-functor-sections seg-S in
    let seg-C := is-segal-function-type funext (P b) (\ _ → S) (\ _ → seg-S) in
    \ h g →
      let ev := ap-hom A C evaluate-at-last-fiber h (extend-from-last-fiber-by-precomposition g) in
      inv-equiv (hom A h (extend-from-last-fiber-by-precomposition g)) (hom C (evaluate-at-last-fiber h) g)
        (ev , is-equiv-evaluate-at-last-fiber-on-homs-into-extension seg-A seg-C h g)

#def is-fully-faithful-extension-from-last-fiber uses (funext extext B P inner-P rezk-P lifts a b u S)
  ( seg-S : is-segal S)
  ( g h : P b → S)
  : is-equiv (hom (P b → S) g h)
      (hom interval-functor-sections (extend-from-last-fiber-by-precomposition g) (extend-from-last-fiber-by-precomposition h))
      (ap-hom (P b → S) interval-functor-sections extend-from-last-fiber-by-precomposition g h)
  :=
    is-fully-faithful-extension-from-last-fiber-from-segal (is-segal-interval-functor-sections seg-S)
      (is-segal-function-type funext (P b) (\ _ → S) (\ _ → seg-S)) g h

#end endpoint-transport-sections
```
