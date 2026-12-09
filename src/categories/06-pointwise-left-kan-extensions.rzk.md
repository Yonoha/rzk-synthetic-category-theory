# Pointwise left Kan extensions

For \(u:A\to B\), the comma type \((u\downarrow b)\) indexes the
pointwise colimit of \(F:A\to C\). A chosen colimit for each such diagram
gives a left adjoint to precomposition. This is the colimit case of
[Gratzer–Weinberger–Buchholtz, v4, Theorem 5.3](https://arxiv.org/pdf/2501.13229v4#page=29).
The formulation here uses a family of sHoTT colimits in the current
universe, Segalness of \(B\) and \(C\), and function extensionality.

```rzk
#lang rzk-1

#section pointwise-left-kan

#variables A B C : U
#variable u : A → B
#variable funext : FunExt
#variable is-segal-B : is-segal B
#variable is-segal-C : is-segal C

#def left-kan-comma-diagram
  ( F : A → C)
  ( b : B)
  : comma-over A B u b → C
  := \ p → F (comma-over-proj A B u b p)

#variable colimits : (F : A → C) → (b : B) → colimit (comma-over A B u b) C (left-kan-comma-diagram F b)

#def pointwise-left-kan uses (u colimits)
  : (A → C) → B → C
  := \ F b → first (first (colimits F b))

#def left-kan-representing-cocone uses (u funext is-segal-C colimits)
  ( F : A → C)
  ( b : B)
  : representing-element-family-cocone (comma-over A B u b) C
      (left-kan-comma-diagram F b)
  :=
    representing-element-family-cocone-colimit funext (comma-over A B u b) C
      is-segal-C (left-kan-comma-diagram F b) (colimits F b)
```

## Transposition

The colimit equivalences turn a transformation out of the left Kan
extension into a family of cocones. Covariant Yoneda, applied after
taking cocone legs, identifies these with transformations into the
restriction along \(u\).

```rzk
#def equiv-left-kan-cocone-legs uses (u)
  ( F : A → C)
  ( G : B → C)
  : Equiv
      ( (b : B) → (p : comma-over A B u b) →
        hom C (left-kan-comma-diagram F b p) (G b))
      ( (a : A) → (b : B) → hom B (u a) b → hom C (F a) (G b))
  :=
    ( \ legs a b s → legs b (a , s)
    , ( ( \ legs b (a , s) → legs a b s , \ _ → refl)
      , ( \ legs b (a , s) → legs a b s , \ _ → refl)))

#def equiv-left-kan-hom-to-cocone-legs uses (u funext is-segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  : Equiv
      ( hom (B → C) (pointwise-left-kan F) G)
      ( (a : A) → (b : B) → hom B (u a) b → hom C (F a) (G b))
  :=
    let component-arrows : U := (b : B) → hom C (pointwise-left-kan F b) (G b) in
    let cocones : U :=
      (b : B) → family-cocone (comma-over A B u b) C (left-kan-comma-diagram F b) (G b) in
    let legs : U :=
      (b : B) → (p : comma-over A B u b) → hom C (left-kan-comma-diagram F b p) (G b) in
    equiv-quadruple-comp
      ( hom (B → C) (pointwise-left-kan F) G)
      ( component-arrows)
      ( cocones)
      ( legs)
      ( (a : A) → (b : B) → hom B (u a) b → hom C (F a) (G b))
      ( equiv-components-nat-trans B (\ _ → C) (pointwise-left-kan F) G)
      ( equiv-function-equiv-family funext B
        ( \ b → hom C (pointwise-left-kan F b) (G b))
        ( \ b → family-cocone (comma-over A B u b) C (left-kan-comma-diagram F b) (G b))
        ( \ b → second (left-kan-representing-cocone F b) (G b)))
      ( equiv-function-equiv-family funext B
        ( \ b → family-cocone (comma-over A B u b) C (left-kan-comma-diagram F b) (G b))
        ( \ b → (p : comma-over A B u b) → hom C (left-kan-comma-diagram F b p) (G b))
        ( \ b → equiv-components-nat-trans (comma-over A B u b) (\ _ → C)
          ( left-kan-comma-diagram F b) (constant (comma-over A B u b) C (G b))))
      ( equiv-left-kan-cocone-legs F G)

#def left-kan-covariant-hom-family uses (is-segal-C)
  ( G : B → C)
  ( c : C)
  : is-covariant B (\ b → hom C c (G b))
  :=
    is-covariant-substitution-is-covariant C B
      ( hom C c)
      ( is-covariant-representable-is-segal C is-segal-C c)
      ( G)

#def equiv-left-kan-hom-to-restriction uses (u funext is-segal-B is-segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  : Equiv
      ( hom (B → C) (pointwise-left-kan F) G)
      ( hom (A → C) F (right-kan-precompose A B C u G))
  :=
    let legs : U := (a : A) → (b : B) → hom B (u a) b → hom C (F a) (G b) in
    let restricted-components : U := (a : A) → hom C (F a) (G (u a)) in
    equiv-triple-comp
      (hom (B → C) (pointwise-left-kan F) G)
      (legs)
      (restricted-components)
      (hom (A → C) F (right-kan-precompose A B C u G))
      (equiv-left-kan-hom-to-cocone-legs F G)
      ( equiv-function-equiv-family funext A
        ( \ a → (b : B) → hom B (u a) b → hom C (F a) (G b))
        ( \ a → hom C (F a) (G (u a)))
        ( \ a →
          ( evid B (u a) (\ b → hom C (F a) (G b))
          , yoneda-lemma funext B is-segal-B (u a)
            ( \ b → hom C (F a) (G b))
            ( left-kan-covariant-hom-family G (F a)))))
      ( inv-equiv (hom (A → C) F (right-kan-precompose A B C u G)) restricted-components
        (equiv-components-nat-trans A (\ _ → C) F (right-kan-precompose A B C u G)))

#def is-transposing-adj-pointwise-left-kan uses (u funext is-segal-B is-segal-C colimits)
  : is-transposing-adj (A → C) (B → C) pointwise-left-kan (right-kan-precompose A B C u)
  := equiv-left-kan-hom-to-restriction
```

## Pointwise cocones and the unit

The image of the identity of the representing object gives the chosen
colimit cocone, up to equality by covariant Yoneda. Evaluation at the
identity of \(u(a)\) defines the unit. Every other leg is its composite
with the action of the left Kan extension on the arrow \(u(a)\to b\).

```rzk
#def left-kan-pointwise-colimit uses (u funext is-segal-C colimits)
  ( F : A → C)
  ( b : B)
  : colimit (comma-over A B u b) C (left-kan-comma-diagram F b)
  :=
    let K : U := comma-over A B u b in
    let diagram : K → C := left-kan-comma-diagram F b in
    let chosen : colimit K C diagram := colimits F b in
    let apex : C := pointwise-left-kan F b in
    let replacement-leg : family-cocone K C diagram apex :=
      first (second (left-kan-representing-cocone F b) apex) (id-hom C apex) in
    let replacement : cocone K C diagram := (apex , replacement-leg) in
    let same-leg : replacement-leg = second (first chosen) :=
      evid-yon C is-segal-C apex (family-cocone K C diagram)
        ( is-covariant-family-cone-is-segal funext K C is-segal-C diagram)
        ( second (first chosen)) in
    ( replacement
    , transport-rev (cocone K C diagram) (is-initial (cocone K C diagram))
      ( replacement) (first chosen)
      ( ap (family-cocone K C diagram apex) (cocone K C diagram)
        ( replacement-leg) (second (first chosen)) (\ leg → (apex , leg)) same-leg)
      ( second chosen))

#def left-kan-colimit-leg uses (u funext is-segal-C colimits)
  ( F : A → C)
  ( a : A)
  ( b : B)
  ( s : hom B (u a) b)
  : hom C (F a) (pointwise-left-kan F b)
  := \ t → second (first (left-kan-pointwise-colimit F b)) t (a , s)

#def left-kan-unit uses (u funext is-segal-C colimits)
  ( F : A → C)
  : hom (A → C) F (right-kan-precompose A B C u (pointwise-left-kan F))
  := \ t a → left-kan-colimit-leg F a (u a) (id-hom B (u a)) t

#def left-kan-unit-natural-transformation uses (B u funext is-segal-C colimits)
  : hom ((A → C) → (A → C))
      (\ F → F) (\ F → right-kan-precompose A B C u (pointwise-left-kan F))
  := \ t F → left-kan-unit F t

#def left-kan-unit-is-transpose-of-identity uses (u funext is-segal-B is-segal-C colimits)
  ( F : A → C)
  : first (equiv-left-kan-hom-to-restriction F (pointwise-left-kan F))
      (id-hom (B → C) (pointwise-left-kan F))
    = left-kan-unit F
  := refl

#def left-kan-colimit-leg-is-unit-composition uses (u funext is-segal-B is-segal-C colimits)
  ( F : A → C)
  ( a : A)
  ( b : B)
  ( s : hom B (u a) b)
  : comp-is-segal C is-segal-C (F a) (pointwise-left-kan F (u a)) (pointwise-left-kan F b)
      ( \ t → left-kan-unit F t a)
      ( ap-hom B C (pointwise-left-kan F) (u a) b s)
    = left-kan-colimit-leg F a b s
  :=
    yon-evid-twice-pointwise
      B is-segal-B (u a)
      ( \ b' → hom C (F a) (pointwise-left-kan F b'))
      ( left-kan-covariant-hom-family (pointwise-left-kan F) (F a))
      ( left-kan-colimit-leg F a) b s

#def left-kan-compose-with-unit uses (u funext is-segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  ( η : hom (B → C) (pointwise-left-kan F) G)
  : hom (A → C) F (right-kan-precompose A B C u G)
  :=
    comp-is-segal (A → C) (is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C))
      F (right-kan-precompose A B C u (pointwise-left-kan F)) (right-kan-precompose A B C u G)
      ( left-kan-unit F)
      ( ap-hom (B → C) (A → C) (right-kan-precompose A B C u) (pointwise-left-kan F) G η)

#def left-kan-transposition-is-unit-composition uses (u funext is-segal-B is-segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  ( η : hom (B → C) (pointwise-left-kan F) G)
  : left-kan-compose-with-unit F G η
    = first (equiv-left-kan-hom-to-restriction F G) η
  :=
    let segal-functors-to-C : is-segal (A → C) :=
      is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C) in
    yon-evid-twice-pointwise
      (B → C)
      (is-segal-function-type funext B (\ _ → C) (\ _ → is-segal-C))
      (pointwise-left-kan F)
      ( \ H → hom (A → C) F (right-kan-precompose A B C u H))
      ( is-covariant-substitution-is-covariant (A → C) (B → C)
        ( hom (A → C) F)
        ( is-covariant-representable-is-segal (A → C) segal-functors-to-C F)
        ( right-kan-precompose A B C u))
      ( \ H → first (equiv-left-kan-hom-to-restriction F H))
      ( G) (η)

#def is-equiv-left-kan-compose-with-unit uses (u funext is-segal-B is-segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  : is-equiv
      ( hom (B → C) (pointwise-left-kan F) G)
      ( hom (A → C) F (right-kan-precompose A B C u G))
      ( left-kan-compose-with-unit F G)
  :=
    is-equiv-homotopy
      ( hom (B → C) (pointwise-left-kan F) G)
      ( hom (A → C) F (right-kan-precompose A B C u G))
      ( left-kan-compose-with-unit F G)
      ( first (equiv-left-kan-hom-to-restriction F G))
      ( left-kan-transposition-is-unit-composition F G)
      ( second (equiv-left-kan-hom-to-restriction F G))

#end pointwise-left-kan
```
