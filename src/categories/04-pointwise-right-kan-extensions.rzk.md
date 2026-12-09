# Pointwise right Kan extensions

For a functor \(u:A\to B\), the comma type \((b\downarrow u)\) consists
of pairs \((a,s)\) with \(s:b\to u(a)\). Its projection to \(A\)
determines the diagram whose limit computes the right Kan extension.

This is the limit formula of
[Gratzer–Weinberger–Buchholtz, v4, Theorem 5.4](https://arxiv.org/pdf/2501.13229v4#page=30).
Here the user of the theorem supplies the family of limits over these comma
types, in the universes of the existing sHoTT development. The construction
of the right adjoint and its pointwise limit cones uses Segalness of \(B\)
and \(C\) and function extensionality. The separate proof that the comma
types are Segal uses Segalness of \(A\) and extension extensionality.

```rzk
#lang rzk-1

#def comma-under
  ( A B : U)
  ( u : A → B)
  ( b : B)
  : U
  := Σ (a : A) , hom B b (u a)

#def comma-under-proj
  ( A B : U)
  ( u : A → B)
  ( b : B)
  : comma-under A B u b → A
  := \ (a , _) → a

#def is-segal-comma-under
  ( extext : ExtExt)
  ( A B : U)
  ( is-segal-A : is-segal A)
  ( is-segal-B : is-segal B)
  ( u : A → B)
  ( b : B)
  : is-segal (comma-under A B u b)
  :=
    is-segal-total-type-covariant-family-is-segal-base extext A
      ( \ a → hom B b (u a))
      ( is-covariant-substitution-is-covariant B A (hom B b)
        ( is-covariant-representable-is-segal B is-segal-B b) u)
      ( is-segal-A)

#section pointwise-right-kan

#variables A B C : U
#variable u : A → B
#variable funext : FunExt
#variable is-segal-B : is-segal B
#variable is-segal-C : is-segal C

#def right-kan-comma-diagram
  ( F : A → C)
  ( b : B)
  : comma-under A B u b → C
  := \ p → F (comma-under-proj A B u b p)

#variable limits : (F : A → C) → (b : B) → limit (comma-under A B u b) C (right-kan-comma-diagram F b)

#def right-kan-precompose uses (u)
  : (B → C) → A → C
  := \ G a → G (u a)

#def pointwise-right-kan uses (u limits)
  : (A → C) → B → C
  := \ F b → first (first (limits F b))

#def right-kan-representing-cone uses (u funext is-segal-C limits)
  ( F : A → C)
  ( b : B)
  : representing-element-family-cone (comma-under A B u b) C
      (right-kan-comma-diagram F b)
  :=
    representing-element-family-cone-limit funext (comma-under A B u b) C
      is-segal-C (right-kan-comma-diagram F b) (limits F b)
```

## Transposition

A transformation into the right Kan extension corresponds, through the
limit equivalences, to a family of cones. Reading their legs and reordering
the variables gives a family indexed by \(a:A\), \(b:B\), and
\(s:b\to u(a)\). Contravariant Yoneda identifies this family with the
components of a transformation along \(u\).

```rzk
#def equiv-right-kan-cone-legs uses (u)
  ( F : A → C)
  ( G : B → C)
  : Equiv
      ( (b : B) → (p : comma-under A B u b) →
        hom C (G b) (right-kan-comma-diagram F b p))
      ( (a : A) → (b : B) → hom B b (u a) → hom C (G b) (F a))
  :=
    ( \ legs a b s → legs b (a , s)
    , ( ( \ legs b (a , s) → legs a b s , \ _ → refl)
      , ( \ legs b (a , s) → legs a b s , \ _ → refl)))

#def equiv-right-kan-hom-to-cone-legs uses (u funext is-segal-C limits)
  ( F : A → C)
  ( G : B → C)
  : Equiv
      ( hom (B → C) G (pointwise-right-kan F))
      ( (a : A) → (b : B) → hom B b (u a) → hom C (G b) (F a))
  :=
    let component-arrows : U := (b : B) → hom C (G b) (pointwise-right-kan F b) in
    let cones : U :=
      (b : B) → family-cone (comma-under A B u b) C (right-kan-comma-diagram F b) (G b) in
    let legs : U :=
      (b : B) → (p : comma-under A B u b) → hom C (G b) (right-kan-comma-diagram F b p) in
    equiv-quadruple-comp
      ( hom (B → C) G (pointwise-right-kan F))
      ( component-arrows)
      ( cones)
      ( legs)
      ( (a : A) → (b : B) → hom B b (u a) → hom C (G b) (F a))
      ( equiv-components-nat-trans B (\ _ → C) G (pointwise-right-kan F))
      ( equiv-function-equiv-family funext B
        ( \ b → hom C (G b) (pointwise-right-kan F b))
        ( \ b → family-cone (comma-under A B u b) C (right-kan-comma-diagram F b) (G b))
        ( \ b → second (right-kan-representing-cone F b) (G b)))
      ( equiv-function-equiv-family funext B
        ( \ b → family-cone (comma-under A B u b) C (right-kan-comma-diagram F b) (G b))
        ( \ b → (p : comma-under A B u b) → hom C (G b) (right-kan-comma-diagram F b p))
        ( \ b → equiv-components-nat-trans (comma-under A B u b) (\ _ → C)
          ( constant (comma-under A B u b) C (G b)) (right-kan-comma-diagram F b)))
      ( equiv-right-kan-cone-legs F G)

#def right-kan-contravariant-hom-family uses (is-segal-C)
  ( G : B → C)
  ( c : C)
  : is-contravariant B (\ b → hom C (G b) c)
  :=
    is-contravariant-substitution-is-contravariant C B
      ( \ x → hom C x c)
      ( is-contravariant-representable-is-segal C is-segal-C c)
      ( G)

#def equiv-right-kan-hom-to-restriction uses (u funext is-segal-B is-segal-C limits)
  ( F : A → C)
  ( G : B → C)
  : Equiv
      ( hom (B → C) G (pointwise-right-kan F))
      ( hom (A → C) (right-kan-precompose G) F)
  :=
    let legs : U := (a : A) → (b : B) → hom B b (u a) → hom C (G b) (F a) in
    let restricted-components : U := (a : A) → hom C (G (u a)) (F a) in
    equiv-triple-comp
      (hom (B → C) G (pointwise-right-kan F))
      (legs)
      (restricted-components)
      (hom (A → C) (right-kan-precompose G) F)
      (equiv-right-kan-hom-to-cone-legs F G)
      ( equiv-function-equiv-family funext A
        ( \ a → (b : B) → hom B b (u a) → hom C (G b) (F a))
        ( \ a → hom C (G (u a)) (F a))
        ( \ a →
          ( contra-evid B (u a) (\ b → hom C (G b) (F a))
          , contra-yoneda-lemma funext B is-segal-B (u a)
            ( \ b → hom C (G b) (F a))
            ( right-kan-contravariant-hom-family G (F a)))))
      ( inv-equiv (hom (A → C) (right-kan-precompose G) F) restricted-components
        (equiv-components-nat-trans A (\ _ → C) (right-kan-precompose G) F))

#def is-transposing-adj-pointwise-right-kan uses (u funext is-segal-B is-segal-C limits)
  : is-transposing-adj (B → C) (A → C) right-kan-precompose pointwise-right-kan
  :=
    \ G F → inv-equiv
      ( hom (B → C) G (pointwise-right-kan F))
      ( hom (A → C) (right-kan-precompose G) F)
      ( equiv-right-kan-hom-to-restriction F G)
```

## Pointwise cones and the counit

Contravariant Yoneda identifies the image of the identity under the cone
representation with the given limiting cone. This lets the construction
reuse the given finality proof. Evaluation at the identity of \(u(a)\)
defines the counit, and contravariant Yoneda recovers every other leg by
composition. Applied again in the functor type, it identifies transposition
with composition by that counit.

```rzk
#def right-kan-pointwise-limit uses (u funext is-segal-C limits)
  ( F : A → C)
  ( b : B)
  : limit (comma-under A B u b) C (right-kan-comma-diagram F b)
  :=
    let K : U := comma-under A B u b in
    let diagram : K → C := right-kan-comma-diagram F b in
    let chosen : limit K C diagram := limits F b in
    let apex : C := pointwise-right-kan F b in
    let replacement-leg : family-cone K C diagram apex :=
      first (second (right-kan-representing-cone F b) apex) (id-hom C apex) in
    let replacement : cone K C diagram := (apex , replacement-leg) in
    let same-leg : replacement-leg = second (first chosen) :=
      contra-evid-yon C is-segal-C apex (family-cone K C diagram)
        ( is-contravariant-family-cone-is-segal funext K C is-segal-C diagram)
        ( second (first chosen)) in
    ( replacement
    , transport-rev (cone K C diagram) (is-final (cone K C diagram))
      ( replacement) (first chosen)
      ( ap (family-cone K C diagram apex) (cone K C diagram)
        ( replacement-leg) (second (first chosen)) (\ leg → (apex , leg)) same-leg)
      ( second chosen))

#def right-kan-limit-leg uses (u funext is-segal-C limits)
  ( F : A → C)
  ( a : A)
  ( b : B)
  ( s : hom B b (u a))
  : hom C (pointwise-right-kan F b) (F a)
  := \ t → second (first (right-kan-pointwise-limit F b)) t (a , s)

#def right-kan-counit uses (u funext is-segal-C limits)
  ( F : A → C)
  : hom (A → C) (right-kan-precompose (pointwise-right-kan F)) F
  := \ t a → right-kan-limit-leg F a (u a) (id-hom B (u a)) t

#def right-kan-counit-natural-transformation uses (B u funext is-segal-C limits)
  : hom ((A → C) → (A → C))
      (\ F → right-kan-precompose (pointwise-right-kan F)) (\ F → F)
  := \ t F → right-kan-counit F t

#def right-kan-counit-is-transpose-of-identity uses (u funext is-segal-B is-segal-C limits)
  ( F : A → C)
  : first (equiv-right-kan-hom-to-restriction F (pointwise-right-kan F))
      (id-hom (B → C) (pointwise-right-kan F))
    = right-kan-counit F
  := refl

#def right-kan-limit-leg-is-counit-composition uses (u funext is-segal-B is-segal-C limits)
  ( F : A → C)
  ( a : A)
  ( b : B)
  ( s : hom B b (u a))
  : comp-is-segal C is-segal-C (pointwise-right-kan F b) (pointwise-right-kan F (u a)) (F a)
      ( ap-hom B C (pointwise-right-kan F) b (u a) s)
      ( \ t → right-kan-counit F t a)
    = right-kan-limit-leg F a b s
  :=
    contra-yon-evid-twice-pointwise
      B is-segal-B (u a)
      ( \ b' → hom C (pointwise-right-kan F b') (F a))
      ( right-kan-contravariant-hom-family (pointwise-right-kan F) (F a))
      ( right-kan-limit-leg F a) b s

#def right-kan-compose-with-counit uses (u funext is-segal-C limits)
  ( F : A → C)
  ( G : B → C)
  ( η : hom (B → C) G (pointwise-right-kan F))
  : hom (A → C) (right-kan-precompose G) F
  :=
    comp-is-segal (A → C) (is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C))
      ( right-kan-precompose G) (right-kan-precompose (pointwise-right-kan F)) F
      ( ap-hom (B → C) (A → C) right-kan-precompose G (pointwise-right-kan F) η)
      ( right-kan-counit F)

#def right-kan-transposition-is-counit-composition uses (u funext is-segal-B is-segal-C limits)
  ( F : A → C)
  ( G : B → C)
  ( η : hom (B → C) G (pointwise-right-kan F))
  : right-kan-compose-with-counit F G η
    = first (equiv-right-kan-hom-to-restriction F G) η
  :=
    let segal-functors-to-C : is-segal (A → C) :=
      is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C) in
    contra-yon-evid-twice-pointwise
      (B → C)
      (is-segal-function-type funext B (\ _ → C) (\ _ → is-segal-C))
      (pointwise-right-kan F)
      ( \ H → hom (A → C) (right-kan-precompose H) F)
      ( is-contravariant-substitution-is-contravariant (A → C) (B → C)
        ( \ K → hom (A → C) K F)
        ( is-contravariant-representable-is-segal (A → C) segal-functors-to-C F)
        ( right-kan-precompose))
      ( \ H → first (equiv-right-kan-hom-to-restriction F H))
      ( G) (η)

#def is-equiv-right-kan-compose-with-counit uses (u funext is-segal-B is-segal-C limits)
  ( F : A → C)
  ( G : B → C)
  : is-equiv
      ( hom (B → C) G (pointwise-right-kan F))
      ( hom (A → C) (right-kan-precompose G) F)
      ( right-kan-compose-with-counit F G)
  :=
    is-equiv-homotopy
      ( hom (B → C) G (pointwise-right-kan F))
      ( hom (A → C) (right-kan-precompose G) F)
      ( right-kan-compose-with-counit F G)
      ( first (equiv-right-kan-hom-to-restriction F G))
      ( right-kan-transposition-is-counit-composition F G)
      ( second (equiv-right-kan-hom-to-restriction F G))

#end pointwise-right-kan
```
