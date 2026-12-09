# Composition of pointwise Kan extensions

For composable maps $u : A \to B$ and $v : B \to D$, restriction along
their composite is definitionally the composite of the restrictions.
Composing the transposition equivalences therefore makes the composite
of the right Kan extensions a right adjoint to restriction along
$v \circ u$. The composite of the left Kan extensions is a left adjoint
to the same restriction. The comparisons below identify these composites
with the pointwise constructions for $v \circ u$.

```rzk
#lang rzk-1

#section right-kan-composition

#variables A B D C : U
#variable u : A → B
#variable v : B → D
#variable funext : FunExt
#variables is-segal-B : is-segal B
#variables is-segal-D : is-segal D
#variables is-segal-C : is-segal C
#variable limits-u : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable limits-v : (G : B → C) → (d : D) →
  limit (comma-under B D v d) C (right-kan-comma-diagram B D C v G d)
#variable limits-vu : (F : A → C) → (d : D) →
  limit (comma-under A D (\ a → v (u a)) d) C
    (right-kan-comma-diagram A D C (\ a → v (u a)) F d)

#def composite-pointwise-right-kan uses (B u v limits-u limits-v)
  : (A → C) → D → C
  := \ F → pointwise-right-kan B D C v limits-v (pointwise-right-kan A B C u limits-u F)

#def is-transposing-adj-composite-pointwise-right-kan
  uses (B u v funext is-segal-B is-segal-D is-segal-C limits-u limits-v)
  : is-transposing-adj (D → C) (A → C)
      (right-kan-precompose A D C (\ a → v (u a))) composite-pointwise-right-kan
  :=
    is-transposing-adj-composite (D → C) (B → C) (A → C)
      (right-kan-precompose B D C v) (pointwise-right-kan B D C v limits-v)
      (right-kan-precompose A B C u) (pointwise-right-kan A B C u limits-u)
      (is-transposing-adj-pointwise-right-kan B D C v funext is-segal-D is-segal-C limits-v)
      (is-transposing-adj-pointwise-right-kan A B C u funext is-segal-B is-segal-C limits-u)

#def right-kan-composite-comparison
  uses (B u v funext is-segal-B is-segal-D is-segal-C limits-u limits-v limits-vu)
  : hom ((A → C) → D → C) composite-pointwise-right-kan
      (pointwise-right-kan A D C (\ a → v (u a)) limits-vu)
  :=
    right-adjoint-comparison (D → C) (A → C) (right-kan-precompose A D C (\ a → v (u a)))
      composite-pointwise-right-kan (pointwise-right-kan A D C (\ a → v (u a)) limits-vu)
      is-transposing-adj-composite-pointwise-right-kan
      (is-transposing-adj-pointwise-right-kan A D C (\ a → v (u a)) funext is-segal-D is-segal-C limits-vu)

#def is-iso-right-kan-composite-comparison
  uses (B u v funext is-segal-B is-segal-D is-segal-C limits-u limits-v limits-vu)
  : is-iso-arrow ((A → C) → D → C)
      ( is-segal-function-type funext (A → C) (\ _ → D → C)
        (\ _ → is-segal-function-type funext D (\ _ → C) (\ _ → is-segal-C)))
      composite-pointwise-right-kan
      (pointwise-right-kan A D C (\ a → v (u a)) limits-vu)
      right-kan-composite-comparison
  :=
    is-iso-right-adjoint-comparison funext (D → C) (A → C)
      (right-kan-precompose A D C (\ a → v (u a)))
      (is-segal-function-type funext D (\ _ → C) (\ _ → is-segal-C))
      composite-pointwise-right-kan (pointwise-right-kan A D C (\ a → v (u a)) limits-vu)
      is-transposing-adj-composite-pointwise-right-kan
      (is-transposing-adj-pointwise-right-kan A D C (\ a → v (u a)) funext is-segal-D is-segal-C limits-vu)

#end right-kan-composition

#section left-kan-composition

#variables A B D C : U
#variable u : A → B
#variable v : B → D
#variable funext : FunExt
#variables is-segal-B : is-segal B
#variables is-segal-D : is-segal D
#variables is-segal-C : is-segal C
#variable colimits-u : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)
#variable colimits-v : (G : B → C) → (d : D) →
  colimit (comma-over B D v d) C (left-kan-comma-diagram B D C v G d)
#variable colimits-vu : (F : A → C) → (d : D) →
  colimit (comma-over A D (\ a → v (u a)) d) C
    (left-kan-comma-diagram A D C (\ a → v (u a)) F d)

#def composite-pointwise-left-kan uses (B u v colimits-u colimits-v)
  : (A → C) → D → C
  := \ F → pointwise-left-kan B D C v colimits-v (pointwise-left-kan A B C u colimits-u F)

#def is-transposing-adj-composite-pointwise-left-kan
  uses (B u v funext is-segal-B is-segal-D is-segal-C colimits-u colimits-v)
  : is-transposing-adj (A → C) (D → C) composite-pointwise-left-kan
      (right-kan-precompose A D C (\ a → v (u a)))
  :=
    is-transposing-adj-composite (A → C) (B → C) (D → C)
      (pointwise-left-kan A B C u colimits-u) (right-kan-precompose A B C u)
      (pointwise-left-kan B D C v colimits-v) (right-kan-precompose B D C v)
      (is-transposing-adj-pointwise-left-kan A B C u funext is-segal-B is-segal-C colimits-u)
      (is-transposing-adj-pointwise-left-kan B D C v funext is-segal-D is-segal-C colimits-v)

#def left-kan-composite-comparison
  uses (B u v funext is-segal-B is-segal-D is-segal-C colimits-u colimits-v colimits-vu)
  : hom ((A → C) → D → C) composite-pointwise-left-kan
      (pointwise-left-kan A D C (\ a → v (u a)) colimits-vu)
  :=
    left-adjoint-comparison (A → C) (D → C) (right-kan-precompose A D C (\ a → v (u a)))
      composite-pointwise-left-kan (pointwise-left-kan A D C (\ a → v (u a)) colimits-vu)
      is-transposing-adj-composite-pointwise-left-kan
      (is-transposing-adj-pointwise-left-kan A D C (\ a → v (u a)) funext is-segal-D is-segal-C colimits-vu)

#def is-iso-left-kan-composite-comparison
  uses (B u v funext is-segal-B is-segal-D is-segal-C colimits-u colimits-v colimits-vu)
  : is-iso-arrow ((A → C) → D → C)
      ( is-segal-function-type funext (A → C) (\ _ → D → C)
        (\ _ → is-segal-function-type funext D (\ _ → C) (\ _ → is-segal-C)))
      composite-pointwise-left-kan
      (pointwise-left-kan A D C (\ a → v (u a)) colimits-vu)
      left-kan-composite-comparison
  :=
    is-iso-left-adjoint-comparison funext (A → C) (D → C)
      (right-kan-precompose A D C (\ a → v (u a)))
      (is-segal-function-type funext D (\ _ → C) (\ _ → is-segal-C))
      composite-pointwise-left-kan (pointwise-left-kan A D C (\ a → v (u a)) colimits-vu)
      is-transposing-adj-composite-pointwise-left-kan
      (is-transposing-adj-pointwise-left-kan A D C (\ a → v (u a)) funext is-segal-D is-segal-C colimits-vu)

#end left-kan-composition
```

## Kan extensions along the identity

Restriction along the identity of $A$ acts as the identity on the functor
type. Its identity adjunction compares with any chosen pointwise left or
right Kan extension along the identity.

```rzk
#section kan-along-identity

#variables A C : U
#variable funext : FunExt
#variable is-segal-A : is-segal A
#variable is-segal-C : is-segal C
#variable limits : (F : A → C) → (a : A) →
  limit (comma-under A A (identity A) a) C (right-kan-comma-diagram A A C (identity A) F a)
#variable colimits : (F : A → C) → (a : A) →
  colimit (comma-over A A (identity A) a) C (left-kan-comma-diagram A A C (identity A) F a)

#def right-kan-identity-comparison uses (funext is-segal-A is-segal-C limits)
  : hom ((A → C) → A → C) (identity (A → C)) (pointwise-right-kan A A C (identity A) limits)
  :=
    right-adjoint-comparison (A → C) (A → C) (identity (A → C))
      (identity (A → C)) (pointwise-right-kan A A C (identity A) limits)
      (is-transposing-adj-identity (A → C))
      (is-transposing-adj-pointwise-right-kan A A C (identity A) funext is-segal-A is-segal-C limits)

#def is-iso-right-kan-identity-comparison uses (funext is-segal-A is-segal-C limits)
  : is-iso-arrow ((A → C) → A → C)
      ( is-segal-function-type funext (A → C) (\ _ → A → C)
        (\ _ → is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C)))
      (identity (A → C)) (pointwise-right-kan A A C (identity A) limits) right-kan-identity-comparison
  :=
    is-iso-right-adjoint-comparison funext (A → C) (A → C) (identity (A → C))
      (is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C))
      (identity (A → C)) (pointwise-right-kan A A C (identity A) limits)
      (is-transposing-adj-identity (A → C))
      (is-transposing-adj-pointwise-right-kan A A C (identity A) funext is-segal-A is-segal-C limits)

#def left-kan-identity-comparison uses (funext is-segal-A is-segal-C colimits)
  : hom ((A → C) → A → C) (identity (A → C)) (pointwise-left-kan A A C (identity A) colimits)
  :=
    left-adjoint-comparison (A → C) (A → C) (identity (A → C))
      (identity (A → C)) (pointwise-left-kan A A C (identity A) colimits)
      (is-transposing-adj-identity (A → C))
      (is-transposing-adj-pointwise-left-kan A A C (identity A) funext is-segal-A is-segal-C colimits)

#def is-iso-left-kan-identity-comparison uses (funext is-segal-A is-segal-C colimits)
  : is-iso-arrow ((A → C) → A → C)
      ( is-segal-function-type funext (A → C) (\ _ → A → C)
        (\ _ → is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C)))
      (identity (A → C)) (pointwise-left-kan A A C (identity A) colimits) left-kan-identity-comparison
  :=
    is-iso-left-adjoint-comparison funext (A → C) (A → C) (identity (A → C))
      (is-segal-function-type funext A (\ _ → C) (\ _ → is-segal-C))
      (identity (A → C)) (pointwise-left-kan A A C (identity A) colimits)
      (is-transposing-adj-identity (A → C))
      (is-transposing-adj-pointwise-left-kan A A C (identity A) funext is-segal-A is-segal-C colimits)

#end kan-along-identity
```
