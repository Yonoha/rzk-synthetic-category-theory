# Discrete reflections of families

A discrete reflection represents maps from a type to all discrete
targets. The definition in the Quillen A module is used here with
specified reflection types and units.

Discrete types are closed under dependent sums over discrete bases.
Restriction along a reflection also induces an equivalence on
sections of any discrete family on its target. This follows by
applying the ordinary universal property to the base and to the
total type, and taking the fiber over the identity base map.

Consequently, if the fibers of a family over $B$ reflect into a
discrete family on the reflection of $B$, the induced map of total
types is itself a discrete reflection. The proof separates the
fiberwise extension of maps from extension along the base unit.

```rzk
#lang rzk-1

#def is-discrete-total-type
  ( B : U)
  ( P : B → U)
  ( disc-B : is-discrete B)
  ( disc-P : (b : B) → is-discrete (P b))
  : is-discrete (total-type B P)
  :=
    let E : U := total-type B P in
    let A : U := Δ¹ → B in
    let Q : A → U := \ a → (t : Δ¹) → P (a t) in
    let const : B → A := \ b _ → b in
    let split : (Δ¹ → E) → total-type A Q :=
      \ f → (\ t → first (f t) , \ t → second (f t)) in
    let join : total-type A Q → (Δ¹ → E) :=
      \ (b , p) t → (b t , p t) in
    let step : E → total-type B (\ b → Q (const b)) :=
      \ (b , p) → (b , \ _ → p) in
    let step-is-equiv : is-equiv E (total-type B (\ b → Q (const b))) step :=
      is-equiv-total-is-equiv-fiberwise B P (\ b → Q (const b)) (\ b p _ → p)
        (\ b → is-Δ¹-local-is-discrete (P b) (disc-P b)) in
    let rebase : Equiv (total-type B (\ b → Q (const b))) (total-type A Q) :=
      equiv-total-pullback-is-equiv B A const (is-Δ¹-local-is-discrete B disc-B) Q in
    is-discrete-is-Δ¹-local E
      (is-equiv-triple-comp E (total-type B (\ b → Q (const b))) (total-type A Q) (Δ¹ → E)
        step step-is-equiv (first rebase) (second rebase) join ((split , \ _ → refl) , (split , \ _ → refl)))

#def is-equiv-restrict-discrete-family
  ( A B : U)
  ( eta : A → B)
  ( reflection : is-discrete-reflection A B eta)
  ( P : B → U)
  ( disc-P : (b : B) → is-discrete (P b))
  : is-equiv ((b : B) → P b) ((a : A) → P (eta a)) (restrict-sections A B eta P)
  :=
    let E : U := total-type B P in
    let first-base : U := B → B in
    let second-base : U := A → B in
    let first-fiber : first-base → U := \ f → (b : B) → P (f b) in
    let second-fiber : second-base → U := \ f → (a : A) → P (f a) in
    let base-map : first-base → second-base := \ f a → f (eta a) in
    let first-total : U := total-type first-base first-fiber in
    let second-total : U := total-type second-base second-fiber in
    let first-split : Equiv (B → E) first-total := equiv-choice B (\ _ → B) (\ _ → P) in
    let second-split : Equiv (A → E) second-total := equiv-choice A (\ _ → B) (\ _ → P) in
    let total-equiv : is-equiv first-total second-total (\ (f , p) → (base-map f , \ a → p (eta a))) :=
      is-equiv-triple-comp first-total (B → E) (A → E) second-total
        (first (inv-equiv (B → E) first-total first-split)) (second (inv-equiv (B → E) first-total first-split))
        (\ h a → h (eta a)) (second reflection E (is-discrete-total-type B P (first reflection) disc-P))
        (first second-split) (second second-split) in
    is-homotopy-cartesian-is-horizontal-equiv first-base first-fiber second-base second-fiber
      base-map (\ _ s a → s (eta a)) (second reflection B (first reflection)) total-equiv (identity B)

#def is-discrete-reflection-total-type
  ( funext : FunExt)
  ( A B : U)
  ( eta : A → B)
  ( reflection : is-discrete-reflection A B eta)
  ( P : A → U)
  ( Q : B → U)
  ( fiber-map : (a : A) → P a → Q (eta a))
  ( fiber-reflection : (a : A) → is-discrete-reflection (P a) (Q (eta a)) (fiber-map a))
  ( disc-Q : (b : B) → is-discrete (Q b))
  : is-discrete-reflection (total-type A P) (total-type B Q) (\ (a , p) → (eta a , fiber-map a p))
  :=
    ( is-discrete-total-type B Q (first reflection) disc-Q
    , \ S disc-S →
      let E : U := total-type A P in
      let F : U := total-type B Q in
      let G : U := (b : B) → Q b → S in
      let H : U := (a : A) → Q (eta a) → S in
      let K : U := (a : A) → P a → S in
      let step : H → K := \ f a p → f a (fiber-map a p) in
      let first-restrict : Equiv G H :=
        ( restrict-sections A B eta (\ b → Q b → S)
        , is-equiv-restrict-discrete-family A B eta reflection (\ b → Q b → S)
          (\ b → is-discrete-function-type funext (Q b) (\ _ → S) (\ _ → disc-S))) in
      let second-restrict : Equiv H K :=
        ( step
        , second (equiv-function-equiv-family funext A (\ a → Q (eta a) → S) (\ a → P a → S)
          (\ a → (\ f p → f (fiber-map a p) , second (fiber-reflection a) S disc-S)))) in
      second (equiv-comp (F → S) G (E → S)
        (equiv-dependent-curry B Q (\ _ _ → S))
        (equiv-triple-comp G H K (E → S) first-restrict second-restrict
          (inv-equiv (E → S) K (equiv-dependent-curry A P (\ _ _ → S)))) ))

#def is-discrete-reflection-after-initial-functor
  ( A B C : U)
  ( f : A → B)
  ( eta : B → C)
  ( initial-f : is-initial-functor A B f)
  ( reflection : is-discrete-reflection B C eta)
  : is-discrete-reflection A C (\ a → eta (f a))
  :=
    ( first reflection
    , \ S disc-S →
      is-equiv-comp (C → S) (B → S) (A → S)
        (\ g b → g (eta b)) (second reflection S disc-S)
        (\ g a → g (f a)) (initial-f (\ _ → S) (is-covariant-constant-is-discrete B S disc-S)))

#def is-discrete-reflection-after-final-functor
  ( A B C : U)
  ( f : A → B)
  ( eta : B → C)
  ( final-f : is-final-functor A B f)
  ( reflection : is-discrete-reflection B C eta)
  : is-discrete-reflection A C (\ a → eta (f a))
  :=
    ( first reflection
    , \ S disc-S →
      is-equiv-comp (C → S) (B → S) (A → S)
        (\ g b → g (eta b)) (second reflection S disc-S)
        (\ g a → g (f a)) (final-f (\ _ → S) (is-contravariant-constant-is-discrete B S disc-S)))
```
