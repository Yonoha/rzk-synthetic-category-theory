# Discrete reflection over a discrete base

A given discrete reflection over a discrete base restricts to a
discrete reflection on each fiber. The proof applies the
restriction theorem for discrete families of function types.
Products of reflections and the dependent-sum formula then give
preservation of pullbacks over that base. This is the discrete
reflection result used in
[Sattler–Wärn, Corollary 2.1](https://arxiv.org/pdf/2603.28688#page=9).

```rzk
#lang rzk-1

#def is-discrete-reflection-postcompose-equiv
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B C : U)
  ( eta : A → B)
  ( reflection : is-discrete-reflection A B eta)
  ( e : Equiv B C)
  : is-discrete-reflection A C (\ a → first e (eta a))
  :=
    ( equiv-preserve-discreteness extext C B (inv-equiv B C e) (first reflection)
    , \ S disc-S →
      is-equiv-comp (C → S) (B → S) (A → S)
        (\ f b → f (first e b)) (is-equiv-precompose-with-equivalence funext B C S e)
        (\ f a → f (eta a)) (second reflection S disc-S))

#def is-discrete-reflection-on-fiber-over-discrete-base
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A A' B : U)
  ( disc-B : is-discrete B)
  ( eta : A → A')
  ( reflection : is-discrete-reflection A A' eta)
  ( p : A' → B)
  ( b : B)
  : is-discrete-reflection
      (fib A B (\ a → p (eta a)) b) (fib A' B p b)
      (\ (a , q) → (eta a , q))
  :=
    let F := fib A B (\ a → p (eta a)) b in
    let F' := fib A' B p b in
    ( is-discrete-homotopy-fiber-of-discrete-types extext A' B (first reflection) disc-B p b
    , \ S disc-S →
      let P : A' → U := \ a → (p a = b) → S in
      let X := (a : A') → P a in
      let Y := (a : A) → P (eta a) in
      let split' := equiv-dependent-curry A' (\ a → p a = b) (\ _ _ → S) in
      let split := equiv-dependent-curry A (\ a → p (eta a) = b) (\ _ _ → S) in
      is-equiv-triple-comp (F' → S) X Y (F → S)
        (first split') (second split')
        (restrict-sections A A' eta P)
        (is-equiv-restrict-discrete-family A A' eta reflection P
          (\ a → is-discrete-function-type funext (p a = b) (\ _ → S) (\ _ → disc-S)))
        (first (inv-equiv (F → S) Y split)) (second (inv-equiv (F → S) Y split)))

#def is-discrete-reflection-product-of-reflections
  ( funext : FunExt)
  ( A A' C C' : U)
  ( eta : A → A')
  ( nu : C → C')
  ( reflect-A : is-discrete-reflection A A' eta)
  ( reflect-C : is-discrete-reflection C C' nu)
  : is-discrete-reflection (product A C) (product A' C') (\ (a , c) → (eta a , nu c))
  :=
    is-discrete-reflection-total-type funext A A' eta reflect-A
      (\ _ → C) (\ _ → C') (\ _ → nu) (\ _ → reflect-C) (\ _ → first reflect-C)

#def is-discrete-reflection-pullback-over-discrete-base
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A C A' C' B : U)
  ( disc-B : is-discrete B)
  ( eta : A → A')
  ( nu : C → C')
  ( reflect-A : is-discrete-reflection A A' eta)
  ( reflect-C : is-discrete-reflection C C' nu)
  ( p : A' → B)
  ( q : C' → B)
  : is-discrete-reflection
      (relative-product B A (\ a → p (eta a)) C (\ c → q (nu c)))
      (relative-product B A' p C' q)
      (\ ((a , c) , h) → ((eta a , nu c) , h))
  :=
    let p0 : A → B := \ a → p (eta a) in
    let q0 : C → B := \ c → q (nu c) in
    let S := relative-product B A p0 C q0 in
    let S' := relative-product B A' p C' q in
    let F := fiber-product B A p0 C q0 in
    let F' := fiber-product B A' p C' q in
    let P : B → U := \ b → product (fib A B p0 b) (fib C B q0 b) in
    let P' : B → U := \ b → product (fib A' B p b) (fib C' B q b) in
    let fiber-map : (b : B) → P b → P' b := \ _ ((a , h) , (c , k)) → ((eta a , h) , (nu c , k)) in
    let fiber-reflection : (b : B) → is-discrete-reflection (P b) (P' b) (fiber-map b) :=
      \ b → is-discrete-reflection-product-of-reflections funext
        (fib A B p0 b) (fib A' B p b) (fib C B q0 b) (fib C' B q b)
        (\ (a , h) → (eta a , h)) (\ (c , k) → (nu c , k))
        (is-discrete-reflection-on-fiber-over-discrete-base funext extext A A' B disc-B eta reflect-A p b)
        (is-discrete-reflection-on-fiber-over-discrete-base funext extext C C' B disc-B nu reflect-C q b) in
    let reflect-F := is-discrete-reflection-total-type funext B B (identity B)
      (is-discrete-reflection-identity B disc-B) P P' fiber-map fiber-reflection
      (\ b → first (fiber-reflection b)) in
    let source-model := equiv-relative-product-fiber-product B A p0 C q0 in
    let target-model := equiv-relative-product-fiber-product B A' p C' q in
    is-discrete-reflection-precompose-equiv funext S F S' (inv-equiv F S source-model)
      (\ z → first target-model (first z , fiber-map (first z) (second z)))
      (is-discrete-reflection-postcompose-equiv funext extext F F' S'
        (\ (b , z) → (b , fiber-map b z)) reflect-F target-model)

#def equiv-canonical-reflection-of-pullback-over-discrete-base
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A C A' C' B Z Z' : U)
  ( disc-B : is-discrete B)
  ( eta : A → A')
  ( nu : C → C')
  ( rho : Z → Z')
  ( reflect-A : is-discrete-reflection A A' eta)
  ( reflect-C : is-discrete-reflection C C' nu)
  ( reflect-Z : is-discrete-reflection Z Z' rho)
  ( p : A' → B)
  ( q : C' → B)
  ( e : Equiv Z (relative-product B A (\ a → p (eta a)) C (\ c → q (nu c))))
  : let S' := relative-product B A' p C' q in
    Σ (compare : Equiv Z' S') ,
      (z : Z) → first compare (rho z) =
        ((eta (first (first (first e z))) , nu (second (first (first e z)))) , second (first e z))
  :=
    let S := relative-product B A (\ a → p (eta a)) C (\ c → q (nu c)) in
    let S' := relative-product B A' p C' q in
    let m : S → S' := \ ((a , c) , h) → ((eta a , nu c) , h) in
    let reflect-pullback := is-discrete-reflection-pullback-over-discrete-base
      funext extext A C A' C' B disc-B eta nu reflect-A reflect-C p q in
    equiv-between-discrete-reflections funext Z Z' S' rho (\ z → m (first e z)) reflect-Z
      (is-discrete-reflection-precompose-equiv funext Z S S' e m reflect-pullback)
```
