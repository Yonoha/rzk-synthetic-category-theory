# Quillen B with a small classifier of reflected comma types

Given a small discrete classifier for the completed relative
slice family on $B$, the classifier extends along the reflection
unit of $B$. Pulling back the classifier's family supplies the
completed slices on the reflected base. The total type of that
family is a completion of $A$, and its projection computes the
homotopy fibers. The analogous construction uses relative
coslices. In both cases the functions from the original comma
types are proved to be reflections, so the displayed fiber
comparisons compute the groupoid completions.

The small classifier is part of the input. The monodromy lemmas
give the transition equivalences from this data. In the general
formulation of theorem B, the monodromy hypothesis is used to
obtain the local system without choosing such a small classifier.

```rzk
#lang rzk-1

#def quillen-B-with-small-classifier
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B C K : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  ( disc-K : is-discrete K)
  ( P : K → U)
  ( disc-P : (k : K) → is-discrete (P k))
  ( q : B → K)
  ( rho : (b : B) → comma-over A B u b → P (q b))
  ( reflect-comma : (b : B) → is-discrete-reflection (comma-over A B u b) (P (q b)) (rho b))
  : Σ (qbar : C → K) ,
      Σ (r : (b : B) → comma-over A B u b → P (qbar (eta b))) ,
        product
          (is-discrete-reflection A (total-type C (\ c → P (qbar c)))
            (quillen-B-reflection-unit A B C u eta (\ c → P (qbar c)) r))
          ((b : B) → Σ (comparison : Equiv (P (qbar (eta b)))
              (fib (total-type C (\ c → P (qbar c))) C (projection-total-type C (\ c → P (qbar c))) (eta b))) ,
            is-discrete-reflection (comma-over A B u b)
              (fib (total-type C (\ c → P (qbar c))) C (projection-total-type C (\ c → P (qbar c))) (eta b))
              (\ x → first comparison (r b x)))
  :=
    let (qbar , (r , reflect-r)) :=
      extend-small-discrete-classifier funext B C K eta reflect-B disc-K (comma-over A B u) P q rho reflect-comma in
    let Q : C → U := \ c → P (qbar c) in
    let disc-Q : (c : C) → is-discrete (Q c) := \ c → disc-P (qbar c) in
    let E : U := total-type C Q in
    ( qbar
    , ( r
      , ( quillen-B-total-reflection funext A B C seg-B u eta reflect-B Q disc-Q r reflect-r
        , \ b →
          let F : U := fib E C (projection-total-type C Q) (eta b) in
          let cmp := reflected-comma-to-homotopy-fiber B C eta Q b in
          ( cmp
          , ( is-discrete-total-type E (\ z → first z = eta b)
                (is-discrete-total-type C Q (first reflect-B) disc-Q)
                (\ z → is-discrete-id-path-is-discrete extext C (first reflect-B) (first z) (eta b))
            , \ S disc-S → is-equiv-comp (F → S) (Q (eta b) → S) (comma-over A B u b → S)
                (\ h z → h (first cmp z)) (is-equiv-precompose-with-equivalence funext (Q (eta b)) F S cmp)
                (\ h x → h (r b x)) (second (reflect-r b) S disc-S))))))

#def dual-quillen-B-with-small-classifier
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B C K : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  ( disc-K : is-discrete K)
  ( P : K → U)
  ( disc-P : (k : K) → is-discrete (P k))
  ( q : B → K)
  ( rho : (b : B) → comma-under A B u b → P (q b))
  ( reflect-comma : (b : B) → is-discrete-reflection (comma-under A B u b) (P (q b)) (rho b))
  : Σ (qbar : C → K) ,
      Σ (r : (b : B) → comma-under A B u b → P (qbar (eta b))) ,
        product
          (is-discrete-reflection A (total-type C (\ c → P (qbar c)))
            (dual-quillen-B-reflection-unit A B C u eta (\ c → P (qbar c)) r))
          ((b : B) → Σ (comparison : Equiv (P (qbar (eta b)))
              (fib (total-type C (\ c → P (qbar c))) C (projection-total-type C (\ c → P (qbar c))) (eta b))) ,
            is-discrete-reflection (comma-under A B u b)
              (fib (total-type C (\ c → P (qbar c))) C (projection-total-type C (\ c → P (qbar c))) (eta b))
              (\ x → first comparison (r b x)))
  :=
    let (qbar , (r , reflect-r)) :=
      extend-small-discrete-classifier funext B C K eta reflect-B disc-K (comma-under A B u) P q rho reflect-comma in
    let Q : C → U := \ c → P (qbar c) in
    let disc-Q : (c : C) → is-discrete (Q c) := \ c → disc-P (qbar c) in
    let E : U := total-type C Q in
    ( qbar
    , ( r
      , ( dual-quillen-B-total-reflection funext A B C seg-B u eta reflect-B Q disc-Q r reflect-r
        , \ b →
          let F : U := fib E C (projection-total-type C Q) (eta b) in
          let cmp := reflected-comma-to-homotopy-fiber B C eta Q b in
          ( cmp
          , ( is-discrete-total-type E (\ z → first z = eta b)
                (is-discrete-total-type C Q (first reflect-B) disc-Q)
                (\ z → is-discrete-id-path-is-discrete extext C (first reflect-B) (first z) (eta b))
            , \ S disc-S → is-equiv-comp (F → S) (Q (eta b) → S) (comma-under A B u b → S)
                (\ h z → h (first cmp z)) (is-equiv-precompose-with-equivalence funext (Q (eta b)) F S cmp)
                (\ h x → h (r b x)) (second (reflect-r b) S disc-S))))))

```
