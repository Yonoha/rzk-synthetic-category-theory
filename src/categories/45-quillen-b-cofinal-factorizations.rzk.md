# Cofinal factorizations in Quillen B base change

A right-fibration base change extends to a factorization through
that right fibration when the two comparison maps on the left
are final. Indeed, their units compose with the two reflections
already constructed for the right-fibration square. The same
square of discrete reflections thus works for the original
factorization. For left fibrations use initial comparison maps.

This is the factorization step in the smooth and proper cases of
[Cisinski–Cnossen–Walde, Theorem 13.4.5](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/descent-and-quillen-s-theorem-b/index.html).
Here the right or left fibration presentation and the two
cofinal comparison maps are supplied explicitly.

```rzk
#lang rzk-1

#def quillen-B-base-change-through-right-factorization
  ( funext : FunExt)
  ( A B A' B' C D : U)
  ( u : A → B)
  ( u' : A' → B')
  ( R : B → U)
  ( variance : is-contravariant B R)
  ( seg-Bp : is-segal (total-type B R))
  ( i : A' → total-type A (\ a → R (u a)))
  ( j : B' → total-type B R)
  ( compare : (a' : A') → (u (first (i a')) , second (i a'))
    =_{total-type B R} j (u' a'))
  ( final-i : is-final-functor A' (total-type A (\ a → R (u a))) i)
  ( final-j : is-final-functor B' (total-type B R) j)
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( reflect-Bp : is-discrete-reflection (total-type B R) D eta')
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-over A B u b) (Q (eta b)) (rho b))
  : Σ (eta-A' : A' → total-type D (\ d → Q (g d))) ,
      product
        (is-discrete-reflection A' (total-type D (\ d → Q (g d))) eta-A')
        (product (is-discrete-reflection B' D (\ b' → eta' (j b')))
          (product
            ((a' : A') → first (eta-A' a') = eta' (j (u' a')))
            (is-homotopy-cartesian D (\ d → Q (g d)) C Q g (\ _ x → x))))
  :=
    let Ap : U := total-type A (\ a → R (u a)) in
    let Bp : U := total-type B R in
    let E : U := total-type D (\ d → Q (g d)) in
    let (r , (reflect-Ap , (commute , cartesian))) :=
      quillen-B-base-change-right-fibration funext A B C D u R variance seg-Bp
        eta eta' reflect-Bp g h Q disc-Q rho reflect-slice in
    ( \ a' → r (i a')
    , ( is-discrete-reflection-after-final-functor A' Ap E i r final-i reflect-Ap
      , ( is-discrete-reflection-after-final-functor B' Bp D j eta' final-j reflect-Bp
        , ( \ a' →
            let b : Bp := (u (first (i a')) , second (i a')) in
            concat D (first (r (i a'))) (eta' b) (eta' (j (u' a')))
              (ap (Ap → D) D (\ a → first (r a)) (\ (a , x) → eta' (u a , x)) (\ k → k (i a')) commute)
              (ap Bp D b (j (u' a')) eta' (compare a'))
          , cartesian))))

#def dual-quillen-B-base-change-through-left-factorization
  ( funext : FunExt)
  ( A B A' B' C D : U)
  ( u : A → B)
  ( u' : A' → B')
  ( R : B → U)
  ( variance : is-covariant B R)
  ( seg-Bp : is-segal (total-type B R))
  ( i : A' → total-type A (\ a → R (u a)))
  ( j : B' → total-type B R)
  ( compare : (a' : A') → (u (first (i a')) , second (i a'))
    =_{total-type B R} j (u' a'))
  ( initial-i : is-initial-functor A' (total-type A (\ a → R (u a))) i)
  ( initial-j : is-initial-functor B' (total-type B R) j)
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( reflect-Bp : is-discrete-reflection (total-type B R) D eta')
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-under A B u b) (Q (eta b)) (rho b))
  : Σ (eta-A' : A' → total-type D (\ d → Q (g d))) ,
      product
        (is-discrete-reflection A' (total-type D (\ d → Q (g d))) eta-A')
        (product (is-discrete-reflection B' D (\ b' → eta' (j b')))
          (product
            ((a' : A') → first (eta-A' a') = eta' (j (u' a')))
            (is-homotopy-cartesian D (\ d → Q (g d)) C Q g (\ _ x → x))))
  :=
    let Ap : U := total-type A (\ a → R (u a)) in
    let Bp : U := total-type B R in
    let E : U := total-type D (\ d → Q (g d)) in
    let (r , (reflect-Ap , (commute , cartesian))) :=
      dual-quillen-B-base-change-left-fibration funext A B C D u R variance seg-Bp
        eta eta' reflect-Bp g h Q disc-Q rho reflect-slice in
    ( \ a' → r (i a')
    , ( is-discrete-reflection-after-initial-functor A' Ap E i r initial-i reflect-Ap
      , ( is-discrete-reflection-after-initial-functor B' Bp D j eta' initial-j reflect-Bp
        , ( \ a' →
            let b : Bp := (u (first (i a')) , second (i a')) in
            concat D (first (r (i a'))) (eta' b) (eta' (j (u' a')))
              (ap (Ap → D) D (\ a → first (r a)) (\ (a , x) → eta' (u a , x)) (\ k → k (i a')) commute)
              (ap Bp D b (j (u' a')) eta' (compare a'))
          , cartesian))))

```
