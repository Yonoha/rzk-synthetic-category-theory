# Quillen B under a right or left fibration

In a pullback along a right fibration, the comparison from the
relative slice of the pulled-back functor to the original relative
slice has contractible fibers. Once the comma object and the arrow
in the base are fixed, the remaining data are a source and a
dependent arrow to the specified target in the right fibration.
The dual comparison uses a left fibration and relative coslices.

The coherent reflected comma family thus pulls back along the map
of reflected bases. Both completed total types are projections of
that common family, and their comparison square is homotopy
cartesian. The completed base map can be any map commuting with the
reflection units by a specified homotopy.

```rzk
#lang rzk-1

#def is-discrete-reflection-precompose-equiv
  ( funext : FunExt)
  ( A B C : U)
  ( e : Equiv A B)
  ( eta : B → C)
  ( reflection : is-discrete-reflection B C eta)
  : is-discrete-reflection A C (\ a → eta (first e a))
  :=
    ( first reflection
    , \ S disc-S → is-equiv-comp (C → S) (B → S) (A → S)
      (\ f b → f (eta b)) (second reflection S disc-S)
      (\ f a → f (first e a)) (is-equiv-precompose-with-equivalence funext A B S e))

#def is-discrete-reflection-postcompose-transport
  ( funext : FunExt)
  ( A B : U)
  ( P : B → U)
  ( x y : B)
  ( p : x = y)
  ( f : A → P x)
  ( reflection : is-discrete-reflection A (P x) f)
  : is-discrete-reflection A (P y) (\ a → transport B P x y p (f a))
  :=
    ind-path B x (\ y' p' → is-discrete-reflection A (P y') (\ a → transport B P x y' p' (f a)))
      reflection y p

#def equiv-comma-over-pullback-along-right-fibration
  ( A B : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-contravariant B R)
  ( b : B)
  ( y : R b)
  : Equiv
      (comma-over (total-type A (\ a → R (u a))) (total-type B R)
        (\ (a , x) → (u a , x)) (b , y))
      (comma-over A B u b)
  :=
    let Ap : U := total-type A (\ a → R (u a)) in
    let Bp : U := total-type B R in
    let up : Ap → Bp := \ (a , x) → (u a , x) in
    let source : U := comma-over Ap Bp up (b , y) in
    let target : U := comma-over A B u b in
    let fiber : target → U := \ (a , h) → Σ (x : R (u a)) , dhom B (u a) b h R x y in
    let split : source → total-type target fiber :=
      \ ((a , x) , h) → ((a , \ t → first (h t)) , (x , \ t → second (h t))) in
    let join : total-type target fiber → source :=
      \ ((a , h) , (x , H)) → ((a , x) , \ t → (h t , H t)) in
    equiv-comp source (total-type target fiber) target
      (split , ((join , \ _ → refl) , (join , \ _ → refl)))
      (equiv-total-type-is-contr-fiber target fiber (\ (a , h) → variance (u a) b h y))

#def quillen-B-reindexed-comma-reflection-right
  ( funext : FunExt)
  ( A B C D : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-contravariant B R)
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( b' : total-type B R)
  : comma-over (total-type A (\ a → R (u a))) (total-type B R)
      (\ (a , x) → (u a , x)) b' → Q (g (eta' b'))
  :=
    let (b , y) := b' in
    let e := equiv-comma-over-pullback-along-right-fibration A B u R variance b y in
    \ x → transport C Q (eta b) (g (eta' b')) (h b') (rho b (first e x))

#def is-discrete-reflection-quillen-B-reindexed-comma-right
  ( funext : FunExt)
  ( A B C D : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-contravariant B R)
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-over A B u b) (Q (eta b)) (rho b))
  ( b' : total-type B R)
  : is-discrete-reflection
      (comma-over (total-type A (\ a → R (u a))) (total-type B R)
        (\ (a , x) → (u a , x)) b')
      (Q (g (eta' b')))
      (quillen-B-reindexed-comma-reflection-right funext A B C D u R variance eta eta' g h Q rho b')
  :=
    let (b , y) := b' in
    let source : U := comma-over (total-type A (\ a → R (u a))) (total-type B R)
      (\ (a , x) → (u a , x)) b' in
    let target : U := comma-over A B u b in
    let e : Equiv source target := equiv-comma-over-pullback-along-right-fibration A B u R variance b y in
    is-discrete-reflection-postcompose-transport funext source C Q (eta b) (g (eta' b')) (h b')
      (\ x → rho b (first e x))
      (is-discrete-reflection-precompose-equiv funext source target (Q (eta b)) e (rho b) (reflect-slice b))

#def quillen-B-base-change-right-fibration
  ( funext : FunExt)
  ( A B C D : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-contravariant B R)
  ( seg-Bp : is-segal (total-type B R))
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( reflect-Bp : is-discrete-reflection (total-type B R) D eta')
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-over A B u b) (Q (eta b)) (rho b))
  : Σ (eta-Ap : total-type A (\ a → R (u a)) → total-type D (\ d → Q (g d))) ,
      product
        (is-discrete-reflection (total-type A (\ a → R (u a))) (total-type D (\ d → Q (g d))) eta-Ap)
        (product
          ((\ a' → first (eta-Ap a')) =_{total-type A (\ a → R (u a)) → D} (\ (a , x) → eta' (u a , x)))
          (is-homotopy-cartesian D (\ d → Q (g d)) C Q g (\ _ x → x)))
  :=
    let Ap : U := total-type A (\ a → R (u a)) in
    let Bp : U := total-type B R in
    let up : Ap → Bp := \ (a , x) → (u a , x) in
    let rp := quillen-B-reindexed-comma-reflection-right funext A B C D u R variance eta eta' g h Q rho in
    ( quillen-B-reflection-unit Ap Bp D up eta' (\ d → Q (g d)) rp
    , ( quillen-B-total-reflection funext Ap Bp D seg-Bp up eta' reflect-Bp (\ d → Q (g d))
          (\ d → disc-Q (g d)) rp
          (is-discrete-reflection-quillen-B-reindexed-comma-right funext A B C D u R variance eta eta' g h Q rho reflect-slice)
      , (refl , \ d → is-equiv-identity (Q (g d)))))

#def equiv-comma-under-pullback-along-left-fibration
  ( A B : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-covariant B R)
  ( b : B)
  ( y : R b)
  : Equiv
      (comma-under (total-type A (\ a → R (u a))) (total-type B R)
        (\ (a , x) → (u a , x)) (b , y))
      (comma-under A B u b)
  :=
    let Ap : U := total-type A (\ a → R (u a)) in
    let Bp : U := total-type B R in
    let up : Ap → Bp := \ (a , x) → (u a , x) in
    let source : U := comma-under Ap Bp up (b , y) in
    let target : U := comma-under A B u b in
    let fiber : target → U := \ (a , h) → Σ (x : R (u a)) , dhom B b (u a) h R y x in
    let split : source → total-type target fiber :=
      \ ((a , x) , h) → ((a , \ t → first (h t)) , (x , \ t → second (h t))) in
    let join : total-type target fiber → source :=
      \ ((a , h) , (x , H)) → ((a , x) , \ t → (h t , H t)) in
    equiv-comp source (total-type target fiber) target
      (split , ((join , \ _ → refl) , (join , \ _ → refl)))
      (equiv-total-type-is-contr-fiber target fiber (\ (a , h) → variance b (u a) h y))

#def dual-quillen-B-reindexed-comma-reflection-left
  ( funext : FunExt)
  ( A B C D : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-covariant B R)
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  ( b' : total-type B R)
  : comma-under (total-type A (\ a → R (u a))) (total-type B R)
      (\ (a , x) → (u a , x)) b' → Q (g (eta' b'))
  :=
    let (b , y) := b' in
    let e := equiv-comma-under-pullback-along-left-fibration A B u R variance b y in
    \ x → transport C Q (eta b) (g (eta' b')) (h b') (rho b (first e x))

#def is-discrete-reflection-dual-quillen-B-reindexed-comma-left
  ( funext : FunExt)
  ( A B C D : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-covariant B R)
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-under A B u b) (Q (eta b)) (rho b))
  ( b' : total-type B R)
  : is-discrete-reflection
      (comma-under (total-type A (\ a → R (u a))) (total-type B R)
        (\ (a , x) → (u a , x)) b')
      (Q (g (eta' b')))
      (dual-quillen-B-reindexed-comma-reflection-left funext A B C D u R variance eta eta' g h Q rho b')
  :=
    let (b , y) := b' in
    let source : U := comma-under (total-type A (\ a → R (u a))) (total-type B R)
      (\ (a , x) → (u a , x)) b' in
    let target : U := comma-under A B u b in
    let e : Equiv source target := equiv-comma-under-pullback-along-left-fibration A B u R variance b y in
    is-discrete-reflection-postcompose-transport funext source C Q (eta b) (g (eta' b')) (h b')
      (\ x → rho b (first e x))
      (is-discrete-reflection-precompose-equiv funext source target (Q (eta b)) e (rho b) (reflect-slice b))

#def dual-quillen-B-base-change-left-fibration
  ( funext : FunExt)
  ( A B C D : U)
  ( u : A → B)
  ( R : B → U)
  ( variance : is-covariant B R)
  ( seg-Bp : is-segal (total-type B R))
  ( eta : B → C)
  ( eta' : total-type B R → D)
  ( reflect-Bp : is-discrete-reflection (total-type B R) D eta')
  ( g : D → C)
  ( h : (b' : total-type B R) → eta (first b') = g (eta' b'))
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-under A B u b) (Q (eta b)) (rho b))
  : Σ (eta-Ap : total-type A (\ a → R (u a)) → total-type D (\ d → Q (g d))) ,
      product
        (is-discrete-reflection (total-type A (\ a → R (u a))) (total-type D (\ d → Q (g d))) eta-Ap)
        (product
          ((\ a' → first (eta-Ap a')) =_{total-type A (\ a → R (u a)) → D} (\ (a , x) → eta' (u a , x)))
          (is-homotopy-cartesian D (\ d → Q (g d)) C Q g (\ _ x → x)))
  :=
    let Ap : U := total-type A (\ a → R (u a)) in
    let Bp : U := total-type B R in
    let up : Ap → Bp := \ (a , x) → (u a , x) in
    let rp := dual-quillen-B-reindexed-comma-reflection-left funext A B C D u R variance eta eta' g h Q rho in
    ( dual-quillen-B-reflection-unit Ap Bp D up eta' (\ d → Q (g d)) rp
    , ( dual-quillen-B-total-reflection funext Ap Bp D seg-Bp up eta' reflect-Bp (\ d → Q (g d))
          (\ d → disc-Q (g d)) rp
          (is-discrete-reflection-dual-quillen-B-reindexed-comma-left funext A B C D u R variance eta eta' g h Q rho reflect-slice)
      , (refl , \ d → is-equiv-identity (Q (g d)))))

```
