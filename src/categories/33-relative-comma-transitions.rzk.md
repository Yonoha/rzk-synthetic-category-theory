# Transitions of relative slices and coslices

Postcomposition along $v:b\to c$ takes the slice at $b$ to the
slice at $c$. Precomposition along the same arrow takes the
coslice at $c$ to the coslice at $b$. The composition triangle in
the base expands to a square. This supplies an actual dependent
arrow between the two objects of the comma family.

The transition functors satisfy the identity and composition
laws as paths of functions. They commute strictly with a change
of the source of $u$.

```rzk
#lang rzk-1

#def push-comma-over
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b c : B)
  ( v : hom B b c)
  : comma-over A B u b → comma-over A B u c
  := \ (a , h) → (a , comp-is-segal B seg-B (u a) b c h v)

#def push-comma-over-arrow
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b c : B)
  ( v : hom B b c)
  ( x : comma-over A B u b)
  : dhom B b c v (comma-over A B u)
      x (push-comma-over A B seg-B u b c v x)
  :=
    let (a , h) := x in
    let W : Δ² → B := witness-comp-is-segal B seg-B (u a) b c h v in
    \ t → (a , \ s → recOR (t ≤ s ↦ W (s , t), s ≤ t ↦ W (s , s)))

#def push-comma-over-identity
  ( funext : FunExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b : B)
  : push-comma-over A B seg-B u b b (id-hom B b) = identity (comma-over A B u b)
  :=
    let X : U := comma-over A B u b in
    eq-htpy funext X (\ _ → X) (push-comma-over A B seg-B u b b (id-hom B b)) (identity X)
      (\ (a , h) →
        ap (hom B (u a) b) X
          (comp-is-segal B seg-B (u a) b b h (id-hom B b)) h
          (\ j → (a , j))
          (comp-id-is-segal B seg-B (u a) b h))

#def push-comma-over-composition
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b c d : B)
  ( v : hom B b c)
  ( w : hom B c d)
  : (\ x → push-comma-over A B seg-B u c d w (push-comma-over A B seg-B u b c v x))
      =_{comma-over A B u b → comma-over A B u d} push-comma-over A B seg-B u b d (comp-is-segal B seg-B b c d v w)
  :=
    let X : U := comma-over A B u b in
    let Y : U := comma-over A B u d in
    eq-htpy funext X (\ _ → Y)
      (\ x → push-comma-over A B seg-B u c d w (push-comma-over A B seg-B u b c v x))
      (push-comma-over A B seg-B u b d (comp-is-segal B seg-B b c d v w))
      (\ (a , h) →
        ap (hom B (u a) d) Y
          (comp-is-segal B seg-B (u a) c d (comp-is-segal B seg-B (u a) b c h v) w)
          (comp-is-segal B seg-B (u a) b d h (comp-is-segal B seg-B b c d v w))
          (\ j → (a , j)) (associative-is-segal extext B seg-B (u a) b c d h v w))

#def push-comma-over-source-change
  ( A' A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( g : A' → A)
  ( b c : B)
  ( v : hom B b c)
  : (\ x →
      let (a' , h) := push-comma-over A' B seg-B (\ a' → u (g a')) b c v x in
      (g a' , h))
    =_{comma-over A' B (\ a' → u (g a')) b → comma-over A B u c}
      (\ (a' , h) → push-comma-over A B seg-B u b c v (g a' , h))
  := refl

#def pull-comma-under
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b c : B)
  ( v : hom B b c)
  : comma-under A B u c → comma-under A B u b
  := \ (a , h) → (a , comp-is-segal B seg-B b c (u a) v h)

#def pull-comma-under-arrow
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b c : B)
  ( v : hom B b c)
  ( x : comma-under A B u c)
  : dhom B b c v (comma-under A B u)
      (pull-comma-under A B seg-B u b c v x) x
  :=
    let (a , h) := x in
    let W : Δ² → B := witness-comp-is-segal B seg-B b c (u a) v h in
    \ t → (a , \ s → recOR (t ≤ s ↦ W (s , s), s ≤ t ↦ W (t , s)))

#def pull-comma-under-identity
  ( funext : FunExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b : B)
  : pull-comma-under A B seg-B u b b (id-hom B b) = identity (comma-under A B u b)
  :=
    let X : U := comma-under A B u b in
    eq-htpy funext X (\ _ → X) (pull-comma-under A B seg-B u b b (id-hom B b)) (identity X)
      (\ (a , h) →
        ap (hom B b (u a)) X
          (comp-is-segal B seg-B b b (u a) (id-hom B b) h) h
          (\ j → (a , j))
          (id-comp-is-segal B seg-B b (u a) h))

#def pull-comma-under-composition
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( b c d : B)
  ( v : hom B b c)
  ( w : hom B c d)
  : (\ x → pull-comma-under A B seg-B u b c v (pull-comma-under A B seg-B u c d w x))
      =_{comma-under A B u d → comma-under A B u b} pull-comma-under A B seg-B u b d (comp-is-segal B seg-B b c d v w)
  :=
    let X : U := comma-under A B u d in
    let Y : U := comma-under A B u b in
    eq-htpy funext X (\ _ → Y)
      (\ x → pull-comma-under A B seg-B u b c v (pull-comma-under A B seg-B u c d w x))
      (pull-comma-under A B seg-B u b d (comp-is-segal B seg-B b c d v w))
      (\ (a , h) →
        ap (hom B b (u a)) Y
          (comp-is-segal B seg-B b c (u a) v (comp-is-segal B seg-B c d (u a) w h))
          (comp-is-segal B seg-B b d (u a) (comp-is-segal B seg-B b c d v w) h)
          (\ j → (a , j)) (rev-associative-is-segal extext B seg-B b c d (u a) v w h))

#def pull-comma-under-source-change
  ( A' A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( g : A' → A)
  ( b c : B)
  ( v : hom B b c)
  : (\ x →
      let (a' , h) := pull-comma-under A' B seg-B (\ a' → u (g a')) b c v x in
      (g a' , h))
    =_{comma-under A' B (\ a' → u (g a')) c → comma-under A B u b}
      (\ (a' , h) → pull-comma-under A B seg-B u b c v (g a' , h))
  := refl

```
