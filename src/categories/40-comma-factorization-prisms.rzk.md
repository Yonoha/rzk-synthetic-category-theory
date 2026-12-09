# Composition and factorization prisms for comma arrows

A square of arrows with fixed ends is represented on
$\Delta^1\times\Delta^1$. In a composition prism, the fixed
cocartesian candidate is the square obtained by unfolding a
composition triangle. Subdivide the prism into the three
tetrahedra given by the order of the square coordinate relative
to the two base coordinates. The pieces are an inner horn, a
composition and an inner horn, and an outer horn with an identity
edge. Each choice is contractible. The reversed subdivision handles
the cartesian candidate.

```rzk
#lang rzk-1

#def arrow-square-with-boundary
  ( B : U)
  ( a b c d : B)
  ( j : hom B a b)
  ( w : hom B c d)
  ( f : hom B a c)
  ( h : hom B b d)
  : U
  :=
    ((t , r) : Δ¹×Δ¹) → B
      [ t ≡ 0₂ ↦ f r
      , t ≡ 1₂ ↦ h r
      , r ≡ 0₂ ↦ j t
      , r ≡ 1₂ ↦ w t]

#def is-contr-postcomposition-prism
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( x y b c d : B)
  ( u : hom B b c)
  ( v : hom B c d)
  ( w : hom B b d)
  ( sigma : hom2 B b c d u v w)
  ( f : hom B x b)
  ( k : hom B x c)
  ( tau : hom2 B x b c f u k)
  ( h : hom B y d)
  ( j : hom B x y)
  ( H : arrow-square-with-boundary B x y b d j w f h)
  : is-contr
      ((((t , s) , r) : Δ²×Δ¹) → B
        [ r ≡ 0₂ ↦ j s
        , r ≡ 1₂ ↦ sigma (t , s)
        , s ≡ 0₂ ∧ t ≤ r ↦ tau (r , t)
        , s ≡ 0₂ ∧ r ≤ t ↦ k r
        , t ≡ s ↦ H (t , r)])
  :=
    let prism : U := (((t , s) , r) : Δ²×Δ¹) → B
      [ r ≡ 0₂ ↦ j s
      , r ≡ 1₂ ↦ sigma (t , s)
      , s ≡ 0₂ ∧ t ≤ r ↦ tau (r , t)
      , s ≡ 0₂ ∧ r ≤ t ↦ k r
      , t ≡ s ↦ H (t , r)] in
    let high-horn : Λ³₁ → B := \ ((r , t) , s) →
      recOR (s ≡ 0₂ ↦ tau (r , t), t ≡ s ↦ H (t , r), r ≡ 1₂ ↦ sigma (t , s)) in
    let high : U := (p : Δ³) → B[Λ³₁ p ↦ high-horn p] in
    let side : U := Σ (l : hom B x d) , hom2 B x c d k v l in
    let middle-horn : high → side → Λ³₂ → B := \ G (_, side123) ((t , r) , s) →
      recOR (s ≡ 0₂ ↦ k r, t ≡ r ↦ G ((r , r) , s), t ≡ 1₂ ↦ side123 (r , s)) in
    let middle : high → side → U :=
      \ G S → (p : Δ³) → B[Λ³₂ p ↦ middle-horn G S p] in
    let low : (G : high) → (S : side) → middle G S → U :=
      \ G S M → (((t , s) , r) : Δ³) → B
        [ r ≡ 0₂ ↦ j s, t ≡ s ↦ H (t , r), s ≡ r ↦ M ((t , s) , s)] in
    let remaining : high → U := \ G → Σ (S : side) , Σ (M : middle G S) , low G S M in
    let assembled : U := total-type high remaining in
    let join : assembled → prism := \ (G , (_, (M , L))) ((t , s) , r) →
      recOR (t ≤ r ↦ G ((r , t) , s), s ≤ r ∧ r ≤ t ↦ M ((t , r) , s), r ≤ s ↦ L ((t , s) , r)) in
    let split : prism → assembled :=
      \ T →
        ( \ ((r , t) , s) → T ((t , s) , r)
        , ( (\ t → T ((1₂ , t) , t) , \ (r , s) → T ((1₂ , s) , r))
          , (\ ((t , r) , s) → T ((t , s) , r) , \ p → T p))) in
    is-contr-is-retract-of-is-contr prism assembled (split , (join , \ _ → refl))
      (is-contr-sum-of-contractible-fibers high remaining
        (is-contr-fill-Λ³₁-Δ³-is-segal (weakextext-extext extext) B seg-B high-horn)
        (\ G → is-contr-sum-of-contractible-fibers side (\ S → Σ (M : middle G S) , low G S M) (seg-B x c d k v)
          (\ S → is-contr-sum-of-contractible-fibers (middle G S) (low G S)
            (is-contr-fill-second-inner-horn-is-segal extext B seg-B (middle-horn G S))
            (\ M → is-contr-fill-source-outer-horn-with-identity extext B seg-B x y d j h j
              (first S) (\ t → H (t , t)) (\ (t , s) → j s)
              (\ (t , r) → H (t , r)) (\ (t , s) → M ((t , s) , s))))))

#def is-contr-precomposition-prism
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( x y b c d : B)
  ( u : hom B b c)
  ( v : hom B c d)
  ( w : hom B b d)
  ( sigma : hom2 B b c d u v w)
  ( f : hom B b x)
  ( h : hom B d y)
  ( k : hom B c y)
  ( tau : hom2 B c d y v h k)
  ( j : hom B x y)
  ( H : arrow-square-with-boundary B b d x y w j f h)
  : is-contr
      ((((t , s) , r) : Δ²×Δ¹) → B
        [ r ≡ 0₂ ↦ sigma (t , s)
        , r ≡ 1₂ ↦ j t
        , t ≡ 1₂ ∧ r ≤ s ↦ tau (s , r)
        , t ≡ 1₂ ∧ s ≤ r ↦ k r
        , t ≡ s ↦ H (t , r)])
  :=
    let prism : U := (((t , s) , r) : Δ²×Δ¹) → B
      [ r ≡ 0₂ ↦ sigma (t , s)
      , r ≡ 1₂ ↦ j t
      , t ≡ 1₂ ∧ r ≤ s ↦ tau (s , r)
      , t ≡ 1₂ ∧ s ≤ r ↦ k r
      , t ≡ s ↦ H (t , r)] in
    let low-horn : Λ³₂ → B := \ ((t , s) , r) →
      recOR (r ≡ 0₂ ↦ sigma (t , s), t ≡ s ↦ H (t , r), t ≡ 1₂ ↦ tau (s , r)) in
    let low : U := (p : Δ³) → B[Λ³₂ p ↦ low-horn p] in
    let side : U := Σ (l : hom B b y) , hom2 B b c y u k l in
    let middle-horn : low → side → Λ³₁ → B := \ F (_, side012) ((t , r) , s) →
      recOR (s ≡ 0₂ ↦ side012 (t , r), s ≡ r ↦ F ((t , s) , s), t ≡ 1₂ ↦ k r) in
    let middle : low → side → U :=
      \ F S → (p : Δ³) → B[Λ³₁ p ↦ middle-horn F S p] in
    let high : (F : low) → (S : side) → middle F S → U :=
      \ F S M → (((r , t) , s) : Δ³) → B
        [ r ≡ 1₂ ↦ j t, t ≡ s ↦ H (t , r), r ≡ t ↦ M ((t , t) , s)] in
    let remaining : low → U := \ F → Σ (S : side) , Σ (M : middle F S) , high F S M in
    let assembled : U := total-type low remaining in
    let join : assembled → prism := \ (F , (_, (M , G))) ((t , s) , r) →
      recOR (t ≤ r ↦ G ((r , t) , s), s ≤ r ∧ r ≤ t ↦ M ((t , r) , s), r ≤ s ↦ F ((t , s) , r)) in
    let split : prism → assembled :=
      \ T →
        ( \ p → T p
        , ( (\ t → T ((t , 0₂) , t) , \ (t , r) → T ((t , 0₂) , r))
          , (\ ((t , r) , s) → T ((t , s) , r) , \ ((r , t) , s) → T ((t , s) , r)))) in
    is-contr-is-retract-of-is-contr prism assembled (split , (join , \ _ → refl))
      (is-contr-sum-of-contractible-fibers low remaining
        (is-contr-fill-second-inner-horn-is-segal extext B seg-B low-horn)
        (\ F → is-contr-sum-of-contractible-fibers side (\ S → Σ (M : middle F S) , high F S M) (seg-B b c y u k)
          (\ S → is-contr-sum-of-contractible-fibers (middle F S) (high F S)
            (is-contr-fill-Λ³₁-Δ³-is-segal (weakextext-extext extext) B seg-B (middle-horn F S))
            (\ M → is-contr-fill-target-outer-horn-with-identity extext B seg-B b x y f j j
              (first S) (\ t → H (t , t)) (\ (t , s) → j t)
              (\ (r , t) → H (t , r)) (\ (t , s) → M ((t , t) , s))))))
```
