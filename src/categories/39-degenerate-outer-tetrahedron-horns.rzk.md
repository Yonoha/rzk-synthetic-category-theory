# Outer tetrahedral horns with an identity edge

The type of tetrahedra with a given spine of three composable
arrows is contractible. Choose three successive two-dimensional
composites and then fill the first inner horn.

For the outer horn missing the face opposite the first vertex,
assume the first spine edge is an identity. The horn data can be
chosen successively by two compositions and a factorization
through the identity. Thus both the horn space and the space of
tetrahedra on that spine are contractible. Their restriction map
has contractible fibers. The dual argument uses an identity on
the last edge.

```rzk
#lang rzk-1

#def tetrahedra-on-spine
  ( B : U)
  ( a b c d : B)
  ( f : hom B a b)
  ( g : hom B b c)
  ( h : hom B c d)
  : U
  :=
    (((t , s) , r) : Δ³) → B
      [ s ≡ 0₂ ∧ r ≡ 0₂ ↦ f t
      , t ≡ 1₂ ∧ r ≡ 0₂ ↦ g s
      , t ≡ 1₂ ∧ s ≡ 1₂ ↦ h r]

#def is-contr-tetrahedra-on-spine
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( a b c d : B)
  ( f : hom B a b)
  ( g : hom B b c)
  ( h : hom B c d)
  : is-contr (tetrahedra-on-spine B a b c d f g h)
  :=
    let spine : U := tetrahedra-on-spine B a b c d f g h in
    let S012 : U := Σ (k : hom B a c) , hom2 B a b c f g k in
    let S123 : U := Σ (l : hom B b d) , hom2 B b c d g h l in
    let S013 : S123 → U := \ (l , _) → Σ (m : hom B a d) , hom2 B a b d f l m in
    let faces : U := Σ (_ : S012) , Σ (i : S123) , S013 i in
    let on-horn : faces → Λ³₁ → B := \ ((_, T012) , ((_, T123) , (_, T013))) ((t , s) , r) →
      recOR (r ≡ 0₂ ↦ T012 (t , s), s ≡ r ↦ T013 (t , s), t ≡ 1₂ ↦ T123 (s , r)) in
    let extensions : faces → U := \ z → (p : Δ³) → B[Λ³₁ p ↦ on-horn z p] in
    let all : U := total-type faces extensions in
    let forget : all → spine := \ (_ , T) p → T p in
    let split : spine → all := \ T →
      ( ( (\ t → T ((t , t) , 0₂) , \ (t , s) → T ((t , s) , 0₂))
        , ( (\ t → T ((1₂ , t) , t) , \ (t , s) → T ((1₂ , t) , s))
          , (\ t → T ((t , t) , t) , \ (t , s) → T ((t , s) , s))))
      , \ p → T p) in
    is-contr-is-retract-of-is-contr spine all (split , (forget , \ _ → refl))
      (is-contr-sum-of-contractible-fibers faces extensions
        (is-contr-sum-of-contractible-fibers S012 (\ _ → total-type S123 S013) (seg-B a b c f g)
          (\ _ → is-contr-sum-of-contractible-fibers S123 S013 (seg-B b c d g h)
            (\ (l , _) → seg-B a b d f l)))
        (\ z → is-contr-fill-Λ³₁-Δ³-is-segal (weakextext-extext extext) B seg-B (on-horn z)))

#def is-contr-fill-source-outer-horn-with-identity
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( a b c : B)
  ( g : hom B a b)
  ( h : hom B b c)
  ( k : hom B a b)
  ( l m : hom B a c)
  ( T012 : hom2 B a a b (id-hom B a) g k)
  ( T023 : hom2 B a b c k h m)
  ( T013 : hom2 B a a c (id-hom B a) l m)
  : is-contr ((((t , s) , r) : Δ³) → B
      [ r ≡ 0₂ ↦ T012 (t , s)
      , t ≡ s ↦ T023 (t , r)
      , s ≡ r ↦ T013 (t , s)])
  :=
    let spine : U := tetrahedra-on-spine B a a b c (id-hom B a) g h in
    let S1 : U := Σ (k : hom B a b) , hom2 B a a b (id-hom B a) g k in
    let S2 : S1 → U := \ (k , _) → Σ (m : hom B a c) , hom2 B a b c k h m in
    let S3 : (i : S1) → S2 i → U := \ _ (m , _) → Σ (l : hom B a c) , hom2 B a a c (id-hom B a) l m in
    let tail : S1 → U := \ i → Σ (j : S2 i) , S3 i j in
    let faces : U := total-type S1 tail in
    let extensions : faces → U := \ ((k , T012) , ((m , T023) , (l , T013))) →
      (((t , s) , r) : Δ³) → B[ r ≡ 0₂ ↦ T012 (t , s)
      , t ≡ s ↦ T023 (t , r)
      , s ≡ r ↦ T013 (t , s)] in
    let all : U := total-type faces extensions in
    let split : spine → all := \ T →
      ( ((\ t → T ((t , t) , 0₂) , \ (t , s) → T ((t , s) , 0₂)),
        ((\ t → T ((t , t) , t) , \ (t , r) → T ((t , t) , r)),
          (\ t → T ((1₂ , t) , t) , \ (t , s) → T ((t , s) , s))))
      , \ p → T p) in
    let join : all → spine := \ (_ , T) p → T p in
    let total-contr : is-contr all :=
      is-contr-equiv-is-contr spine all
        (split , ((join , \ _ → refl) , (join , \ _ → refl)))
        (is-contr-tetrahedra-on-spine extext B seg-B a a b c (id-hom B a) g h) in
    let faces-contr : is-contr faces :=
      is-contr-sum-of-contractible-fibers S1 tail (seg-B a a b (id-hom B a) g)
        (\ i → is-contr-sum-of-contractible-fibers (S2 i) (S3 i)
          (seg-B a b c (first i) h) (\ j → is-contr-factorization-through-source-identity B seg-B a c (first j))) in
    contractible-fibers-is-equiv-projection faces extensions
      (is-equiv-are-contr all faces total-contr faces-contr (projection-total-type faces extensions))
      ((k , T012) , ((m , T023) , (l , T013)))

#def is-contr-fill-target-outer-horn-with-identity
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( a b c : B)
  ( f : hom B a b)
  ( g : hom B b c)
  ( k : hom B b c)
  ( l m : hom B a c)
  ( T123 : hom2 B b c c g (id-hom B c) k)
  ( T013 : hom2 B a b c f k m)
  ( T023 : hom2 B a c c l (id-hom B c) m)
  : is-contr ((((t , s) , r) : Δ³) → B
      [ t ≡ 1₂ ↦ T123 (s , r)
      , s ≡ r ↦ T013 (t , s)
      , t ≡ s ↦ T023 (t , r)])
  :=
    let spine : U := tetrahedra-on-spine B a b c c f g (id-hom B c) in
    let S1 : U := Σ (k : hom B b c) , hom2 B b c c g (id-hom B c) k in
    let S2 : S1 → U := \ (k , _) → Σ (m : hom B a c) , hom2 B a b c f k m in
    let S3 : (i : S1) → S2 i → U := \ _ (m , _) → Σ (l : hom B a c) , hom2 B a c c l (id-hom B c) m in
    let tail : S1 → U := \ i → Σ (j : S2 i) , S3 i j in
    let faces : U := total-type S1 tail in
    let extensions : faces → U := \ ((k , T123) , ((m , T013) , (l , T023))) →
      (((t , s) , r) : Δ³) → B[ t ≡ 1₂ ↦ T123 (s , r)
      , s ≡ r ↦ T013 (t , s)
      , t ≡ s ↦ T023 (t , r)] in
    let all : U := total-type faces extensions in
    let split : spine → all := \ T →
      ( ((\ t → T ((1₂ , t) , t) , \ (s , r) → T ((1₂ , s) , r)),
        ((\ t → T ((t , t) , t) , \ (t , s) → T ((t , s) , s)),
          (\ t → T ((t , t) , 0₂) , \ (t , r) → T ((t , t) , r))))
      , \ p → T p) in
    let join : all → spine := \ (_ , T) p → T p in
    let total-contr : is-contr all :=
      is-contr-equiv-is-contr spine all
        (split , ((join , \ _ → refl) , (join , \ _ → refl)))
        (is-contr-tetrahedra-on-spine extext B seg-B a b c c f g (id-hom B c)) in
    let faces-contr : is-contr faces :=
      is-contr-sum-of-contractible-fibers S1 tail (seg-B b c c g (id-hom B c))
        (\ i → is-contr-sum-of-contractible-fibers (S2 i) (S3 i)
          (seg-B a b c f (first i)) (\ j → is-contr-factorization-through-target-identity B seg-B a c (first j))) in
    contractible-fibers-is-equiv-projection faces extensions
      (is-equiv-are-contr all faces total-contr faces-contr (projection-total-type faces extensions))
      ((k , T123) , ((m , T013) , (l , T023)))

```
