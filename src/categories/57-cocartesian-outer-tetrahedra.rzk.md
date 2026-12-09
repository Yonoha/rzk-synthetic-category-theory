# Outer tetrahedra with a cocartesian first edge

For a fixed base tetrahedron, the space of dependent tetrahedra
extending a spine is contractible. The space of outer horns on
that spine is also contractible when the first edge is cocartesian.
Its last choice is a factorization through that edge. The
restriction map between the two contractible types has
contractible fibers.

```rzk
#lang rzk-1

#section dependent-tetrahedra

#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable base : Δ³ → B

#def tetra-base-0 : B := base ((0₂ , 0₂) , 0₂)
#def tetra-base-1 : B := base ((1₂ , 0₂) , 0₂)
#def tetra-base-2 : B := base ((1₂ , 1₂) , 0₂)
#def tetra-base-3 : B := base ((1₂ , 1₂) , 1₂)

#def tetra-base-01 : hom B tetra-base-0 tetra-base-1 := \ t → base ((t , 0₂) , 0₂)
#def tetra-base-02 : hom B tetra-base-0 tetra-base-2 := \ t → base ((t , t) , 0₂)
#def tetra-base-03 : hom B tetra-base-0 tetra-base-3 := \ t → base ((t , t) , t)
#def tetra-base-12 : hom B tetra-base-1 tetra-base-2 := \ t → base ((1₂ , t) , 0₂)
#def tetra-base-13 : hom B tetra-base-1 tetra-base-3 := \ t → base ((1₂ , t) , t)
#def tetra-base-23 : hom B tetra-base-2 tetra-base-3 := \ t → base ((1₂ , 1₂) , t)

#def tetra-base-012 : hom2 B tetra-base-0 tetra-base-1 tetra-base-2 tetra-base-01 tetra-base-12 tetra-base-02 :=
  \ (t , s) → base ((t , s) , 0₂)
#def tetra-base-013 : hom2 B tetra-base-0 tetra-base-1 tetra-base-3 tetra-base-01 tetra-base-13 tetra-base-03 :=
  \ (t , s) → base ((t , s) , s)
#def tetra-base-023 : hom2 B tetra-base-0 tetra-base-2 tetra-base-3 tetra-base-02 tetra-base-23 tetra-base-03 :=
  \ (t , s) → base ((t , t) , s)
#def tetra-base-123 : hom2 B tetra-base-1 tetra-base-2 tetra-base-3 tetra-base-12 tetra-base-23 tetra-base-13 :=
  \ (t , s) → base ((1₂ , t) , s)

#variable x0 : P tetra-base-0
#variable x1 : P tetra-base-1
#variable x2 : P tetra-base-2
#variable x3 : P tetra-base-3
#variable f01 : dhom B tetra-base-0 tetra-base-1 tetra-base-01 P x0 x1
#variable f12 : dhom B tetra-base-1 tetra-base-2 tetra-base-12 P x1 x2
#variable f23 : dhom B tetra-base-2 tetra-base-3 tetra-base-23 P x2 x3

#def dependent-tetrahedra-on-spine uses (B P base x0 x1 x2 x3 f01 f12 f23)
  : U
  :=
    (((t , s) , r) : Δ³) → P (base ((t , s) , r))
      [s ≡ 0₂ ∧ r ≡ 0₂ ↦ f01 t, t ≡ 1₂ ∧ r ≡ 0₂ ↦ f12 s, t ≡ 1₂ ∧ s ≡ 1₂ ↦ f23 r]

#def is-contr-dependent-tetrahedra-on-spine uses (extext B P inner-P base x0 x1 x2 x3 f01 f12 f23)
  : is-contr dependent-tetrahedra-on-spine
  :=
    let A012 : U := Σ (f02 : dhom B tetra-base-0 tetra-base-2 tetra-base-02 P x0 x2) ,
      dhom2 B tetra-base-0 tetra-base-1 tetra-base-2 tetra-base-01 tetra-base-12 tetra-base-02
        tetra-base-012 P x0 x1 x2 f01 f12 f02 in
    let A123 : U := Σ (f13 : dhom B tetra-base-1 tetra-base-3 tetra-base-13 P x1 x3) ,
      dhom2 B tetra-base-1 tetra-base-2 tetra-base-3 tetra-base-12 tetra-base-23 tetra-base-13
        tetra-base-123 P x1 x2 x3 f12 f23 f13 in
    let A013 : A123 → U := \ (f13 , _) →
      Σ (f03 : dhom B tetra-base-0 tetra-base-3 tetra-base-03 P x0 x3) ,
        dhom2 B tetra-base-0 tetra-base-1 tetra-base-3 tetra-base-01 tetra-base-13 tetra-base-03
          tetra-base-013 P x0 x1 x3 f01 f13 f03 in
    let faces : U := Σ (_ : A012) , Σ (j : A123) , A013 j in
    let horn : faces → (p : Λ³₁) → P (base p) := \ ((_, T012) , ((_, T123) , (_, T013))) ((t , s) , r) →
      recOR (r ≡ 0₂ ↦ T012 (t , s), s ≡ r ↦ T013 (t , s), t ≡ 1₂ ↦ T123 (s , r)) in
    let fillings : faces → U := \ k → (p : Δ³) → P (base p) [Λ³₁ p ↦ horn k p] in
    let all : U := total-type faces fillings in
    let forget : all → dependent-tetrahedra-on-spine := \ (_ , H) p → H p in
    let split : dependent-tetrahedra-on-spine → all := \ H →
      ( ( (\ t → H ((t , t) , 0₂) , \ (t , s) → H ((t , s) , 0₂))
        , ( (\ t → H ((1₂ , t) , t) , \ (s , r) → H ((1₂ , s) , r))
          , (\ t → H ((t , t) , t) , \ (t , s) → H ((t , s) , s))))
      , \ p → H p) in
    is-contr-is-retract-of-is-contr dependent-tetrahedra-on-spine all (split , (forget , \ _ → refl))
      (is-contr-sum-of-contractible-fibers faces fillings
        (is-contr-sum-of-contractible-fibers A012 (\ _ → total-type A123 A013)
          (is-contr-dependent-composites-over-triangle B P inner-P tetra-base-0 tetra-base-1 tetra-base-2
            tetra-base-01 tetra-base-12 tetra-base-02 tetra-base-012 x0 x1 x2 f01 f12)
          (\ _ → is-contr-sum-of-contractible-fibers A123 A013
            (is-contr-dependent-composites-over-triangle B P inner-P tetra-base-1 tetra-base-2 tetra-base-3
              tetra-base-12 tetra-base-23 tetra-base-13 tetra-base-123 x1 x2 x3 f12 f23)
            (\ (f13 , _) → is-contr-dependent-composites-over-triangle B P inner-P tetra-base-0 tetra-base-1 tetra-base-3
              tetra-base-01 tetra-base-13 tetra-base-03 tetra-base-013 x0 x1 x3 f01 f13)))
        (\ k → is-contr-fill-dependent-first-inner-horn extext B P inner-P base (horn k)))

#def is-contr-fill-dependent-source-outer-horn-with-cocartesian-edge
  uses (extext B P inner-P base x0 x1 x2 x3 f01 f12 f23)
  ( cocart : is-cocartesian-arrow B tetra-base-0 tetra-base-1 tetra-base-01 P x0 x1 f01)
  ( f02 : dhom B tetra-base-0 tetra-base-2 tetra-base-02 P x0 x2)
  ( f03 : dhom B tetra-base-0 tetra-base-3 tetra-base-03 P x0 x3)
  ( f13 : dhom B tetra-base-1 tetra-base-3 tetra-base-13 P x1 x3)
  ( T012 : dhom2 B tetra-base-0 tetra-base-1 tetra-base-2 tetra-base-01 tetra-base-12 tetra-base-02
    tetra-base-012 P x0 x1 x2 f01 f12 f02)
  ( T023 : dhom2 B tetra-base-0 tetra-base-2 tetra-base-3 tetra-base-02 tetra-base-23 tetra-base-03
    tetra-base-023 P x0 x2 x3 f02 f23 f03)
  ( T013 : dhom2 B tetra-base-0 tetra-base-1 tetra-base-3 tetra-base-01 tetra-base-13 tetra-base-03
    tetra-base-013 P x0 x1 x3 f01 f13 f03)
  : is-contr ((((t , s) , r) : Δ³) → P (base ((t , s) , r))
      [r ≡ 0₂ ↦ T012 (t , s), t ≡ s ↦ T023 (t , r), s ≡ r ↦ T013 (t , s)])
  :=
    let A012 : U := Σ (k : dhom B tetra-base-0 tetra-base-2 tetra-base-02 P x0 x2) ,
      dhom2 B tetra-base-0 tetra-base-1 tetra-base-2 tetra-base-01 tetra-base-12 tetra-base-02
        tetra-base-012 P x0 x1 x2 f01 f12 k in
    let A023 : A012 → U := \ (k , _) →
      Σ (j : dhom B tetra-base-0 tetra-base-3 tetra-base-03 P x0 x3) ,
        dhom2 B tetra-base-0 tetra-base-2 tetra-base-3 tetra-base-02 tetra-base-23 tetra-base-03
          tetra-base-023 P x0 x2 x3 k f23 j in
    let A013 : (i : A012) → A023 i → U := \ _ (j , _) →
      Σ (g : dhom B tetra-base-1 tetra-base-3 tetra-base-13 P x1 x3) ,
        dhom2 B tetra-base-0 tetra-base-1 tetra-base-3 tetra-base-01 tetra-base-13 tetra-base-03
          tetra-base-013 P x0 x1 x3 f01 g j in
    let sides : A012 → U := \ i → Σ (k : A023 i) , A013 i k in
    let faces : U := total-type A012 sides in
    let fillings : faces → U := \ ((_, S012) , ((_, S023) , (_, S013))) →
      (((t , s) , r) : Δ³) → P (base ((t , s) , r))
        [r ≡ 0₂ ↦ S012 (t , s), t ≡ s ↦ S023 (t , r), s ≡ r ↦ S013 (t , s)] in
    let all : U := total-type faces fillings in
    let split : dependent-tetrahedra-on-spine → all := \ H →
      ( ( (\ t → H ((t , t) , 0₂) , \ (t , s) → H ((t , s) , 0₂))
        , ( (\ t → H ((t , t) , t) , \ (t , r) → H ((t , t) , r))
          , (\ t → H ((1₂ , t) , t) , \ (t , s) → H ((t , s) , s))))
      , \ p → H p) in
    let join : all → dependent-tetrahedra-on-spine := \ (_ , H) p → H p in
    let total-contr : is-contr all := is-contr-equiv-is-contr dependent-tetrahedra-on-spine all
      (split , ((join , \ _ → refl) , (join , \ _ → refl))) is-contr-dependent-tetrahedra-on-spine in
    let horn-contr : is-contr faces :=
      is-contr-sum-of-contractible-fibers A012 sides
        (is-contr-dependent-composites-over-triangle B P inner-P tetra-base-0 tetra-base-1 tetra-base-2
          tetra-base-01 tetra-base-12 tetra-base-02 tetra-base-012 x0 x1 x2 f01 f12)
        (\ i → is-contr-sum-of-contractible-fibers (A023 i) (A013 i)
          (is-contr-dependent-composites-over-triangle B P inner-P tetra-base-0 tetra-base-2 tetra-base-3
            tetra-base-02 tetra-base-23 tetra-base-03 tetra-base-023 x0 x2 x3 (first i) f23)
          (\ (j , _) → cocart tetra-base-3 tetra-base-13 tetra-base-03 tetra-base-013 x3 j)) in
    contractible-fibers-is-equiv-projection faces fillings
      (is-equiv-are-contr all faces total-contr horn-contr (projection-total-type faces fillings))
      ((f02 , T012) , ((f03 , T023) , (f13 , T013)))

#end dependent-tetrahedra
```
