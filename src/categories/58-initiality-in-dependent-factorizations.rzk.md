# The cocartesian factorization is initial

The arrow type between two factorizations of a fixed diagonal
is an extension type on a triangular prism. Subdivide the prism
into three tetrahedra. The first and the last are determined up
to contractible choice by their fixed faces. The middle
tetrahedron is completed by first factoring its edge through
the given cocartesian lift, then filling an outer horn with
that lift as its first edge. This gives the contractibility
of the whole arrow type out of the cocartesian factorization.

```rzk
#lang rzk-1

#def is-segal-dependent-extension-with-fixed-boundary
  ( extext : ExtExt)
  ( I : CUBE)
  ( psi : I → TOPE)
  ( phi : psi → TOPE)
  ( A : psi → U)
  ( seg-A : (p : psi) → is-segal (A p))
  ( fixed : (p : I | psi p ∧ phi p) → A p)
  : is-segal ((p : psi) → A p [phi p ↦ fixed p])
  :=
    let E : U := (p : psi) → A p [phi p ↦ fixed p] in
    is-segal-has-unique-inner-extensions E
      (\ horn →
        let Left : U := (q : Δ²) → E [Λ q ↦ horn q] in
        let local-fill : psi → U := \ p → (q : Δ²) → A p [Λ q ↦ horn q p] in
        let boundary-fill : (p : I | psi p ∧ phi p) → local-fill p := \ p _ → fixed p in
        let Right : U := (p : psi) → local-fill p [phi p ↦ boundary-fill p] in
        let swap : Left → Right := \ H p q → H q p in
        let unswap : Right → Left := \ H q p → H p q in
        is-contr-equiv-is-contr' Left Right (swap , ((unswap , \ _ → refl) , (unswap , \ _ → refl)))
          (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) I psi phi local-fill
            (\ p → has-unique-inner-extensions-is-segal (A p) (seg-A p) (\ q → horn q p))
            boundary-fill))

#section initial-dependent-factorization

#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variables a b c : B
#variable u : hom B a b
#variable v : hom B b c
#variable w : hom B a c
#variable base : hom2 B a b c u v w
#variable x : P a
#variable z : P c
#variable h : dhom B a c w P x z

#def factorization-prism-left-base uses (B a b c u v w base)
  : Δ³ → B
  := \ ((t , s) , _) → base (t , s)
#def factorization-prism-middle-base uses (B a b c u v w base)
  : Δ³ → B
  := \ ((t , _) , r) → base (t , r)
#def factorization-prism-right-base uses (B a b c u v w base)
  : Δ³ → B
  := \ ((_ , s) , r) → base (s , r)

#def factorization-prism-left-cell uses (B P a b c u v w base x z h)
  ( i : dependent-arrow-factorizations B P a b c u v w base x z h)
  : U
  :=
    let (_ , (_ , (_ , T))) := i in
    (((t , s) , r) : Δ³) → P (base (t , s))
      [r ≡ 0₂ ↦ T (t , s), t ≡ s ↦ h t]

#def factorization-prism-right-cell uses (B P a b c u v w base x z h)
  ( j : dependent-arrow-factorizations B P a b c u v w base x z h)
  : U
  :=
    let (_ , (_ , (_ , T))) := j in
    (((t , s) , r) : Δ³) → P (base (s , r))
      [t ≡ 1₂ ↦ T (s , r), s ≡ r ↦ h s]

#def is-contr-factorization-prism-left-cell uses (extext B P inner-P a b c u v w base x z h)
  ( i : dependent-arrow-factorizations B P a b c u v w base x z h)
  : is-contr (factorization-prism-left-cell i)
  :=
    let (y , (_ , (g , T))) := i in
    let Cell : U := factorization-prism-left-cell i in
    let A : U := Σ (k : dhom B b c v P y z) ,
      dhom2 B b c c v (id-hom B c) v (\ (s , _) → v s) P y z z g (\ _ → z) k in
    let horn : A → (p : Λ³₂) → P (factorization-prism-left-base p) :=
      \ (_ , G) ((t , s) , r) →
        recOR (r ≡ 0₂ ↦ T (t , s), t ≡ s ↦ h t, t ≡ 1₂ ↦ G (s , r)) in
    let fill : A → U := \ q → (p : Δ³) → P (factorization-prism-left-base p) [Λ³₂ p ↦ horn q p] in
    let all : U := total-type A fill in
    let split : Cell → all := \ H →
      ((\ t → H ((1₂ , t) , t) , \ (s , r) → H ((1₂ , s) , r)) , \ p → H p) in
    let join : all → Cell := \ (_ , H) p → H p in
    is-contr-is-retract-of-is-contr Cell all (split , (join , \ _ → refl))
      (is-contr-sum-of-contractible-fibers A fill
        (is-contr-dependent-composites-over-triangle B P inner-P b c c v (id-hom B c) v
          (\ (s , _) → v s) y z z g (\ _ → z))
        (\ q → is-contr-fill-dependent-second-inner-horn extext B P inner-P factorization-prism-left-base (horn q)))

#def is-contr-factorization-prism-right-cell uses (extext B P inner-P a b c u v w base x z h)
  ( j : dependent-arrow-factorizations B P a b c u v w base x z h)
  : is-contr (factorization-prism-right-cell j)
  :=
    let (y , (f , (_ , T))) := j in
    let Cell : U := factorization-prism-right-cell j in
    let A : U := Σ (k : dhom B a b u P x y) ,
      dhom2 B a a b (id-hom B a) u u (\ (_ , s) → u s) P x x y (\ _ → x) f k in
    let horn : A → (p : Λ³₁) → P (factorization-prism-right-base p) :=
      \ (_ , G) ((t , s) , r) →
        recOR (r ≡ 0₂ ↦ G (t , s), s ≡ r ↦ h s, t ≡ 1₂ ↦ T (s , r)) in
    let fill : A → U := \ q → (p : Δ³) → P (factorization-prism-right-base p) [Λ³₁ p ↦ horn q p] in
    let all : U := total-type A fill in
    let split : Cell → all := \ H →
      ((\ t → H ((t , t) , 0₂) , \ (t , s) → H ((t , s) , 0₂)) , \ p → H p) in
    let join : all → Cell := \ (_ , H) p → H p in
    is-contr-is-retract-of-is-contr Cell all (split , (join , \ _ → refl))
      (is-contr-sum-of-contractible-fibers A fill
        (is-contr-dependent-composites-over-triangle B P inner-P a a b (id-hom B a) u u
          (\ (_ , s) → u s) x x y (\ _ → x) f)
        (\ q → is-contr-fill-dependent-first-inner-horn extext B P inner-P factorization-prism-right-base (horn q)))

#def equiv-dependent-factorizations-as-triangle-extensions
  uses (B P a b c u v w base x z h)
  : Equiv (dependent-arrow-factorizations B P a b c u v w base x z h)
      (((t , s) : Δ²) → P (base (t , s)) [t ≡ s ↦ h t])
  :=
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let T : U := ((t , s) : Δ²) → P (base (t , s)) [t ≡ s ↦ h t] in
    let forget : X → T := \ (_ , (_ , (_ , H))) p → H p in
    let assemble : T → X := \ H →
      (H (1₂ , 0₂) , (\ t → H (t , 0₂) , (\ s → H (1₂ , s) , \ p → H p))) in
    (forget , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))

#def is-segal-dependent-arrow-factorizations
  uses (extext B P inner-P a b c u v w base x z h)
  : is-segal (dependent-arrow-factorizations B P a b c u v w base x z h)
  :=
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let E : U := ((t , s) : Δ²) → P (base (t , s)) [t ≡ s ↦ h t] in
    let partial : Δ² → TOPE := \ (t , s) → t ≡ s in
    let seg-E : is-segal E := is-segal-dependent-extension-with-fixed-boundary extext (2 × 2)
      Δ² partial (\ p → P (base p)) (\ p → second inner-P (base p)) (\ (t , _) → h t) in
    is-segal-is-local-horn-inclusion X
      (is-local-type-equiv-is-local-type extext (2 × 2) Δ² (\ p → Λ p) X E
        equiv-dependent-factorizations-as-triangle-extensions (is-local-horn-inclusion-is-segal E seg-E))

#variable l : cocartesian-lift B a b u P x

#def is-initial-factorization-through-chosen-cocartesian-arrow
  uses (extext B P inner-P a b c u v w base x z h l)
  : is-initial (dependent-arrow-factorizations B P a b c u v w base x z h)
      (factorization-through-chosen-cocartesian-arrow B P a b c u v w base x z h l)
  :=
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let i : X := factorization-through-chosen-cocartesian-arrow B P a b c u v w base x z h l in
    let (y0 , (f0 , cocart)) := l in
    \ j →
      let (y1 , (_ , (g1 , _))) := j in
      let Left : U := factorization-prism-left-cell i in
      let Right : U := factorization-prism-right-cell j in
      let M : Left → Right → U := \ A C →
        (((t , s) , r) : Δ³) → P (base (t , r))
          [s ≡ r ↦ A ((t , s) , s), t ≡ s ↦ C ((t , t) , r)] in
      let contr-M : (A : Left) → (C : Right) → is-contr (M A C) := \ A C →
        let f02 : dhom B a b u P x y1 := \ t → C ((t , t) , 0₂) in
        let f13 : dhom B b c v P y0 z := \ t → A ((1₂ , t) , t) in
        let T013 : dhom2 B a b c u v w base P x y0 z f0 f13 h := \ (t , s) → A ((t , s) , s) in
        let T023 : dhom2 B a b c u v w base P x y1 z f02 g1 h := \ (t , s) → C ((t , t) , s) in
        let Fact : U := Σ (e : hom (P b) y0 y1) ,
          dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y0 y1 f0 e f02 in
        let Fill : Fact → U := \ (_ , T012) →
          (((t , s) , r) : Δ³) → P (base (t , r))
            [r ≡ 0₂ ↦ T012 (t , s), s ≡ r ↦ T013 (t , s), t ≡ s ↦ T023 (t , r)] in
        let all : U := total-type Fact Fill in
        let split : M A C → all := \ H →
          ((\ t → H ((1₂ , t) , 0₂) , \ (t , s) → H ((t , s) , 0₂)) , \ p → H p) in
        let join : all → M A C := \ (_ , H) p → H p in
        is-contr-is-retract-of-is-contr (M A C) all (split , (join , \ _ → refl))
          (is-contr-sum-of-contractible-fibers Fact Fill
            (cocart b (id-hom B b) u (\ (t , _) → u t) y1 f02)
            (\ (f12 , T012) → is-contr-fill-dependent-source-outer-horn-with-cocartesian-edge
              extext B P inner-P factorization-prism-middle-base x y0 y1 z f0 f12 g1 cocart
              f02 h f13 T012 T023 T013)) in
      let all : U := Σ (A : Left) , Σ (C : Right) , M A C in
      let field : Δ²×Δ¹ → U := \ ((t , s) , _) → P (base (t , s)) in
      let boundary : Δ²×Δ¹ → TOPE := \ ((t , s) , k) →
        Δ² (t , s) ∧ (k ≡ 0₂ ∨ k ≡ 1₂ ∨ t ≡ s) in
      let known : (q : ((2 × 2) × 2) | Δ²×Δ¹ q ∧ boundary q) → field q :=
        \ ((t , s) , k) → recOR
          ( k ≡ 0₂ ↦ second (second (second i)) (t , s)
          , k ≡ 1₂ ↦ second (second (second j)) (t , s)
          , t ≡ s ↦ h t) in
      let Prism : U := (q : Δ²×Δ¹) → field q [boundary q ↦ known q] in
      let forget : hom X i j → Prism := \ H ((t , s) , k) → second (second (second (H k))) (t , s) in
      let assemble : Prism → hom X i j := \ H k →
        ( H ((1₂ , 0₂) , k)
        , (\ t → H ((t , 0₂) , k) , (\ s → H ((1₂ , s) , k) , \ p → H (p , k)))) in
      let split : Prism → all := \ H →
        ( \ ((t , s) , r) → H ((t , s) , r)
        , (\ ((t , s) , r) → H ((s , r) , t) , \ ((t , s) , r) → H ((t , r) , s))) in
      let glue : all → Prism := \ (A , (C , D)) ((t , s) , k) →
        recOR
          ( k ≤ s ↦ A ((t , s) , k)
          , s ≤ k ∧ k ≤ t ↦ D ((t , k) , s)
          , t ≤ k ↦ C ((k , t) , s)) in
      let glue-split : (H : Prism) → glue (split H) = H := \ H →
        naiveextext-extext extext ((2 × 2) × 2) Δ²×Δ¹ boundary field known (glue (split H)) H
          (\ ((t , s) , k) → recOR (k ≤ s ↦ refl , s ≤ k ∧ k ≤ t ↦ refl , t ≤ k ↦ refl)) in
      let to-prism : hom X i j → all := \ H → split (forget H) in
      let from-prism : all → hom X i j := \ data → assemble (glue data) in
      is-contr-is-retract-of-is-contr (hom X i j) all
        (to-prism , (from-prism , \ H → ap Prism (hom X i j)
          (glue (split (forget H))) (forget H) assemble (glue-split (forget H))))
        (is-contr-sum-of-contractible-fibers Left (\ A → Σ (C : Right) , M A C)
          (is-contr-factorization-prism-left-cell i)
          (\ A → is-contr-sum-of-contractible-fibers Right (M A)
            (is-contr-factorization-prism-right-cell j) (contr-M A)))

#end initial-dependent-factorization
```
