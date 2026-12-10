# Composition of cartesian and cocartesian arrows

Fix a triangle witnessing composition of two cartesian arrows. To test
the composite against a fourth vertex, complete the base diagram to a
tetrahedron. In the total type, first factor through the second arrow
and then through the first. These two spaces of factorizations and the
relative inner-horn filling space are contractible. Their dependent sum
retracts onto the requested factorization space of the composite.
The cocartesian proof uses the dual order and the other inner horn.

```rzk
#lang rzk-1

#def is-contr-fill-dependent-first-inner-horn
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( sigma : Δ³ → B)
  ( h : (t : Λ³₁) → P (sigma t))
  : is-contr ((t : Δ³) → P (sigma t)[Λ³₁ t ↦ h t])
  :=
    is-contr-fill-dependent-inner-horn B P Λ³₁
      (is-contr-fill-Λ³₁-Δ³-is-segal (weakextext-extext extext) B (is-segal-base-is-inner B P inner-P))
      (is-contr-fill-Λ³₁-Δ³-is-segal (weakextext-extext extext) (total-type B P) (is-segal-total-type-is-inner B P inner-P))
      sigma h

#def is-contr-fill-dependent-second-inner-horn
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( sigma : Δ³ → B)
  ( h : (t : Λ³₂) → P (sigma t))
  : is-contr ((t : Δ³) → P (sigma t)[Λ³₂ t ↦ h t])
  :=
    is-contr-fill-dependent-inner-horn B P Λ³₂
      (is-contr-fill-second-inner-horn-is-segal extext B (is-segal-base-is-inner B P inner-P))
      (is-contr-fill-second-inner-horn-is-segal extext (total-type B P) (is-segal-total-type-is-inner B P inner-P))
      sigma h

#def is-contr-sum-of-contractible-fibers
  ( A : U)
  ( P : A → U)
  ( contr-A : is-contr A)
  ( contr-P : (a : A) → is-contr (P a))
  : is-contr (Σ (a : A) , P a)
  :=
    is-contr-equiv-is-contr' (Σ (a : A) , P a) A
      (equiv-total-type-is-contr-fiber A P contr-P) contr-A

#def is-cartesian-composite
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b c : B)
  ( v : hom B a b)
  ( w : hom B b c)
  ( k : hom B a c)
  ( base-triangle : hom2 B a b c v w k)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( g : dhom B a b v P x y)
  ( h : dhom B b c w P y z)
  ( j : dhom B a c k P x z)
  ( triangle : dhom2 B a b c v w k base-triangle P x y z g h j)
  ( cartesian-g : is-cartesian-arrow B a b v P x y g)
  ( cartesian-h : is-cartesian-arrow B b c w P y z h)
  : is-cartesian-arrow B a c k P x z j
  :=
    \ d u r tau q m →
      let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
      let k02 : hom B d b := comp-is-segal B seg-B d a b u v in
      let base012 : hom2 B d a b u v k02 := witness-comp-is-segal B seg-B d a b u v in
      let base-horn : Λ³₁ → B := \ ((t , s) , l) →
        recOR (l ≡ 0₂ ↦ base012 (t , s), s ≡ l ↦ tau (t , s), t ≡ 1₂ ↦ base-triangle (s , l)) in
      let base : (p : Δ³) → B[Λ³₁ p ↦ base-horn p] :=
        first (is-contr-fill-Λ³₁-Δ³-is-segal (weakextext-extext extext) B seg-B base-horn) in
      let base023 : hom2 B d b c k02 w r := \ (t , l) → base ((t , t) , l) in
      let first-stage : U :=
        Σ (f02 : dhom B d b k02 P q y) , dhom2 B d b c k02 w r base023 P q y z f02 h m in
      let second-stage : first-stage → U := \ (f02 , _) →
        Σ (f01 : dhom B d a u P q x) , dhom2 B d a b u v k02 base012 P q x y f01 g f02 in
      let right-horn : (i : first-stage) → second-stage i → (p : Λ³₂) → P (base p) :=
        \ (_ , T023) (_ , T012) ((t , s) , l) →
          recOR (l ≡ 0₂ ↦ T012 (t , s), t ≡ s ↦ T023 (t , l), t ≡ 1₂ ↦ triangle (s , l)) in
      let completed : first-stage → U := \ i →
        Σ (l : second-stage i) , (p : Δ³) → P (base p)[Λ³₂ p ↦ right-horn i l p] in
      let all : U := Σ (i : first-stage) , completed i in
      let factors : U :=
        Σ (f01 : dhom B d a u P q x) , dhom2 B d a c u k r tau P q x z f01 j m in
      let forget : all → factors :=
        \ (_ , ((f01 , _) , T)) → (f01 , \ (t , s) → T ((t , s) , s)) in
      let extend : factors → all := \ (f01 , T013) →
        let composite : (Σ (f02 : dhom B d b k02 P q y) , dhom2 B d a b u v k02 base012 P q x y f01 g f02) :=
          first (is-contr-dependent-composites-over-triangle B P inner-P d a b u v k02 base012 q x y f01 g) in
        let f02 : dhom B d b k02 P q y := first composite in
        let T012 : dhom2 B d a b u v k02 base012 P q x y f01 g f02 := second composite in
        let left-horn : (p : Λ³₁) → P (base p) := \ ((t , s) , l) →
          recOR (l ≡ 0₂ ↦ T012 (t , s), s ≡ l ↦ T013 (t , s), t ≡ 1₂ ↦ triangle (s , l)) in
        let full : (p : Δ³) → P (base p)[Λ³₁ p ↦ left-horn p] :=
          first (is-contr-fill-dependent-first-inner-horn extext B P inner-P base left-horn) in
        ((f02 , \ (t , l) → full ((t , t) , l)) , ((f01 , T012) , \ p → full p)) in
      is-contr-is-retract-of-is-contr factors all (extend , (forget , \ _ → refl))
        (is-contr-sum-of-contractible-fibers first-stage completed (cartesian-h d k02 r base023 q m)
          (\ i → is-contr-sum-of-contractible-fibers (second-stage i)
            (\ l → (p : Δ³) → P (base p)[Λ³₂ p ↦ right-horn i l p])
            (cartesian-g d u k02 base012 q (first i))
            (\ l → is-contr-fill-dependent-second-inner-horn extext B P inner-P base (right-horn i l))))

#def is-cocartesian-composite
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( k : hom B a c)
  ( base-triangle : hom2 B a b c u v k)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( f : dhom B a b u P x y)
  ( g : dhom B b c v P y z)
  ( j : dhom B a c k P x z)
  ( triangle : dhom2 B a b c u v k base-triangle P x y z f g j)
  ( cocartesian-f : is-cocartesian-arrow B a b u P x y f)
  ( cocartesian-g : is-cocartesian-arrow B b c v P y z g)
  : is-cocartesian-arrow B a c k P x z j
  :=
    \ d w r tau q m →
      let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
      let k13 : hom B b d := comp-is-segal B seg-B b c d v w in
      let base123 : hom2 B b c d v w k13 := witness-comp-is-segal B seg-B b c d v w in
      let base-horn : Λ³₂ → B := \ ((t , s) , l) →
        recOR (l ≡ 0₂ ↦ base-triangle (t , s), t ≡ s ↦ tau (t , l), t ≡ 1₂ ↦ base123 (s , l)) in
      let base : (p : Δ³) → B[Λ³₂ p ↦ base-horn p] :=
        first (is-contr-fill-second-inner-horn-is-segal extext B seg-B base-horn) in
      let base013 : hom2 B a b d u k13 r := \ (t , s) → base ((t , s) , s) in
      let first-stage : U :=
        Σ (f13 : dhom B b d k13 P y q) , dhom2 B a b d u k13 r base013 P x y q f f13 m in
      let second-stage : first-stage → U := \ (f13 , _) →
        Σ (f23 : dhom B c d w P z q) , dhom2 B b c d v w k13 base123 P y z q g f23 f13 in
      let left-horn : (i : first-stage) → second-stage i → (p : Λ³₁) → P (base p) :=
        \ (_ , T013) (_ , T123) ((t , s) , l) →
          recOR (l ≡ 0₂ ↦ triangle (t , s), s ≡ l ↦ T013 (t , s), t ≡ 1₂ ↦ T123 (s , l)) in
      let completed : first-stage → U := \ i →
        Σ (l : second-stage i) , (p : Δ³) → P (base p)[Λ³₁ p ↦ left-horn i l p] in
      let all : U := Σ (i : first-stage) , completed i in
      let factors : U :=
        Σ (f23 : dhom B c d w P z q) , dhom2 B a c d k w r tau P x z q j f23 m in
      let forget : all → factors :=
        \ (_ , ((f23 , _) , T)) → (f23 , \ (t , l) → T ((t , t) , l)) in
      let extend : factors → all := \ (f23 , T023) →
        let composite : (Σ (f13 : dhom B b d k13 P y q) , dhom2 B b c d v w k13 base123 P y z q g f23 f13) :=
          first (is-contr-dependent-composites-over-triangle B P inner-P b c d v w k13 base123 y z q g f23) in
        let f13 : dhom B b d k13 P y q := first composite in
        let T123 : dhom2 B b c d v w k13 base123 P y z q g f23 f13 := second composite in
        let right-horn : (p : Λ³₂) → P (base p) := \ ((t , s) , l) →
          recOR (l ≡ 0₂ ↦ triangle (t , s), t ≡ s ↦ T023 (t , l), t ≡ 1₂ ↦ T123 (s , l)) in
        let full : (p : Δ³) → P (base p)[Λ³₂ p ↦ right-horn p] :=
          first (is-contr-fill-dependent-second-inner-horn extext B P inner-P base right-horn) in
        ((f13 , \ (t , s) → full ((t , s) , s)) , ((f23 , T123) , \ p → full p)) in
      is-contr-is-retract-of-is-contr factors all (extend , (forget , \ _ → refl))
        (is-contr-sum-of-contractible-fibers first-stage completed (cocartesian-f d k13 r base013 q m)
          (\ i → is-contr-sum-of-contractible-fibers (second-stage i)
            (\ l → (p : Δ³) → P (base p)[Λ³₁ p ↦ left-horn i l p])
            (cocartesian-g d w k13 base123 q (first i))
            (\ l → is-contr-fill-dependent-first-inner-horn extext B P inner-P base (left-horn i l))))
```


## Cancellation of the second cartesian edge

If the second edge and the composite are cartesian, then the first
edge is cartesian. Complete a test triangle to a tetrahedron. The
type of total tetrahedra is contractible by factoring through the
composite, composing over the first face, and filling the relative
inner horn. Reindex those same tetrahedra by the factorization
through the second edge. That factorization type is contractible,
so the fiber over the given test arrow and its composite is also
contractible. Forgetting the extra tetrahedron recovers the desired
factorization.

```rzk
#def is-cartesian-first-edge-of-cartesian-composite
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b c : B)
  ( v : hom B a b)
  ( w : hom B b c)
  ( k : hom B a c)
  ( base-triangle : hom2 B a b c v w k)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( g : dhom B a b v P x y)
  ( h : dhom B b c w P y z)
  ( j : dhom B a c k P x z)
  ( triangle : dhom2 B a b c v w k base-triangle P x y z g h j)
  ( cartesian-h : is-cartesian-arrow B b c w P y z h)
  ( cartesian-j : is-cartesian-arrow B a c k P x z j)
  : is-cartesian-arrow B a b v P x y g
  :=
    \ d u l base-012 q m →
      let seg-B := is-segal-base-is-inner B P inner-P in
      let r := comp-is-segal B seg-B d b c l w in
      let base-023 := witness-comp-is-segal B seg-B d b c l w in
      let (n , T023) := first (is-contr-dependent-composites-over-triangle B P inner-P
        d b c l w r base-023 q y z m h) in
      let horn : Λ³₂ → B := \ ((t , s) , e) →
        recOR (e ≡ 0₂ ↦ base-012 (t , s), t ≡ s ↦ base-023 (t , e), t ≡ 1₂ ↦ base-triangle (s , e)) in
      let base : (p : Δ³) → B[Λ³₂ p ↦ horn p] :=
        first (is-contr-fill-second-inner-horn-is-segal extext B seg-B horn) in
      let base-013 : hom2 B d a c u k r := \ (t , s) → base ((t , s) , s) in
      let before : U := dhom B d a u P q x in
      let after : U := dhom B d b l P q y in
      let F013 : before → U := \ f → dhom2 B d a c u k r base-013 P q x z f j n in
      let F023 : after → U := \ e → dhom2 B d b c l w r base-023 P q y z e h n in
      let F012 : before → after → U := \ f e → dhom2 B d a b u v l base-012 P q x y f g e in
      let H := total-type before F013 in
      let M := total-type after F023 in
      let left-factors : H → U := \ i → Σ (e : after) , F012 (first i) e in
      let left-horn : (i : H) → left-factors i → (p : Λ³₁) → P (base p) :=
        \ (_, T013) (_, T012) ((t , s) , e) →
          recOR (e ≡ 0₂ ↦ T012 (t , s), s ≡ e ↦ T013 (t , s), t ≡ 1₂ ↦ triangle (s , e)) in
      let H-data : H → U := \ i →
        Σ (L : left-factors i) , (p : Δ³) → P (base p)[Λ³₁ p ↦ left-horn i L p] in
      let right-horn : (i : M) → (f : before) → F012 f (first i) → (p : Λ³₂) → P (base p) :=
        \ (_, T023') f T012 ((t , s) , e) →
          recOR (e ≡ 0₂ ↦ T012 (t , s), t ≡ s ↦ T023' (t , e), t ≡ 1₂ ↦ triangle (s , e)) in
      let M-data : M → U := \ i →
        Σ (f : before) , Σ (T012 : F012 f (first i)) ,
          (p : Δ³) → P (base p)[Λ³₂ p ↦ right-horn i f T012 p] in
      let convert : total-type H H-data → total-type M M-data :=
        \ ((f , _) , ((e , T012) , T)) → ((e , \ (t , s) → T ((t , t) , s)) , (f , (T012 , \ p → T p))) in
      let undo : total-type M M-data → total-type H H-data :=
        \ ((e , _) , (f , (T012 , T))) → ((f , \ (t , s) → T ((t , s) , s)) , ((e , T012) , \ p → T p)) in
      let contr-H := is-contr-sum-of-contractible-fibers H H-data (cartesian-j d u r base-013 q n)
        (\ i →
          is-contr-sum-of-contractible-fibers (left-factors i)
            (\ L → (p : Δ³) → P (base p)[Λ³₁ p ↦ left-horn i L p])
            (is-contr-dependent-composites-over-triangle B P inner-P d a b u v l base-012 q x y (first i) g)
            (\ L → is-contr-fill-dependent-first-inner-horn extext B P inner-P base (left-horn i L))) in
      let contr-M := is-contr-equiv-is-contr (total-type H H-data) (total-type M M-data)
        (convert , ((undo , \ _ → refl) , (undo , \ _ → refl))) contr-H in
      let test : M := (m , T023) in
      let contr-test := is-contr-equiv-is-contr (total-type M M-data) (M-data test)
        (transport-equiv-center-fiber-total-type-is-contr-base M (cartesian-h d l r base-023 q n) M-data test)
        contr-M in
      let goal := Σ (f : before) , F012 f m in
      let section : goal → M-data test := \ (f , T012) →
        (f , (T012 , first (is-contr-fill-dependent-second-inner-horn extext B P inner-P base (right-horn test f T012)))) in
      let forget : M-data test → goal := \ (f , (T012 , _)) → (f , T012) in
      is-contr-is-retract-of-is-contr goal (M-data test) (section , (forget , \ _ → refl)) contr-test
```


In a Rezk total type, isomorphisms are cartesian. Completeness
identifies the isomorphism with the arrow of a path, reducing the
factorization to the cartesian identity.

```rzk
#def is-cartesian-iso-in-rezk-total-type
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-E : is-rezk (total-type B P))
  ( x y : total-type B P)
  ( i : Iso (total-type B P) (first rezk-E) x y)
  : is-cartesian-arrow B (first x) (first y) (\ t → first (first i t)) P
      (second x) (second y) (\ t → second (first i t))
  :=
    let E := total-type B P in
    let cartesian : (y' : E) → hom E x y' → U := \ y' h →
      is-cartesian-arrow B (first x) (first y') (\ t → first (h t)) P
        (second x) (second y') (\ t → second (h t)) in
    let path := eq-iso-is-rezk E rezk-E x y i in
    let cartesian-path := ind-path E x
      (\ y' p → cartesian y' (hom-eq E x y' p))
      (is-cartesian-identity B P inner-P (first x) (second x)) y path in
    transport (hom E x y) (cartesian y) (hom-eq E x y path) (first i)
      (compute-first-iso-eq-eq-iso-is-rezk E rezk-E x y i) cartesian-path
```
