# Composition of dependent arrow correspondences

Over a fixed base triangle, compose a pair of dependent edges through
a variable object in the middle fiber. The homotopy fiber over a
specified diagonal edge is equivalent to its type of factorizations.
If the family is cocartesian, restricting along the composition map
therefore gives an equivalence on maps to every discrete type.
The type of diagonal edges is itself discrete. This gives its
universal property as the discrete reflection of the type of pairs,
the fixed-endpoint form of the coend test for composition of
correspondences. See
[Lurie, Higher Algebra, Remark B.3.3](https://www.math.ias.edu/~lurie/papers/HA.pdf)
and the discrete-completion condition in
[Bardomiano Martínez, §5.2.2](https://doi.org/10.1017/S0960129525100339).
The theorem here proves that condition for cocartesian families.

```rzk
#lang rzk-1

#section compose-dependent-correspondences

#variable funext : FunExt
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

#def dependent-arrow-pairs uses (B P a b c u v x z)
  : U
  := Σ (y : P b) , Σ (_ : dhom B a b u P x y) , dhom B b c v P y z

#def dependent-arrow-pair-composite uses (B P inner-P a b c u v w base x z)
  : dependent-arrow-pairs → dhom B a c w P x z
  :=
    \ (y , (f , g)) → first (first
      (is-contr-dependent-composites-over-triangle B P inner-P a b c u v w base x y z f g))

#def equiv-fiber-of-dependent-composition-to-factorizations
  uses (B P inner-P a b c u v w base x z)
  ( h : dhom B a c w P x z)
  : Equiv
      (fib dependent-arrow-pairs (dhom B a c w P x z) dependent-arrow-pair-composite h)
      (dependent-arrow-factorizations B P a b c u v w base x z h)
  :=
    let D : U := dhom B a c w P x z in
    let triangles : dependent-arrow-pairs → D → U := \ (y , (f , g)) →
      dhom2 B a b c u v w base P x y z f g in
    let equiv-triangle : (i : dependent-arrow-pairs) → Equiv (dependent-arrow-pair-composite i = h) (triangles i h) :=
      \ (y , (f , g)) →
        let i : dependent-arrow-pairs := (y , (f , g)) in
        let contr := is-contr-dependent-composites-over-triangle B P inner-P a b c u v w base x y z f g in
        let k : D := dependent-arrow-pair-composite i in
        let from-path : (r : D) → (k = r) → triangles i r :=
          \ r p → transport D (triangles i) k r p (second (first contr)) in
        (from-path h , are-equiv-from-paths-is-contr-total D k (triangles i) from-path contr h) in
    let Y : U := Σ (i : dependent-arrow-pairs) , triangles i h in
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let join : Y → X := \ ((y , (f , g)) , T) → (y , (f , (g , T))) in
    let split : X → Y := \ (y , (f , (g , T))) → ((y , (f , g)) , T) in
    equiv-comp (fib dependent-arrow-pairs D dependent-arrow-pair-composite h) Y X
      (total-equiv-family-of-equiv dependent-arrow-pairs (\ i → dependent-arrow-pair-composite i = h)
        (\ i → triangles i h) equiv-triangle)
      (join , ((split , \ _ → refl) , (split , \ _ → refl)))

#def is-discrete-reflection-of-dependent-arrow-pairs
  uses (funext extext B P inner-P a b c u v w base x z)
  ( lifts : has-cocartesian-lifts B P)
  : is-discrete-reflection dependent-arrow-pairs (dhom B a c w P x z) dependent-arrow-pair-composite
  :=
    let X : U := dependent-arrow-pairs in
    let D : U := dhom B a c w P x z in
    let compose : X → D := dependent-arrow-pair-composite in
    let (y , (lift-w , cocart-w)) := lifts a c w x in
    let H : U := hom (P c) y z in
    let from-hom : Equiv H D :=
      hom-equiv-from-cocartesian-lift B P inner-P a c w x y z lift-w cocart-w in
    let fiber-weakly-contr : (h : D) → is-weakly-contractible (fib X D compose h) :=
      \ h S discrete-S →
        let F : U := dependent-arrow-factorizations B P a b c u v w base x z h in
        let lift-u := lifts a b u x in
        let center := factorization-through-chosen-cocartesian-arrow B P a b c u v w base x z h lift-u in
        let initial := is-initial-factorization-through-chosen-cocartesian-arrow
          extext B P inner-P a b c u v w base x z h lift-u in
        is-weakly-contractible-from-equivalence funext (fib X D compose h) F
          (equiv-fiber-of-dependent-composition-to-factorizations h)
          (is-weakly-contractible-has-initial-object funext F center initial) S discrete-S in
    ( equiv-preserve-discreteness extext D H (inv-equiv H D from-hom)
        (is-discrete-hom-is-segal (P c) (second inner-P c) y z)
    , \ S discrete-S → is-equiv-restrict-sections-from-constant-equivalences funext X D compose
        (\ _ → S) (fib X D compose)
        (\ h → fiber-weakly-contr h S discrete-S)
        (\ i → (i , refl))
        (\ rho _ (i , _) → rho i)
        (\ _ _ → refl)
        (\ section h (i , p) → ap D S (compose i) h section p))

#end compose-dependent-correspondences
```
