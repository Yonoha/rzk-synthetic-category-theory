# Contravariance of the actual representable pullback cone family

The codomain-endpoint dual of the transport-fiber argument applies to
maps of contravariant families. Contravariance is also closed under the
dependent sum over a contravariant family. Together these statements show
that the actual pullback cone family of an arbitrary Segal cospan is
contravariant, before choosing its representing object. See Riehl–Shulman
§§8–9 and Cnossen Definition 1.3.13.

```rzk
#lang rzk-1

#def is-right-fibration-total-map-between-contravariant-families
  ( A : U)
  ( P Q : A → U)
  ( contra-P : is-contravariant A P)
  ( contra-Q : is-contravariant A Q)
  ( map : (a : A) → P a → Q a)
  : is-right-fibration (total-type A P) (total-type A Q) (total-map A P Q map)
  :=
    let E := total-type A P in
    let F := total-type A Q in
    is-right-orthogonal-right-cancel-to-shape 2 Δ¹ (\ t → t ≡ 1₂)
      E F A (total-map A P Q map) (\ (a , _) → a)
      (is-right-fibration-is-naive-right-fibration F A (\ (a , _) → a)
        (is-naive-right-fibration-is-contravariant A Q contra-Q))
      (is-right-fibration-is-naive-right-fibration E A (\ (a , _) → a)
        (is-naive-right-fibration-is-contravariant A P contra-P))

#def is-contravariant-fibers-of-right-fibration
  ( funext : FunExt)
  ( extext : ExtExt)
  ( E B : U)
  ( p : E → B)
  ( right-p : is-right-fibration E B p)
  : is-contravariant B (fib E B p)
  :=
    let F := total-type B (fib E B p) in
    let q : F → B := \ (b , _) → b in
    let graph := equiv-sum-of-fibers-domain E B p in
    let square : Equiv-of-maps E B p F B q :=
      (((first graph , identity B) , \ _ → refl) , (second graph , is-equiv-identity B)) in
    let right-q := is-right-orthogonal-equiv-to-shape' extext funext
      2 Δ¹ (\ t → t ≡ 1₂) E B p F B q square right-p in
    is-contravariant-is-naive-right-fibration B (fib E B p)
      (is-naive-right-fibration-is-right-fibration F B q right-q)

#def is-contravariant-fiberwise-fibers-over-total-type
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( P Q : A → U)
  ( contra-P : is-contravariant A P)
  ( contra-Q : is-contravariant A Q)
  ( map : (a : A) → P a → Q a)
  : is-contravariant (total-type A Q) (\ (a , y) → fib (P a) (Q a) (map a) y)
  :=
    let E := total-type A P in
    let F := total-type A Q in
    let f := total-map A P Q map in
    let C : F → U := fib E F f in
    let D : F → U := \ (a , y) → fib (P a) (Q a) (map a) y in
    let e : (w : F) → Equiv (D w) (C w) := equiv-fib-total-map-fib-fiberwise A P Q map in
    let contra-C := is-contravariant-fibers-of-right-fibration funext extext E F f
      (is-right-fibration-total-map-between-contravariant-families A P Q contra-P contra-Q map) in
    is-contravariant-has-unique-fixed-codomain-lifts F D
      (\ x y v d →
        let S := (t : Δ¹) → D (v t) [t ≡ 1₂ ↦ d] in
        let T := (t : Δ¹) → C (v t) [t ≡ 1₂ ↦ first (e y) d] in
        is-contr-equiv-is-contr' S T
          (equiv-extensions-equiv extext 2 Δ¹ (\ t → t ≡ 1₂)
            (\ t → D (v t)) (\ t → C (v t)) (\ t → e (v t)) (\ _ → d))
          (has-unique-fixed-codomain-lifts-is-contravariant F C contra-C x y v (first (e y) d)))

#def is-contravariant-sum-over-contravariant-family
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( P : A → U)
  ( Q : total-type A P → U)
  ( contra-P : is-contravariant A P)
  ( contra-Q : is-contravariant (total-type A P) Q)
  : is-contravariant A (\ a → Σ (p : P a) , Q (a , p))
  :=
    let B := total-type A P in
    let C := total-type B Q in
    let R := \ (a : A) → Σ (p : P a) , Q (a , p) in
    let D := total-type A R in
    let p : B → A := \ (a , _) → a in
    let q : C → B := \ (b , _) → b in
    let r : D → A := \ (a , _) → a in
    let right-p := is-right-fibration-is-naive-right-fibration B A p
      (is-naive-right-fibration-is-contravariant A P contra-P) in
    let right-q := is-right-fibration-is-naive-right-fibration C B q
      (is-naive-right-fibration-is-contravariant B Q contra-Q) in
    let forward : C → D := \ ((a , u) , v) → (a , (u , v)) in
    let backward : D → C := \ (a , (u , v)) → ((a , u) , v) in
    let forward-equiv := is-equiv-has-inverse C D forward
      (backward , ((\ ((a , u) , v) → refl) , (\ (a , (u , v)) → refl))) in
    let comparison : Equiv-of-maps C A (comp C B A p q) D A r :=
      (((forward , identity A) , \ ((a , u) , v) → refl) , (forward-equiv , is-equiv-identity A)) in
    let right-pq := is-right-orthogonal-comp-to-shape 2 Δ¹ (\ t → t ≡ 1₂) C B A q p right-q right-p in
    let right-r := is-right-orthogonal-equiv-to-shape' extext funext
      2 Δ¹ (\ t → t ≡ 1₂) C A (comp C B A p q) D A r comparison right-pq in
    is-contravariant-is-naive-right-fibration A R
      (is-naive-right-fibration-is-right-fibration D A r right-r)

#def is-contravariant-pullback-hom-cones
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x z y : A)
  ( f : hom A x y)
  ( g : hom A z y)
  : is-contravariant A (pullback-hom-cones A seg-A x z y f g)
  :=
    let D := \ (t : A) → hom A t x in
    let V := \ (t : A) → hom A t y in
    let W := \ (t : A) → hom A t z in
    let post-f := \ (t : A) → postcomp-is-segal A seg-A x y f t in
    let post-g := \ (t : A) → postcomp-is-segal A seg-A z y g t in
    let over-W := total-type A W in
    let over-V := total-type A V in
    let fiber-over-V := \ ((t , b) : over-V) → fib (D t) (V t) (post-f t) b in
    let onto-V : over-W → over-V := \ ((t , c) : over-W) → (t , post-g t c) in
    let contra-D := is-contravariant-representable-is-segal A seg-A x in
    let contra-V := is-contravariant-representable-is-segal A seg-A y in
    let contra-W := is-contravariant-representable-is-segal A seg-A z in
    let contra-fiber := is-contravariant-fiberwise-fibers-over-total-type funext extext A D V contra-D contra-V post-f in
    let contra-over-W := is-contravariant-substitution-is-contravariant over-V over-W
      fiber-over-V contra-fiber onto-V in
    is-contravariant-sum-over-contravariant-family funext extext A W
      (\ (v : over-W) → fiber-over-V (onto-V v)) contra-W contra-over-W
```
