# Discrete tests for representable transport fibers

At a triangle point the horn leg of the comparison has fiber
the proposition that the point lies on the horn. The constant
leg has fiber the space of preimages under covariant transport
from the initial vertex. For a covariant representable this
transport is postcomposition. The two computations and the
join criterion of §97 give a test for weak contractibility
entirely in terms of this postcomposition fiber.

The uniform pointwise tests have a counterexample in the standard
bisimplicial-set interpretation, as explained in
[§99b](99b-limit-of-pointwise-transport-tests.rzk.md).

```rzk
#lang rzk-1

#def chosen-section-at-point-is-covariant-transport
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( x : P (base (0₂ , 0₂)))
  ( (t , s) : Δ²)
  : chosen-section-of-covariant-triangle extext B P cov-P base x (t , s) =_{P (base (t , s))}
      first (first (cov-P (base (0₂ , 0₂)) (base (t , s)) (triangle-arrow-from-first-vertex B base (t , s)) x))
  :=
    let a := base (0₂ , 0₂) in
    let b := base (t , s) in
    let u := triangle-arrow-from-first-vertex B base (t , s) in
    let Lift := dhom-from B a b u P x in
    let h := chosen-section-of-covariant-triangle extext B P cov-P base x in
    let given : Lift :=
      ( h (t , s)
      , \ r → recOR (r ≤ s ↦ h (r , r), s ≤ r ∧ r ≤ t ↦ h (r , s), t ≤ r ↦ h (t , s))) in
    let contraction := cov-P a b u x in
    ap Lift (P b) given (first contraction) (\ l → first l)
      (all-elements-equal-is-contr Lift contraction given (first contraction))

#def is-covariant-representable-transport-is-postcomposition
  ( B : U)
  ( seg-B : is-segal B)
  ( a x y : B)
  ( u : hom B a x)
  ( v : hom B x y)
  : first (first (is-covariant-representable-is-segal B seg-B a x y v u)) =
      comp-is-segal B seg-B a x y u v
  :=
    let P : B → U := hom B a in
    let Lift := dhom-from B x y v P u in
    let w := comp-is-segal B seg-B a x y u v in
    let triangle := witness-comp-is-segal B seg-B a x y u v in
    let given : Lift := (w , \ r q → triangle (q , inf q r)) in
    let contraction := is-covariant-representable-is-segal B seg-B a x y v u in
    ap Lift (hom B a y) (first contraction) given (\ l → first l) (second contraction given)

#def initial-vertex-postcomposition-for-representable
  ( B : U)
  ( seg-B : is-segal B)
  ( a : B)
  ( base : Δ² → B)
  ( p : Δ²)
  : hom B a (base (0₂ , 0₂)) → hom B a (base p)
  :=
    \ u → comp-is-segal B seg-B a (base (0₂ , 0₂)) (base p) u (triangle-arrow-from-first-vertex B base p)

#def equiv-constant-leg-fiber-and-representable-postcomposition-fiber
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( a : B)
  ( base : Δ² → B)
  ( p : Δ²)
  ( x : hom B a (base p))
  : Equiv
      (let P : B → U := hom B a in
       let cov-P := is-covariant-representable-is-segal B seg-B a in
       fib (constant-triangle-total B P base) (triangle-dependent-shape-total B P base)
         (comparison-from-constant-triangle extext B P cov-P base)
         (shape-total-point (2 × 2) Δ² (\ q → P (base q)) p x))
      (fib (hom B a (base (0₂ , 0₂))) (hom B a (base p))
        (initial-vertex-postcomposition-for-representable B seg-B a base p) x)
  :=
    let P : B → U := hom B a in
    let cov-P := is-covariant-representable-is-segal B seg-B a in
    let C := P (base (0₂ , 0₂)) in
    let E := P (base p) in
    let chosen : C → E := \ u → chosen-section-of-covariant-triangle extext B P cov-P base u p in
    let post := initial-vertex-postcomposition-for-representable B seg-B a base p in
    let agreement : (u : C) → post u = chosen u :=
      \ u →
        let along := first (first (cov-P (base (0₂ , 0₂)) (base p) (triangle-arrow-from-first-vertex B base p) u)) in
        rev E (chosen u) (post u)
          (concat E (chosen u) along (post u)
            (chosen-section-at-point-is-covariant-transport extext B P cov-P base u p)
            (is-covariant-representable-transport-is-postcomposition B seg-B a (base (0₂ , 0₂)) (base p) u
              (triangle-arrow-from-first-vertex B base p))) in
    let T := triangle-dependent-shape-total B P base in
    let Left := fib (constant-triangle-total B P base) T (comparison-from-constant-triangle extext B P cov-P base)
      (shape-total-point (2 × 2) Δ² (\ q → P (base q)) p x) in
    let square : Equiv-of-maps C E chosen C E post :=
      (((identity C , identity E) , agreement) , (is-equiv-identity C , is-equiv-identity E)) in
    equiv-comp Left (fib C E chosen x) (fib C E post x)
      (equiv-constant-leg-fiber-and-transport-fiber-at-a-point extext B P cov-P base p x)
      (Equiv-of-fibers-Equiv-of-maps C E chosen C E post square x)
```

## The test at an ordinary triangle point

The membership proposition appears only as a condition on the
target of the test. The domain of every test map is the fiber of
postcomposition by the arrow from the initial vertex.

```rzk
#def is-weakly-contractible-for-from-equivalence
  ( funext : FunExt)
  ( A B D : U)
  ( e : Equiv A B)
  ( test : is-weakly-contractible-for B D)
  : is-weakly-contractible-for A D
  :=
    is-equiv-comp D (B → D) (A → D) (constant B D) test
      (\ h a → h (first e a))
      (is-equiv-dependent-precomposition funext A B (first e) (second e) (\ _ → D))

#def iff-weakly-contractible-representable-comparison-fiber-and-discrete-transport-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( a : B)
  ( base : Δ² → B)
  ( p : Δ²)
  ( x : hom B a (base p))
  : let P : B → U := hom B a in
    let cov-P := is-covariant-representable-is-segal B seg-B a in
    let z := shape-total-point (2 × 2) Δ² (\ q → P (base q)) p x in
    iff (is-weakly-contractible (fib (covariant-triangle-pushout extext B P cov-P base)
          (triangle-dependent-shape-total B P base) (compare-covariant-triangle-pushout extext B P cov-P base) z))
        ((D : U) → is-discrete D → ((r : realised-inner-horn-membership p) → is-contr D) →
          is-weakly-contractible-for
            (fib (P (base (0₂ , 0₂))) (P (base p)) (initial-vertex-postcomposition-for-representable B seg-B a base p) x) D)
  :=
    let P : B → U := hom B a in
    let cov-P := is-covariant-representable-is-segal B seg-B a in
    let T := triangle-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let z := shape-total-point (2 × 2) Δ² (\ q → P (base q)) p x in
    let F := fib Q T (compare-covariant-triangle-pushout extext B P cov-P base) z in
    let L := fib (constant-triangle-total B P base) T (comparison-from-constant-triangle extext B P cov-P base) z in
    let H := horn-dependent-shape-total B P base in
    let R := fib H T (horn-to-triangle-dependent-shape-total B P base) z in
    let L' := fib (P (base (0₂ , 0₂))) (P (base p)) (initial-vertex-postcomposition-for-representable B seg-B a base p) x in
    let R' := realised-inner-horn-membership p in
    let left-equiv : Equiv L L' := equiv-constant-leg-fiber-and-representable-postcomposition-fiber extext B seg-B a base p x in
    let right-equiv : Equiv R R' := equiv-horn-leg-fiber-and-realised-membership-at-a-point B P base p x in
    let join-equiv : Equiv F (homotopy-join L R) := equiv-fiber-of-covariant-triangle-comparison-and-join extext B P cov-P base funext z in
    let test-join := iff-weakly-contractible-join-and-tests-contractible-on-right funext extext L R
      (is-prop-fiber-of-shape-total-horn-inclusion B P base z) in
    ( \ weak D disc-D collapse →
        let weak-join : is-weakly-contractible (homotopy-join L R) := \ V disc-V →
          is-weakly-contractible-from-equivalence funext (homotopy-join L R) F
            (inv-equiv F (homotopy-join L R) join-equiv) weak V disc-V in
        is-weakly-contractible-for-from-equivalence funext L' L D (inv-equiv L L' left-equiv)
          (first test-join weak-join D disc-D (\ r → collapse (first right-equiv r)))
    , \ tests V disc-V →
        is-weakly-contractible-from-equivalence funext F (homotopy-join L R) join-equiv
          (second test-join (\ D disc-D collapse →
            is-weakly-contractible-for-from-equivalence funext L L' D left-equiv
              (tests D disc-D (\ r → collapse (first (inv-equiv R R' right-equiv) r))))) V disc-V)
```

## Applying the tests to descent

To produce the Rezk-target descent criterion, the tests on
ordinary shape points suffice. The eliminator of the realised
dependent shape extends the proof to every comparison fiber.

```rzk
#def has-discrete-transport-fiber-tests-for-representables
  ( B : U)
  ( seg-B : is-segal B)
  : U
  :=
    (a : B) → (base : Δ² → B) → (p : Δ²) → (x : hom B a (base p)) →
      (D : U) → is-discrete D → ((r : realised-inner-horn-membership p) → is-contr D) →
        is-weakly-contractible-for
          (fib (hom B a (base (0₂ , 0₂))) (hom B a (base p))
            (initial-vertex-postcomposition-for-representable B seg-B a base p) x) D

#def has-rezk-target-tests-from-discrete-transport-fiber-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( tests : has-discrete-transport-fiber-tests-for-representables B seg-B)
  ( fill : (a : B) → (base : Δ² → B) → (S : U) → is-rezk S →
      (boundary : (p : Λ) → hom B a (base p) → S) →
        (p : Δ²) → (hom B a (base p) → S) [Λ p ↦ boundary p])
  : has-rezk-target-tests-for-covariant-representables extext B seg-B
  :=
    \ a base →
      let P : B → U := hom B a in
      let cov-P := is-covariant-representable-is-segal B seg-B a in
      let T := triangle-dependent-shape-total B P base in
      let Q := covariant-triangle-pushout extext B P cov-P base in
      let k := compare-covariant-triangle-pushout extext B P cov-P base in
      ( ind-dependent-shape-total (2 × 2) Δ² (\ p → P (base p))
          (\ z → is-weakly-contractible (fib Q T k z))
          (\ p x → second (iff-weakly-contractible-representable-comparison-fiber-and-discrete-transport-tests
            funext extext B seg-B a base p x) (tests a base p x))
      , fill a base)
```
