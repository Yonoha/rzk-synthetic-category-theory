# Descent from Rezk tests on representable transport fibers

Testing each transport fiber against Rezk types that become
contractible on the horn suffices to recover the full mapping
comparison at every Rezk target. It supplies both inputs of the
descent criterion in §96. Weak contractibility follows by
testing discrete types, and existence of fillers follows from
the pushout comparison on maps.

The uniform pointwise tests have a counterexample in the standard
bisimplicial-set interpretation, as explained in
[§99b](99b-limit-of-pointwise-transport-tests.rzk.md).

```rzk
#lang rzk-1

#def has-rezk-transport-fiber-tests-for-representables
  ( B : U)
  ( seg-B : is-segal B)
  : U
  :=
    (a : B) → (base : Δ² → B) → (p : Δ²) → (x : hom B a (base p)) →
      (D : U) → is-rezk D → ((r : realised-inner-horn-membership p) → is-contr D) →
        is-weakly-contractible-for
          (fib (hom B a (base (0₂ , 0₂))) (hom B a (base p))
            (initial-vertex-postcomposition-for-representable B seg-B a base p) x) D

#def representable-comparison-fiber-constant-maps-into-rezk-from-transport-fiber-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( tests : has-rezk-transport-fiber-tests-for-representables B seg-B)
  ( a : B)
  ( base : Δ² → B)
  ( S : U)
  ( rezk-S : is-rezk S)
  : let P : B → U := hom B a in
    let cov-P := is-covariant-representable-is-segal B seg-B a in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let T := triangle-dependent-shape-total B P base in
    let compare := compare-covariant-triangle-pushout extext B P cov-P base in
    (z : T) → is-weakly-contractible-for (fib Q T compare z) S
  :=
    let P : B → U := hom B a in
    let cov-P := is-covariant-representable-is-segal B seg-B a in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let T := triangle-dependent-shape-total B P base in
    let compare := compare-covariant-triangle-pushout extext B P cov-P base in
    let H := horn-dependent-shape-total B P base in
    let incl := horn-to-triangle-dependent-shape-total B P base in
    ind-dependent-shape-total (2 × 2) Δ² (\ p → P (base p))
      (\ z → is-weakly-contractible-for (fib Q T compare z) S)
      (\ p x →
        let z := shape-total-point (2 × 2) Δ² (\ q → P (base q)) p x in
        let L := fib (constant-triangle-total B P base) T (comparison-from-constant-triangle extext B P cov-P base) z in
        let R := fib H T incl z in
        let L' := fib (P (base (0₂ , 0₂))) (P (base p))
          (initial-vertex-postcomposition-for-representable B seg-B a base p) x in
        let R' := realised-inner-horn-membership p in
        let left-equiv := equiv-constant-leg-fiber-and-representable-postcomposition-fiber extext B seg-B a base p x in
        let right-equiv := equiv-horn-leg-fiber-and-realised-membership-at-a-point B P base p x in
        let join-equiv := equiv-fiber-of-covariant-triangle-comparison-and-join extext B P cov-P base funext z in
        let join-tests := second (iff-rezk-join-tests-and-tests-contractible-on-right funext extext L R
          (is-prop-fiber-of-shape-total-horn-inclusion B P base z))
          (\ D rezk-D collapse →
            is-weakly-contractible-for-from-equivalence funext L L' D left-equiv
              (tests a base p x D rezk-D (\ r → collapse (first (inv-equiv R R' right-equiv) r)))) in
        is-weakly-contractible-for-from-equivalence funext (fib Q T compare z) (homotopy-join L R) S
          join-equiv (join-tests S rezk-S))

#def has-rezk-target-tests-from-rezk-transport-fiber-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( tests : has-rezk-transport-fiber-tests-for-representables B seg-B)
  : has-rezk-target-tests-for-covariant-representables extext B seg-B
  :=
    \ a base →
      let P : B → U := hom B a in
      let cov-P := is-covariant-representable-is-segal B seg-B a in
      let Q := covariant-triangle-pushout extext B P cov-P base in
      let T := triangle-dependent-shape-total B P base in
      let k := compare-covariant-triangle-pushout extext B P cov-P base in
      let compare := \ (S : U) (rezk-S : is-rezk S) (z : T) →
        representable-comparison-fiber-constant-maps-into-rezk-from-transport-fiber-tests
          funext extext B seg-B tests a base S rezk-S z in
      ( \ z D disc-D → compare D (is-rezk-is-discrete extext D disc-D) z
      , \ S rezk-S boundary →
          let map-equiv := second (iff-horn-restriction-and-covariant-pushout-comparison funext extext B P cov-P base S (first rezk-S))
            (is-equiv-precomposition-from-constant-maps-on-fibers funext Q T S k (compare S rezk-S)) in
          first (second (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P base funext)
            map-equiv boundary))
```
