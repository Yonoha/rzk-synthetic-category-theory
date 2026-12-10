# A limitation of pointwise transport-fiber tests

The tests in §98 and §99 are sufficient conditions for the horn
comparison. They are stronger than the comparison. The horn
membership proposition itself is a discrete test target. Testing
against it implies that a triangle point lies on the horn whenever
all arrows from its label back to the initial label imply horn
membership.

```rzk
#lang rzk-1

#def is-prop-realised-inner-horn-membership
  ( p : Δ²)
  : is-prop (realised-inner-horn-membership p)
  :=
    let z := realised-shape-point (2 × 2) Δ² p in
    let H := realised-inner-horn in
    let T := realised-triangle in
    let incl := realised-inner-horn-inclusion in
    let F := fib H T incl z in
    let M := realised-inner-horn-membership p in
    let e := inv-equiv F M (equiv-realised-inner-horn-membership-and-fiber p) in
    is-prop-is-retract-of-is-prop M F (first e , first (second e))
      (is-prop-fib-is-emb H T incl is-emb-realised-inner-horn-inclusion z)

#def realised-inner-horn-membership-from-discrete-transport-fiber-tests
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( tests : has-discrete-transport-fiber-tests-for-representables B seg-B)
  ( base : Δ² → B)
  ( p : Δ²)
  ( detects-horn : hom B (base p) (base (0₂ , 0₂)) → realised-inner-horn-membership p)
  : realised-inner-horn-membership p
  :=
    let a := base p in
    let D := realised-inner-horn-membership p in
    let F := fib (hom B a (base (0₂ , 0₂))) (hom B a a)
      (initial-vertex-postcomposition-for-representable B seg-B a base p) (id-hom B a) in
    let contr-D := is-contr-is-inhabited-is-prop D (is-prop-realised-inner-horn-membership p) in
    let disc-D : is-discrete D :=
      \ x y → is-discrete-is-contr extext D (contr-D x) x y in
    let test := tests a base p (id-hom B a) D disc-D contr-D in
    section-is-equiv D (F → D) (constant F D) test (\ lift → detects-horn (first lift))

#def has-discrete-transport-fiber-tests-from-rezk-transport-fiber-tests
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( tests : has-rezk-transport-fiber-tests-for-representables B seg-B)
  : has-discrete-transport-fiber-tests-for-representables B seg-B
  :=
    \ a base p x D disc-D →
      tests a base p x D (is-rezk-is-discrete extext D disc-D)
```

## Counterexample in the bisimplicial-set interpretation

Use the discrete simplicial space on the nerve of the ordered
category $[2]$ as $B$, and use the identity simplex as the base
triangle. It is Rezk because composition in the nerve is unique and
the only isomorphisms in $[2]$ are identities. Work over the generic
point $p : \Delta^2$. In this context an arrow from $p$ to $0$
exists on precisely the vertex-$0$ subobject. In more detail, over a
generalized simplex $u : [n] \to [2]$, such an arrow is a natural
transformation from $u$ to the constant functor with value $0$. It
exists precisely when $u$ is constant at $0$.

The vertex-$0$ subobject lies in the inner horn, so these arrows
supply the hypothesis `detects-horn` in the Rzk implication above.
Its conclusion would give a section of the inner-horn subobject of
$\Delta^2$ over the identity 2-simplex. The identity 2-simplex does
not factor through this horn. Consequently the pointwise tests
cannot hold uniformly, even for discrete test targets. Here the
realised shapes are interpreted as the corresponding spatially
discrete shape objects, with the interpretation of shapes from
[Riehl–Shulman, Appendix A.2](https://arxiv.org/pdf/1705.07442#page=66).

The whole-horn mapping comparison used in
[§96](96-rezk-target-criteria-for-cocartesian-descent.rzk.md) is
formulated directly as restriction on maps into a fixed Rezk type.
The argument above concerns the stronger tests on individual fibers.
