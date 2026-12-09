# Rzk Formalizations

An AI-assisted formalization project for synthetic $(\infty,1)$-category theory
in [Rzk](https://github.com/rzk-lang/rzk). It builds on simplicial homotopy type
theory and develops reusable proofs of standard results in higher category
theory.

Start with [pointwise limits in functor types](src/categories/03-pointwise-limits.rzk.md).
Given a right adjoint to the constant $I$-diagram functor in $C$, the
formalization constructs a limit cone in $\operatorname{Fun}(D,C)$ and proves
that evaluation at each $d\in D$ gives the limit cone induced by the original
adjunction's counit. The proof file records the hypotheses, the Rzk declaration
names, and the corresponding results in the literature.

## Current formalizations

- [Final objects in function types](src/categories/01-final-objects.rzk.md)
- [Adjunctions induced by postcomposition](src/categories/02-adjunctions.rzk.md)
- [Pointwise limits in functor types](src/categories/03-pointwise-limits.rzk.md)

## Typechecking

Clone this repository with its submodule and install
[Rzk v0.11.4](https://github.com/rzk-lang/rzk/releases/tag/v0.11.4).

```sh
git clone --recurse-submodules https://github.com/Yonoha/rzk-synthetic-category-theory.git
cd rzk-synthetic-category-theory
rzk typecheck
```

For an existing checkout, run `git submodule update --init` before typechecking.
The [sHoTT](https://github.com/rzk-lang/sHoTT) dependency is pinned to a commit
and loaded before the project's modules through [rzk.yaml](rzk.yaml).
[GitHub Actions](https://github.com/Yonoha/rzk-synthetic-category-theory/actions/workflows/typecheck.yml)
runs the same project typecheck on pushes and pull requests.

## Next milestone: pointwise right Kan extensions

The planned theorem concerns a functor $u:A\to B$ between small synthetic
$(\infty,1)$-categories and a target $C$ with the required small limits. Construct
a right adjoint $\operatorname{Ran}_u$ to precomposition
$u^*:\operatorname{Fun}(B,C)\to\operatorname{Fun}(A,C)$ and prove the pointwise
formula

$$
(\operatorname{Ran}_u F)(b)
\simeq \lim_{(a,\,b\to u(a))\in(b\downarrow u)}F(a)
\qquad (F:A\to C,\ b\in B).
$$

The proof should construct the comma categories $(b\downarrow u)$ and
their projections to $A$, assemble the limit cones as $b$ varies, and
verify that their induced counit satisfies the adjunction's universal
property. The case $u:A\to 1$ should recover the existing limit
construction and its cone for the relevant diagram shape. The formal
statement will record the size and type-theoretic assumptions used.
[Gratzer–Weinberger–Buchholtz, v4, Theorem 5.4](https://arxiv.org/pdf/2501.13229v4#page=30)

## Citation

To cite a formalization, cite *Rzk Formalizations* by Keima Akasaka and include
the full commit SHA of the version used. A permalink to the relevant proof
file or declaration identifies the result precisely. The
[citation metadata](CITATION.cff) provides the repository citation. For a
specific theorem, also cite the mathematical sources given in its proof file.

## Working with AI

Record the mathematical statement, its source, and its assumptions in the
literate Rzk file. AI can help explore proof strategies, find existing lemmas,
and draft and revise proof terms. Review the formal statement against the
intended mathematics, and run `rzk typecheck` before committing a proof as
complete.

## Contact

For questions about this project, contact Keima Akasaka at
[quasi.cosmoi@gmail.com](mailto:quasi.cosmoi@gmail.com).

## License

Code and documentation authored in this repository are released under the
[MIT License](LICENSE). sHoTT is maintained separately and referenced as a
pinned Git submodule.
