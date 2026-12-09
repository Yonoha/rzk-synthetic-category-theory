# Rzk Formalizations

An AI-assisted formalization project in [Rzk](https://github.com/rzk-lang/rzk),
starting with synthetic higher category theory. The project develops reusable
definitions and proofs in simplicial homotopy type theory and provides a place
to formalize results from papers and ongoing research.

## Current formalizations

- [Final objects in function types](src/categories/01-final-objects.rzk.md)
- [Adjunctions induced by postcomposition](src/categories/02-adjunctions.rzk.md)
- [Pointwise limits in functor types](src/categories/03-pointwise-limits.rzk.md)

The first line of development concerns adjunctions and pointwise limits.
Related results in synthetic category theory and type theory can be added as
separate modules.

## Typechecking

Clone this repository with its submodule and install
[Rzk v0.11.4](https://github.com/rzk-lang/rzk/releases/tag/v0.11.4).

```sh
git clone --recurse-submodules https://github.com/Yonoha/rzk-formalizations.git
cd rzk-formalizations
rzk typecheck
```

For an existing checkout, run `git submodule update --init` before typechecking.
The [sHoTT](https://github.com/rzk-lang/sHoTT) dependency is pinned to a commit
and loaded before the project's modules through [rzk.yaml](rzk.yaml).

## Working with AI

Record the mathematical statement, its source, and its assumptions in the
literate Rzk file. AI can help explore proof strategies, find existing lemmas,
and draft and revise proof terms. Review the formal statement against the
intended mathematics, and run `rzk typecheck` before committing a proof as
complete.
