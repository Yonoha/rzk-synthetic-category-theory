# Adjunctions induced by postcomposition

A transposing adjunction between `A` and `B` induces a transposing adjunction between `X → A` and `X → B` by postcomposition. The transposing equivalence is obtained by taking components, applying the original equivalence at each component, and assembling the components into a natural transformation. This formalizes the transposing-adjunction case of [Gratzer–Weinberger–Buchholtz, Lemma 4.13 (v4)](https://arxiv.org/pdf/2501.13229v4#page=27).

```rzk
#lang rzk-1

#assume funext : FunExt

#def is-transposing-adj-postcomp uses (funext)
  ( X A B : U)
  ( f : A → B)
  ( u : B → A)
  ( is-adj-f-u : is-transposing-adj A B f u)
  : is-transposing-adj (X → A) (X → B)
      ( \ g x → f (g x))
      ( \ h x → u (h x))
  :=
    \ g h →
      equiv-triple-comp
        ( hom (X → B) (\ x → f (g x)) h)
        ( (x : X) → hom B (f (g x)) (h x))
        ( (x : X) → hom A (g x) (u (h x)))
        ( hom (X → A) g (\ x → u (h x)))
        ( equiv-components-nat-trans X (\ _ → B) (\ x → f (g x)) h)
        ( equiv-function-equiv-family funext X
            ( \ x → hom B (f (g x)) (h x))
            ( \ x → hom A (g x) (u (h x)))
            ( \ x → is-adj-f-u (g x) (h x)))
        ( inv-equiv
            ( hom (X → A) g (\ x → u (h x)))
            ( (x : X) → hom A (g x) (u (h x)))
            ( equiv-components-nat-trans X (\ _ → A) g (\ x → u (h x))))
```
