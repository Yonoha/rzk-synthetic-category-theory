# Final objects in function types

If `b` is final in `B`, the constant function with value `b` is final in `A → B`. The hom type into the constant function is equivalent to the dependent product of the corresponding hom types in `B`. Function extensionality makes this product contractible.

```rzk
#lang rzk-1

#def is-final-constant-is-final
  ( funext : FunExt)
  ( A B : U)
  ( b : B)
  ( is-final-b : is-final B b)
  : is-final (A → B) (constant A B b)
  :=
    \ f →
      is-contr-equiv-is-contr'
        ( hom (A → B) f (constant A B b))
        ( (a : A) → hom B (f a) b)
        ( equiv-components-nat-trans A (\ _ → B) f (constant A B b))
        ( weakfunext-funext funext A (\ a → hom B (f a) b)
            ( \ a → is-final-b (f a)))
```
