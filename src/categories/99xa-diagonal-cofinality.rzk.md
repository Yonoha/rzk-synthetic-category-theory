# Diagonal cofinality for a fixed indexing type

For the diagonal sending an object of `C` to its constant `I`-diagram, the comma type under a diagram `F` is the type of cocones under `F`. The final-functor form of Quillen A therefore tests finality of this diagonal using weak contractibility against discrete targets. This is the synthetic fixed-shape form of the diagonal condition. Comparing it with cardinal-bounded filteredness of simplicial sets requires a comparison of the indexing shapes and their size bounds. [HTT Proposition 5.3.1.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406)

```rzk
#lang rzk-1

#def is-final-diagonal-iff-weakly-contractible-cocones
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I C : U)
  ( segal-C : is-segal C)
  : iff
      ( is-final-functor C (I → C) (constant I C))
      ( (F : I → C) → is-weakly-contractible (cocone I C F))
  := quillen-theorem-A-final funext extext C (I → C)
      ( is-segal-function-type funext I (\ _ → C) (\ _ → segal-C))
      ( constant I C)
```

A final object of `C` gives a final constant diagram. The point functor selecting the final object and its composite with the diagonal are final, so cancellation proves finality of the diagonal. This gives weak contractibility of each cocone type for arbitrary `I`. [HTT Remark 5.3.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=405)

```rzk
#def is-final-diagonal-has-final-object
  ( funext : FunExt)
  ( I C : U)
  ( c : C)
  ( final-c : is-final C c)
  : is-final-functor C (I → C) (constant I C)
  := is-final-functor-cancel-final-factor Unit C (I → C)
      ( constant Unit C c) (constant I C)
      ( is-final-functor-point-is-final funext C c final-c)
      ( is-final-functor-point-is-final funext (I → C) (constant I C c)
        ( is-final-constant-is-final funext I C c final-c))

#def is-weakly-contractible-cocone-has-final-object
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I C : U)
  ( segal-C : is-segal C)
  ( c : C)
  ( final-c : is-final C c)
  ( F : I → C)
  : is-weakly-contractible (cocone I C F)
  := first (is-final-diagonal-iff-weakly-contractible-cocones funext extext I C segal-C)
      ( \ P contravariant-P →
        is-final-diagonal-has-final-object funext I C c final-c P contravariant-P) F
```

In the slice at `c`, the identity of `c` is final. Restricting a cocone for a diagram on the function type along the resulting slice diagonal preserves and reflects its colimit property.

```rzk
#def is-colimit-iff-restrict-slice-diagonal-cocone-is-colimit
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I C D : U)
  ( segal-C : is-segal C)
  ( segal-D : is-segal D)
  ( c : C)
  ( H : (I → slice C c) → D)
  ( k : cocone (I → slice C c) D H)
  : iff
      ( is-initial (cocone (I → slice C c) D H) k)
      ( is-initial (cocone (slice C c) D (\ x → H (constant I (slice C c) x)))
        ( first k , \ t x → second k t (constant I (slice C c) x)))
  := is-colimit-iff-restrict-cocone-is-colimit-is-final extext
      ( slice C c) (I → slice C c) D segal-D (constant I (slice C c)) H
      ( is-final-diagonal-has-final-object funext I (slice C c)
        ( c , id-hom C c) (is-final-id-hom-is-segal C segal-C c)) k
```
