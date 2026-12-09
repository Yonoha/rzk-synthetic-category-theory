# Pointwise limits in functor types

Let the constant \(I\)-diagram functor into \(I\to C\) have a transposing right
adjoint \(R\). For a diagram \(F:I\to(D\to C)\), the limit constructed below
has value \(R(i\mapsto F(i)(d))\) at \(d:D\). Its cone evaluates to the
counit cone for the diagram \(i\mapsto F(i)(d)\), and both cones are terminal
in their respective cone types.

This is the fixed-shape limit case of
[Gratzer–Weinberger–Buchholtz, v4, Lemma 4.13 and Corollary 4.14](https://arxiv.org/pdf/2501.13229v4#page=27)
and of
[Cisinski–Cnossen–Walde, Lemma 7.3.1](https://animarium.org/synthetic-category-theory/section/limits-and-colimits/limits-and-colimits-in-functor-categories/index.html).
The construction takes the right adjoint to the diagonal as data for the
one shape \(I\). In the sHoTT formulation below, \(I\) and \(D\) are types.
The proof uses Segalness of \(C\), which is inherited by \(D\to C\).
Function extensionality supplies the induced adjunction and the Segal
condition for \(D\to C\). Extension extensionality is used to turn a
representing element into a terminal cone.

## The limit from the counit

The representing equivalence is the inverse transposition. In the existing
representability-to-limit construction, the cone is the image of the identity
on the representing object. Here this image is the counit of the adjunction
at the diagram.

```rzk
#lang rzk-1

#def limit-from-diagonal-adjunction
  ( extext : ExtExt)
  ( I C : U)
  ( is-segal-C : is-segal C)
  ( R : (I → C) → C)
  ( adj : is-transposing-adj C (I → C) (constant I C) R)
  ( F : I → C)
  : limit I C F
  :=
    limit-representing-element-family-cone extext I C is-segal-C F
      ( R F
      , \ c → inv-equiv
        ( family-cone I C F c)
        ( hom C c (R F))
        ( adj c F))
```

## The limit in the functor type

Exchanging the diagram and functor variables on a cone turns it into a
natural transformation between \(D\)-indexed families of \(I\)-diagrams.
Postcomposition with the diagonal and its right adjoint then gives the
representing equivalence.

```rzk
#def equiv-swap-cone-indices
  ( I D C : U)
  ( F : I → D → C)
  ( x : D → C)
  : Equiv
      ( family-cone I (D → C) F x)
      ( hom (D → I → C) (\ d → constant I C (x d)) (\ d i → F i d))
  :=
    ( \ α t d i → α t i d
    , ( ( \ β t i d → β t d i , \ _ → refl)
      , ( \ β t i d → β t d i , \ _ → refl)))

#def pointwise-limit
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I D C : U)
  ( is-segal-C : is-segal C)
  ( R : (I → C) → C)
  ( adj : is-transposing-adj C (I → C) (constant I C) R)
  ( F : I → D → C)
  : limit I (D → C) F
  :=
    let L : D → C := \ d → R (\ i → F i d) in
    limit-representing-element-family-cone
      extext I (D → C) (is-segal-function-type funext D (\ _ → C) (\ _ → is-segal-C)) F
      ( L
      , \ x →
        let cones : U := family-cone I (D → C) F x in
        let swapped : U :=
          hom (D → I → C) (\ d → constant I C (x d)) (\ d i → F i d) in
        let arrows : U := hom (D → C) x L in
        inv-equiv cones arrows
          ( equiv-comp cones swapped arrows
            ( equiv-swap-cone-indices I D C F x)
            ( is-transposing-adj-postcomp funext D C (I → C)
              (constant I C) R adj x (\ d i → F i d))))
```

## Evaluation of the limiting cone

Evaluation acts on both the cone point and the natural transformation. The
comparison computes by reduction: transposition at an identity section
evaluates to inverse transposition at the identity of its value.

```rzk
#def evaluate-functor-cone
  ( I D C : U)
  ( F : I → D → C)
  ( c : cone I (D → C) F)
  ( d : D)
  : cone I C (\ i → F i d)
  := (first c d , \ t i → second c t i d)

#def evaluate-pointwise-limit-cone
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I D C : U)
  ( is-segal-C : is-segal C)
  ( R : (I → C) → C)
  ( adj : is-transposing-adj C (I → C) (constant I C) R)
  ( F : I → D → C)
  ( d : D)
  : evaluate-functor-cone I D C F
      (first (pointwise-limit funext extext I D C is-segal-C R adj F)) d
    = first (limit-from-diagonal-adjunction extext I C is-segal-C R adj (\ i → F i d))
  := refl

#def is-final-evaluate-pointwise-limit-cone
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I D C : U)
  ( is-segal-C : is-segal C)
  ( R : (I → C) → C)
  ( adj : is-transposing-adj C (I → C) (constant I C) R)
  ( F : I → D → C)
  ( d : D)
  : is-final (cone I C (\ i → F i d))
      ( evaluate-functor-cone I D C F
        ( first (pointwise-limit funext extext I D C is-segal-C R adj F)) d)
  :=
    let cones : U := cone I C (\ i → F i d) in
    let evaluated : cones :=
      evaluate-functor-cone I D C F
        (first (pointwise-limit funext extext I D C is-segal-C R adj F)) d in
    let counit-limit : limit I C (\ i → F i d) :=
      limit-from-diagonal-adjunction extext I C is-segal-C R adj (\ i → F i d) in
    transport-rev cones (is-final cones) evaluated (first counit-limit)
      ( evaluate-pointwise-limit-cone funext extext I D C is-segal-C R adj F d)
      ( second counit-limit)
```
