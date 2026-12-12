# Cones and cocones under ambient equivalences

[HTT 1.2.9.3 and 1.2.9.5, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
concern overcategories and undercategories for an arbitrary simplicial
diagram. Here the diagram is indexed by a type. A cone is an apex and
an arrow from its constant diagram to the given diagram in the function
type. A cocone has the reverse arrow. The Segal assertions for these
types are in sHoTT 14. We prove the postcomposition assertions for a
type equivalence, with a criterion for Rezk types below.

This is a partial counterpart of the two
[Lean slice maps](https://github.com/higher-category-formalization/lean-formalizations/pull/525).
The comparison of indexing shapes, slices and equivalences with the
simplicial model and the realization definition in HTT 1.1.5.14 remains open.

## Changing the apex and the legs

The cocone map is already defined in 99h. In either orientation,
function extensionality makes postcomposition on diagrams an equivalence.
Extension extensionality then gives the equivalence of leg types at each
fixed apex. The remaining map changes the apex along the given equivalence.

```rzk
#lang rzk-1

#def postcompose-cone-with-map
  ( I C D : U)
  ( F : I → C)
  ( q : C → D)
  ( (x , k) : cone I C F)
  : cone I D (\ i → q (F i))
  := (q x , \ t i → q (k t i))

#def is-equiv-postcompose-cone-with-map
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I C D : U)
  ( F : I → C)
  ( q : C → D)
  ( equiv-q : is-equiv C D q)
  : is-equiv (cone I C F) (cone I D (\ i → q (F i)))
      (postcompose-cone-with-map I C D F q)
  :=
    let Q : (I → C) → (I → D) := \ G i → q (G i) in
    let equiv-Q := is-equiv-function-is-equiv-family funext I
      (\ _ → C) (\ _ → D) (\ _ → q) (\ _ → equiv-q) in
    let A := family-cone I C F in
    let B := family-cone I D (Q F) in
    let legs := total-equiv-family-of-equiv C A (\ x → B (q x))
      (\ x → (ap-hom (I → C) (I → D) Q (constant I C x) F ,
        is-equiv-ap-hom-is-equiv extext (I → C) (I → D) Q equiv-Q (constant I C x) F)) in
    let apex := equiv-total-pullback-is-equiv C D q equiv-q B in
    is-equiv-comp (cone I C F) (Σ (x : C) , B (q x)) (cone I D (Q F))
      (first legs) (second legs) (first apex) (second apex)

#def is-equiv-postcompose-cocone-with-map
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I C D : U)
  ( F : I → C)
  ( q : C → D)
  ( equiv-q : is-equiv C D q)
  : is-equiv (cocone I C F) (cocone I D (\ i → q (F i)))
      (postcompose-cocone-with-map I C D F q)
  :=
    let Q : (I → C) → (I → D) := \ G i → q (G i) in
    let equiv-Q := is-equiv-function-is-equiv-family funext I
      (\ _ → C) (\ _ → D) (\ _ → q) (\ _ → equiv-q) in
    let A := family-cocone I C F in
    let B := family-cocone I D (Q F) in
    let legs := total-equiv-family-of-equiv C A (\ x → B (q x))
      (\ x → (ap-hom (I → C) (I → D) Q F (constant I C x) ,
        is-equiv-ap-hom-is-equiv extext (I → C) (I → D) Q equiv-Q F (constant I C x))) in
    let apex := equiv-total-pullback-is-equiv C D q equiv-q B in
    is-equiv-comp (cocone I C F) (Σ (x : C) , B (q x)) (cocone I D (Q F))
      (first legs) (second legs) (first apex) (second apex)
```

## Inverses up to natural isomorphism

For Rezk types the two endofunctor types are Rezk. Each inverse
isomorphism therefore gives a path of endofunctors and hence a
pointwise inverse law. The two inverse maps may differ. The resulting
equivalence supplies the last argument of both theorems above.

```rzk
#def is-equiv-from-inverse-isos-in-rezk-types
  ( funext : FunExt)
  ( extext : ExtExt)
  ( C D : U)
  ( rezk-C : is-rezk C)
  ( rezk-D : is-rezk D)
  ( q : C → D)
  ( r s : D → C)
  ( left : Iso (C → C) (is-segal-function-type funext C (\ _ → C) (\ _ → first rezk-C))
      (\ x → r (q x)) (identity C))
  ( right : Iso (D → D) (is-segal-function-type funext D (\ _ → D) (\ _ → first rezk-D))
      (\ y → q (s y)) (identity D))
  : is-equiv C D q
  :=
    let CC := is-rezk-function-type funext extext C (\ _ → C) (\ _ → rezk-C) in
    let DD := is-rezk-function-type funext extext D (\ _ → D) (\ _ → rezk-D) in
    let rq : C → C := \ x → r (q x) in
    let qs : D → D := \ y → q (s y) in
    ( (r , htpy-eq C (\ _ → C) rq (identity C)
        (eq-iso-is-rezk (C → C) CC rq (identity C) left))
    , (s , htpy-eq D (\ _ → D) qs (identity D)
        (eq-iso-is-rezk (D → D) DD qs (identity D) right)))
```
