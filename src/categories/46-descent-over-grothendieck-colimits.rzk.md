# Descent over a Grothendieck colimit presentation

Suppose that the base colimit has been presented by localizing a
Grothendieck total type at its cocartesian lifts. A map from that
total type into a small Rezk classifier which inverts the lifts
extends from the colimit base. The descended family has
cocartesian lifts, and its comparison with the input families is
a pullback, both over the whole Grothendieck base and on each
original fiber.

The theorem also supplies the marked localization on the total
space of the pulled-back descended family, under the Rezk
condition on the mapping families used in the test-target
argument. The localization presentation is supplied as data, as
in the conclusion of [Cisinski–Cnossen–Walde, Theorem 13.2.1](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/limits-and-colimits-of-categories/index.html).

Corollary 13.4.3 works in the universe of categories and obtains
its classifier from the directed-univalent universal cocartesian
fibration. This module takes the small classifier and the
fiberwise equivalences identifying the input family as explicit
data. Lemma 13.4.4 specializes the categorical descent result to
animae. In the discrete setting of the Rzk development,
`is-equiv-restrict-discrete-family` and
`is-discrete-reflection-total-type` prove the corresponding
extension and total-type reflection properties for supplied
discrete reflections.
See [Cisinski–Cnossen–Walde, §13.4.2–3](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/descent-and-quillen-s-theorem-b/index.html).

```rzk
#lang rzk-1

#def grothendieck-cocartesian-marking
  ( I : U)
  ( Y : I → U)
  ( lifts : has-cocartesian-lifts I Y)
  : marking (total-type I Y)
  :=
    let indices : U := Σ (i : I) , Σ (j : I) , Σ (v : hom I i j) , Y i in
    ( indices
    , ( \ (i , (_ , (_ , x))) → (i , x)
      , ( \ (i , (j , (v , x))) → (j , first (lifts i j v x))
        , \ (i , (j , (v , x))) t → (v t , first (second (lifts i j v x)) t))))

#section grothendieck-colimit-descent

#variables I L X : U
#variable Y : I → U
#variable lifts : has-cocartesian-lifts I Y

#def grothendieck-descent-base uses (I Y) : U := total-type I Y

#def grothendieck-descent-marking uses (I Y lifts)
  : marking grothendieck-descent-base
  := grothendieck-cocartesian-marking I Y lifts

#variable rezk-L : is-rezk L
#variable eta : grothendieck-descent-base → L
#variable inverts : sends-marked-arrows-to-isos grothendieck-descent-base grothendieck-descent-marking L (first rezk-L) eta
#variable universal : is-marked-localization grothendieck-descent-base L grothendieck-descent-marking (first rezk-L) eta inverts
#variable rezk-X : is-rezk X
#variable P : X → U
#variable inner-P : is-inner-family X P
#variable cocart-P : has-cocartesian-lifts X P
#variable R : grothendieck-descent-base → U
#variable f : maps-inverting-marking grothendieck-descent-base grothendieck-descent-marking X (first rezk-X)
#variable classified : (a : grothendieck-descent-base) → Equiv (R a) (P (first f a))
#variable funext : FunExt
#variable extext : ExtExt

#def grothendieck-descent-with-total-localization
  uses (I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f)
  : U
  := Σ (g : L → X) ,
      product ((\ a → g (eta a)) =_{grothendieck-descent-base → X} first f)
        (product (has-cocartesian-lifts L (\ l → P (g l)))
          (product
            (Σ (compare : (a : grothendieck-descent-base) → R a → P (g (eta a))) ,
              (i : I) → is-homotopy-cartesian (Y i) (\ y → R (i , y)) L (\ l → P (g l))
                (\ y → eta (i , y)) (\ y → compare (i , y)))
            (is-marked-localization
              (localization-source-total grothendieck-descent-base L eta (\ l → P (g l)))
              (total-type L (\ l → P (g l)))
              (marking-by-lifts grothendieck-descent-base L grothendieck-descent-marking rezk-L eta inverts (\ l → P (g l)))
              (is-segal-total-type-is-inner L (\ l → P (g l))
                (is-inner-family-substitution X L P inner-P g (first rezk-L)))
              (localization-total-map grothendieck-descent-base L eta (\ l → P (g l)))
              (total-map-inverts-lifts grothendieck-descent-base L grothendieck-descent-marking rezk-L eta inverts (\ l → P (g l))
                (is-inner-family-substitution X L P inner-P g (first rezk-L))))))

#def grothendieck-localization-of-descent-total
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext)
  ( mapping-rezk : (g : L → X) → (S : U) → is-rezk S → is-rezk (total-type L (\ l → P (g l) → S)))
  : grothendieck-descent-with-total-localization
  :=
    let A : U := grothendieck-descent-base in
    let W : marking A := grothendieck-descent-marking in
    let (g , (beta , (inner-Q , (cocart-Q , (compare , square))))) :=
      descend-classified-cocartesian-family A L X W (first rezk-L) eta inverts universal rezk-X
        P inner-P cocart-P R f classified in
    let Q : L → U := \ l → P (g l) in
    (g , (beta , (cocart-Q , ((compare , \ i y → square (i , y)) ,
      \ S rezk-S → localization-total-type-at-lifted-marks A L W rezk-L eta inverts Q inner-Q funext extext
        universal (mapping-rezk g) S rezk-S))))

#end grothendieck-colimit-descent
```
