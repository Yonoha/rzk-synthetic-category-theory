# Rezk target criteria for cocartesian descent

The localization theorem tests maps into Rezk types. For this
purpose, the representable-family reduction only needs the
inner-horn condition at Rezk targets. Weak contractibility of
the covariant pushout fibers provides uniqueness at all those
targets. It remains to give the weak contractibility witnesses
and an extension for each boundary.

```rzk
#lang rzk-1

#def has-rezk-target-tests-for-covariant-representables
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  : U
  :=
    (a : B) → (base : Δ² → B) →
      let P : B → U := hom B a in
      let cov-P := is-covariant-representable-is-segal B seg-B a in
      let Q := covariant-triangle-pushout extext B P cov-P base in
      let T := triangle-dependent-shape-total B P base in
      let compare := compare-covariant-triangle-pushout extext B P cov-P base in
      product ((z : T) → is-weakly-contractible (fib Q T compare z))
        ((S : U) → is-rezk S → (boundary : (p : Λ) → P (base p) → S) →
          (p : Δ²) → (P (base p) → S) [Λ p ↦ boundary p])

#def relative-horn-fillings-of-cocartesian-mapping-family-at-rezk-target
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( seg-B : is-segal B)
  ( rezk-S : is-rezk S)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( tests : has-rezk-target-tests-for-covariant-representables extext B seg-B)
  : has-unique-inner-horn-extensions-in-family B (\ b → P b → S)
  :=
    let E := total-type B P in
    let repr-fill : (a : B) → has-unique-inner-horn-extensions-in-family B (\ b → hom B a b → S) :=
      \ a base boundary →
        let cov := is-covariant-representable-is-segal B seg-B a in
        let (weak , fill) := tests a base in
        is-contr-covariant-horn-fillers-from-weakly-contractible-comparison-fibers-and-existence
          funext extext B S (hom B a) cov base rezk-S weak boundary (fill S rezk-S boundary) in
    let Q : B → U := comma-over E B (\ e → first e) in
    relative-horn-filling-for-mapping-family-retract funext extext B S P Q
      (is-dependent-retract-of-comma-over-for-cocartesian-family funext extext B P inner-P rezk-P lifts)
      (relative-horn-filling-for-mapping-family-of-sum-over-fixed-index funext E B S
        (\ e → hom B (first e)) (\ e → repr-fill (first e)))

#def cartesian-mapping-family-and-rezk-total-from-representable-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( rezk-B : is-rezk B)
  ( rezk-S : is-rezk S)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( tests : has-rezk-target-tests-for-covariant-representables extext B (first rezk-B))
  : product (has-cartesian-lifts B (\ b → P b → S)) (is-rezk (total-type B (\ b → P b → S)))
  :=
    let Q : B → U := \ b → P b → S in
    let fill := relative-horn-fillings-of-cocartesian-mapping-family-at-rezk-target funext extext B S (first rezk-B) rezk-S P inner-P rezk-P lifts tests in
    let seg-Q := is-segal-total-type-from-relative-inner-horn-filling B Q (first rezk-B) fill in
    let inner-Q : is-inner-family B Q :=
      ((first rezk-B , seg-Q) , \ b → is-segal-function-type funext (P b) (\ _ → S) (\ _ → first rezk-S)) in
    ( has-cartesian-lifts-fiberwise-functor-family-if-inner funext extext B S P inner-P rezk-P lifts (first rezk-S) inner-Q
    , is-rezk-fiberwise-functor-total-from-segal funext extext B S P rezk-B rezk-S seg-Q)

#def localization-total-type-at-lifted-marks-from-representable-rezk-target-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A L : U)
  ( W : marking A)
  ( rezk-L : is-rezk L)
  ( eta : A → L)
  ( inverts : sends-marked-arrows-to-isos A W L (first rezk-L) eta)
  ( universal : is-marked-localization A L W (first rezk-L) eta inverts)
  ( P : L → U)
  ( inner-P : is-inner-family L P)
  ( rezk-P : (l : L) → is-rezk (P l))
  ( cocart-P : has-cocartesian-lifts L P)
  ( tests : has-rezk-target-tests-for-covariant-representables extext L (first rezk-L))
  : is-marked-localization
      (localization-source-total A L eta P) (localization-target-total L P)
      (marking-by-lifts A L W rezk-L eta inverts P)
      (is-segal-total-type-is-inner L P inner-P) (localization-total-map A L eta P)
      (total-map-inverts-lifts A L W rezk-L eta inverts P inner-P)
  :=
    localization-total-type-at-lifted-marks A L W rezk-L eta inverts P inner-P funext extext universal
      (\ S rezk-S → second (cartesian-mapping-family-and-rezk-total-from-representable-tests
        funext extext L S rezk-L rezk-S P inner-P rezk-P cocart-P tests))
```

For a family pulled back from a classifier, the mapping-family
horn condition pulls back along the descended classifying map.
The same Rezk tests at the classifier therefore suffice for the
total-space universal property of Grothendieck descent.

```rzk
#section representable-rezk-target-tests-for-descent

#variables I L X : U
#variable Y : I → U
#variable lifts : has-cocartesian-lifts I Y
#variable rezk-L : is-rezk L
#variable eta : grothendieck-descent-base I Y → L
#variable inverts : sends-marked-arrows-to-isos
  (grothendieck-descent-base I Y) (grothendieck-descent-marking I Y lifts) L (first rezk-L) eta
#variable universal : is-marked-localization
  (grothendieck-descent-base I Y) L (grothendieck-descent-marking I Y lifts) (first rezk-L) eta inverts
#variable rezk-X : is-rezk X
#variable P : X → U
#variable inner-P : is-inner-family X P
#variable rezk-P : (x : X) → is-rezk (P x)
#variable cocart-P : has-cocartesian-lifts X P
#variable R : grothendieck-descent-base I Y → U
#variable f : maps-inverting-marking
  (grothendieck-descent-base I Y) (grothendieck-descent-marking I Y lifts) X (first rezk-X)
#variable classified : (a : grothendieck-descent-base I Y) → Equiv (R a) (P (first f a))
#variable funext : FunExt
#variable extext : ExtExt

#def grothendieck-localization-of-descent-total-from-representable-rezk-target-tests
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P rezk-P cocart-P R f classified funext extext)
  ( tests : has-rezk-target-tests-for-covariant-representables extext X (first rezk-X))
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total I L X Y lifts rezk-L eta inverts universal
      rezk-X P inner-P cocart-P R f classified funext extext
      (\ g S rezk-S →
        let Q : L → U := \ l → P (g l) in
        let fill-X := relative-horn-fillings-of-cocartesian-mapping-family-at-rezk-target
          funext extext X S (first rezk-X) rezk-S P inner-P rezk-P cocart-P tests in
        let fill-L : has-unique-inner-horn-extensions-in-family L (\ l → Q l → S) :=
          \ base boundary → fill-X (\ p → g (base p)) boundary in
        is-rezk-fiberwise-functor-total-from-segal funext extext L S Q rezk-L rezk-S
          (is-segal-total-type-from-relative-inner-horn-filling L (\ l → Q l → S) (first rezk-L) fill-L))

#end representable-rezk-target-tests-for-descent
```
