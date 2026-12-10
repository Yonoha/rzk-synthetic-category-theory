# Rezk target criteria for cocartesian descent

The localization theorem tests maps into Rezk types. For this
purpose, the representable-family reduction only needs the
inner-horn condition at Rezk targets. The comparison of maps on
the two whole shape totals suffices for Grothendieck descent.
Weak contractibility of individual pushout fibers together with
boundary fillers supplies one sufficient condition for this
comparison.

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

#def has-rezk-horn-comparisons-for-covariant-representables
  ( B : U)
  : U
  :=
    (a : B) → (base : Δ² → B) → (S : U) → is-rezk S →
      is-equiv-restrict-maps-to-horn-dependent-shape-total B S (hom B a) base

#def has-rezk-horn-comparisons-from-representable-target-tests
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( tests : has-rezk-target-tests-for-covariant-representables extext B seg-B)
  : has-rezk-horn-comparisons-for-covariant-representables B
  :=
    \ a base S rezk-S →
      let cov := is-covariant-representable-is-segal B seg-B a in
      let (weak , fill) := tests a base in
      first (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S (hom B a) base funext)
        (\ boundary → is-contr-covariant-horn-fillers-from-weakly-contractible-comparison-fibers-and-existence
          funext extext B S (hom B a) cov base rezk-S weak boundary (fill S rezk-S boundary))

#def relative-horn-fillings-of-cocartesian-mapping-family-from-rezk-horn-comparisons
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( rezk-S : is-rezk S)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( comparisons : has-rezk-horn-comparisons-for-covariant-representables B)
  : has-unique-inner-horn-extensions-in-family B (\ b → P b → S)
  :=
    let E := total-type B P in
    let repr-fill : (a : B) → has-unique-inner-horn-extensions-in-family B (\ b → hom B a b → S) :=
      \ a base →
        second (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S (hom B a) base funext)
          (comparisons a base S rezk-S) in
    let Q : B → U := comma-over E B (\ e → first e) in
    relative-horn-filling-for-mapping-family-retract funext extext B S P Q
      (is-dependent-retract-of-comma-over-for-cocartesian-family funext extext B P inner-P rezk-P lifts)
      (relative-horn-filling-for-mapping-family-of-sum-over-fixed-index funext E B S
        (\ e → hom B (first e)) (\ e → repr-fill (first e)))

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
    relative-horn-fillings-of-cocartesian-mapping-family-from-rezk-horn-comparisons
      funext extext B S rezk-S P inner-P rezk-P lifts
      (has-rezk-horn-comparisons-from-representable-target-tests funext extext B seg-B tests)

#def cartesian-mapping-family-and-rezk-total-from-representable-comparisons
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( rezk-B : is-rezk B)
  ( rezk-S : is-rezk S)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( comparisons : has-rezk-horn-comparisons-for-covariant-representables B)
  : product (has-cartesian-lifts B (\ b → P b → S)) (is-rezk (total-type B (\ b → P b → S)))
  :=
    let Q : B → U := \ b → P b → S in
    let fill := relative-horn-fillings-of-cocartesian-mapping-family-from-rezk-horn-comparisons
      funext extext B S rezk-S P inner-P rezk-P lifts comparisons in
    let seg-Q := is-segal-total-type-from-relative-inner-horn-filling B Q (first rezk-B) fill in
    let inner-Q : is-inner-family B Q :=
      ((first rezk-B , seg-Q) , \ b → is-segal-function-type funext (P b) (\ _ → S) (\ _ → first rezk-S)) in
    ( has-cartesian-lifts-fiberwise-functor-family-if-inner funext extext B S P inner-P rezk-P lifts (first rezk-S) inner-Q
    , is-rezk-fiberwise-functor-total-from-segal funext extext B S P rezk-B rezk-S seg-Q)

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
    cartesian-mapping-family-and-rezk-total-from-representable-comparisons
      funext extext B S rezk-B rezk-S P inner-P rezk-P lifts
      (has-rezk-horn-comparisons-from-representable-target-tests funext extext B (first rezk-B) tests)

#def iff-rezk-horn-comparisons-and-rezk-cocartesian-mapping-totals
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( rezk-B : is-rezk B)
  : iff (has-rezk-horn-comparisons-for-covariant-representables B)
      ((P : B → U) → is-inner-family B P → ((b : B) → is-rezk (P b)) →
        has-cocartesian-lifts B P → (S : U) → is-rezk S → is-rezk (total-type B (\ b → P b → S)))
  :=
    ( \ comparisons P inner-P rezk-P lifts S rezk-S →
        second (cartesian-mapping-family-and-rezk-total-from-representable-comparisons
          funext extext B S rezk-B rezk-S P inner-P rezk-P lifts comparisons)
    , \ totals a base S rezk-S →
        let P := hom B a in
        let cov-P := is-covariant-representable-is-segal B (first rezk-B) a in
        let inner-P := is-inner-covariant-family extext B (first rezk-B) P cov-P in
        let rezk-P : (b : B) → is-rezk (P b) := \ b → is-rezk-is-discrete extext (P b) (is-discrete-is-covariant B P cov-P b) in
        let lifts := has-cocartesian-lifts-covariant-family B P inner-P cov-P in
        let rezk-total := totals P inner-P rezk-P lifts S rezk-S in
        first (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P base funext)
          (relative-inner-horn-filling-from-segal-total-type B (\ b → P b → S)
            (first rezk-B) (first rezk-total) base))

#def localization-total-type-at-lifted-marks-from-representable-rezk-horn-comparisons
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
  ( comparisons : has-rezk-horn-comparisons-for-covariant-representables L)
  : is-marked-localization
      (localization-source-total A L eta P) (localization-target-total L P)
      (marking-by-lifts A L W rezk-L eta inverts P)
      (is-segal-total-type-is-inner L P inner-P) (localization-total-map A L eta P)
      (total-map-inverts-lifts A L W rezk-L eta inverts P inner-P)
  :=
    localization-total-type-at-lifted-marks A L W rezk-L eta inverts P inner-P funext extext universal
      (\ S rezk-S → second (cartesian-mapping-family-and-rezk-total-from-representable-comparisons
        funext extext L S rezk-L rezk-S P inner-P rezk-P cocart-P comparisons))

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
    localization-total-type-at-lifted-marks-from-representable-rezk-horn-comparisons
      funext extext A L W rezk-L eta inverts universal P inner-P rezk-P cocart-P
      (has-rezk-horn-comparisons-from-representable-target-tests funext extext L (first rezk-L) tests)
```

For a family pulled back from a classifier, the mapping-family
horn condition pulls back along the descended classifying map.
The Rezk horn comparisons at the classifier therefore suffice for the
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

#def grothendieck-localization-of-descent-total-from-representable-rezk-horn-comparisons
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P rezk-P cocart-P R f classified funext extext)
  ( comparisons : has-rezk-horn-comparisons-for-covariant-representables X)
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total I L X Y lifts rezk-L eta inverts universal
      rezk-X P inner-P cocart-P R f classified funext extext
      (\ g S rezk-S →
        let Q : L → U := \ l → P (g l) in
        let fill-X := relative-horn-fillings-of-cocartesian-mapping-family-from-rezk-horn-comparisons
          funext extext X S rezk-S P inner-P rezk-P cocart-P comparisons in
        let fill-L : has-unique-inner-horn-extensions-in-family L (\ l → Q l → S) :=
          \ base boundary → fill-X (\ p → g (base p)) boundary in
        is-rezk-fiberwise-functor-total-from-segal funext extext L S Q rezk-L rezk-S
          (is-segal-total-type-from-relative-inner-horn-filling L (\ l → Q l → S) (first rezk-L) fill-L))

#def grothendieck-localization-of-descent-total-from-representable-rezk-target-tests
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P rezk-P cocart-P R f classified funext extext)
  ( tests : has-rezk-target-tests-for-covariant-representables extext X (first rezk-X))
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total-from-representable-rezk-horn-comparisons
      (has-rezk-horn-comparisons-from-representable-target-tests funext extext X (first rezk-X) tests)

#end representable-rezk-target-tests-for-descent
```
