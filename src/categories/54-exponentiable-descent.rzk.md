# Descent with exponentiable families

The Segal horn criterion for exponentiability supplies the Rezk mapping
families needed for the total-space localization. For descent classified
by a small Rezk type, this criterion can be verified at the classifier
and then pulled back along the descending map. A second case is where
the colimit base is discrete: the mapping test follows from discreteness
of that base for every descended family.

```rzk
#lang rzk-1

#def localization-total-type-at-lifted-marks-of-exponentiable-family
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
  ( exponentiable-P : is-segal-exponentiable-family L P)
  : is-marked-localization
      (localization-source-total A L eta P) (localization-target-total L P)
      (marking-by-lifts A L W rezk-L eta inverts P)
      (is-segal-total-type-is-inner L P inner-P) (localization-total-map A L eta P)
      (total-map-inverts-lifts A L W rezk-L eta inverts P inner-P)
  :=
    localization-total-type-at-lifted-marks A L W rezk-L eta inverts P inner-P funext extext universal
      (\ S rezk-S → is-rezk-fiberwise-functor-total-from-exponentiability
        funext extext L S P rezk-L rezk-S exponentiable-P)

#section exponentiable-grothendieck-descent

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
#variable cocart-P : has-cocartesian-lifts X P
#variable R : grothendieck-descent-base I Y → U
#variable f : maps-inverting-marking
  (grothendieck-descent-base I Y) (grothendieck-descent-marking I Y lifts) X (first rezk-X)
#variable classified : (a : grothendieck-descent-base I Y) → Equiv (R a) (P (first f a))
#variable funext : FunExt
#variable extext : ExtExt

#def grothendieck-localization-of-descent-total-with-exponentiable-classifier
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext)
  ( exponentiable-P : is-segal-exponentiable-family X P)
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total I L X Y lifts rezk-L eta inverts universal
      rezk-X P inner-P cocart-P R f classified funext extext
      (\ g S rezk-S → is-rezk-fiberwise-functor-total-from-exponentiability funext extext L S
        (\ l → P (g l)) rezk-L rezk-S (is-segal-exponentiable-family-substitution X L P exponentiable-P g))

#def grothendieck-localization-of-descent-total-with-retractions-of-transports
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext)
  ( retractions : has-retractions-of-cocartesian-transports X P cocart-P)
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total-with-exponentiable-classifier
      (is-segal-exponentiable-family-from-retractions-of-cocartesian-transports funext extext X P cocart-P retractions)

#def grothendieck-localization-of-descent-total-with-sections-of-transports
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext)
  ( sections : (x y : X) → (u : hom X x y) →
    has-section (P x) (P y) (cocartesian-transport-in-family X P cocart-P x y u))
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total-with-exponentiable-classifier
      (is-segal-exponentiable-family-from-sections-of-cocartesian-transports funext extext X P cocart-P sections)

#def grothendieck-localization-of-descent-total-over-discrete-base
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext)
  ( discrete-L : is-discrete L)
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total I L X Y lifts rezk-L eta inverts universal
      rezk-X P inner-P cocart-P R f classified funext extext
      (\ g S rezk-S → is-rezk-fiberwise-functor-total-from-exponentiability funext extext L S
        (\ l → P (g l)) rezk-L rezk-S
        (is-segal-exponentiable-family-over-discrete-base funext extext L discrete-L (\ l → P (g l))))

#end exponentiable-grothendieck-descent
```
