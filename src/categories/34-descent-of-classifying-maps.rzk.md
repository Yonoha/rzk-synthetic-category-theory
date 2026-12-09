# Marked localizations and extension of classifying maps

A marking here is a small type of specified arrows. A localization
of the marking is supplied with its mapping universal property in
Rezk targets. We take the units and that universal property as
inputs.

A classifying map that sends the marked arrows to isomorphisms
extends along such a localization. Pulling a given cocartesian
family back along the extension constructs a cocartesian family
on the localization. Its comparison square with the original
classified family is homotopy cartesian. In particular, a
specified family which is fiberwise equivalent to the classified
family descends along the same map.

```rzk
#lang rzk-1

#def marking
  ( B : U)
  : U
  := Σ (W : U) , Σ (src : W → B) , Σ (tgt : W → B) , (w : W) → hom B (src w) (tgt w)

#def sends-marked-arrows-to-isos
  ( B : U)
  ( W : marking B)
  ( X : U)
  ( seg-X : is-segal X)
  ( f : B → X)
  : U
  :=
    let (marks , (src , (tgt , arrow))) := W in
    (w : marks) → is-iso-arrow X seg-X (f (src w)) (f (tgt w)) (\ t → f (arrow w t))

#def maps-inverting-marking
  ( B : U)
  ( W : marking B)
  ( X : U)
  ( seg-X : is-segal X)
  : U
  := Σ (f : B → X) , sends-marked-arrows-to-isos B W X seg-X f

#def is-prop-sends-marked-arrows-to-isos
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( W : marking B)
  ( X : U)
  ( seg-X : is-segal X)
  ( f : B → X)
  : is-prop (sends-marked-arrows-to-isos B W X seg-X f)
  :=
    let (marks , (src , (tgt , arrow))) := W in
    let P : marks → U := \ w → is-iso-arrow X seg-X (f (src w)) (f (tgt w)) (\ t → f (arrow w t)) in
    is-prop-all-elements-equal ((w : marks) → P w)
      (\ r s → eq-htpy funext marks P r s (\ w →
        first (is-prop-is-iso-arrow extext X seg-X (f (src w)) (f (tgt w)) (\ t → f (arrow w t)) (r w) (s w))))

#def restrict-locally-inverting-map
  ( B L : U)
  ( W : marking B)
  ( seg-L : is-segal L)
  ( eta : B → L)
  ( inverts : sends-marked-arrows-to-isos B W L seg-L eta)
  ( X : U)
  ( seg-X : is-segal X)
  : (L → X) → maps-inverting-marking B W X seg-X
  :=
    let (marks , (src , (tgt , arrow))) := W in
    \ h →
      ( \ b → h (eta b)
      , \ w → ap-hom-is-iso-arrow L X seg-L seg-X h (eta (src w)) (eta (tgt w))
        (\ t → eta (arrow w t)) (inverts w))

#def is-marked-localization
  ( B L : U)
  ( W : marking B)
  ( seg-L : is-segal L)
  ( eta : B → L)
  ( inverts : sends-marked-arrows-to-isos B W L seg-L eta)
  : U
  :=
    (X : U) → (rezk-X : is-rezk X) →
      is-equiv (L → X) (maps-inverting-marking B W X (first rezk-X))
        (restrict-locally-inverting-map B L W seg-L eta inverts X (first rezk-X))

#def extend-map-through-marked-localization
  ( B L : U)
  ( W : marking B)
  ( seg-L : is-segal L)
  ( eta : B → L)
  ( inverts : sends-marked-arrows-to-isos B W L seg-L eta)
  ( universal : is-marked-localization B L W seg-L eta inverts)
  ( X : U)
  ( rezk-X : is-rezk X)
  ( f : maps-inverting-marking B W X (first rezk-X))
  : Σ (g : L → X) , (\ b → g (eta b)) =_{B → X} first f
  :=
    let K : U := maps-inverting-marking B W X (first rezk-X) in
    let r : (L → X) → K := restrict-locally-inverting-map B L W seg-L eta inverts X (first rezk-X) in
    let g : L → X := section-is-equiv (L → X) K r (universal X rezk-X) f in
    (g , ap K (B → X) (r g) f (\ k → first k) (second (second (universal X rezk-X)) f))

#def classified-family-comparison
  ( B L X : U)
  ( eta : B → L)
  ( R : B → U)
  ( P : X → U)
  ( f : B → X)
  ( g : L → X)
  ( h : (b : B) → f b = g (eta b))
  ( classified : (b : B) → Equiv (R b) (P (f b)))
  : (b : B) → R b → P (g (eta b))
  := \ b r → transport X P (f b) (g (eta b)) (h b) (first (classified b) r)

#def is-homotopy-cartesian-classified-family-comparison
  ( B L X : U)
  ( eta : B → L)
  ( R : B → U)
  ( P : X → U)
  ( f : B → X)
  ( g : L → X)
  ( h : (b : B) → f b = g (eta b))
  ( classified : (b : B) → Equiv (R b) (P (f b)))
  : is-homotopy-cartesian B R L (\ l → P (g l)) eta
      (classified-family-comparison B L X eta R P f g h classified)
  :=
    \ b →
    is-equiv-comp (R b) (P (f b)) (P (g (eta b)))
      (first (classified b)) (second (classified b))
      (transport X P (f b) (g (eta b)) (h b))
      (second (equiv-transport X P (f b) (g (eta b)) (h b)))

#def descend-classified-cocartesian-family
  ( B L X : U)
  ( W : marking B)
  ( seg-L : is-segal L)
  ( eta : B → L)
  ( inverts : sends-marked-arrows-to-isos B W L seg-L eta)
  ( universal : is-marked-localization B L W seg-L eta inverts)
  ( rezk-X : is-rezk X)
  ( P : X → U)
  ( inner-P : is-inner-family X P)
  ( cocart-P : has-cocartesian-lifts X P)
  ( R : B → U)
  ( f : maps-inverting-marking B W X (first rezk-X))
  ( classified : (b : B) → Equiv (R b) (P (first f b)))
  : Σ (g : L → X) , product
      ((\ b → g (eta b)) =_{B → X} first f)
      (product (is-inner-family L (\ l → P (g l)))
        (product (has-cocartesian-lifts L (\ l → P (g l)))
          (Σ (comparison : (b : B) → R b → P (g (eta b))) ,
            is-homotopy-cartesian B R L (\ l → P (g l)) eta comparison)))
  :=
    let (g , beta) := extend-map-through-marked-localization B L W seg-L eta inverts universal X rezk-X f in
    let h : (b : B) → first f b = g (eta b) := \ b →
      rev X (g (eta b)) (first f b) (ap (B → X) X (\ a → g (eta a)) (first f) (\ k → k b) beta) in
    ( g
    , ( beta
      , ( is-inner-family-substitution X L P inner-P g seg-L
        , ( has-cocartesian-lifts-substitution X L P cocart-P g
          , ( classified-family-comparison B L X eta R P (first f) g h classified
            , is-homotopy-cartesian-classified-family-comparison B L X eta R P (first f) g h classified)))))
```
