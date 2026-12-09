# Restriction to a dependent horn for discrete targets

Move a point of the base triangle horizontally to the right edge,
then along that edge to the terminal vertex. Both motions preserve
the inner horn. Chosen cocartesian lifts give arrows above these
motions. Applying a map into a discrete type turns each pair of
arrows into a path to the image of the terminal fiber. This gives an
inverse to restriction on maps. Only the underlying dependent
arrows of the chosen lifts enter the proof. The comparison also
applies to the pushout of the two edge totals, and gives Rezk
completeness of the total of fiberwise maps into the discrete type.

```rzk
#lang rzk-1

#section end-of-dependent-triangle

#variable B : U
#variable P : B → U
#variable base : Δ² → B
#variable lifts : has-cocartesian-lifts B P

#def horizontal-lift-in-dependent-triangle uses (B P base lifts)
  ( (t , s) : Δ²)
  ( x : P (base (t , s)))
  : cocartesian-lift B (base (t , s)) (base (1₂ , s))
      (\ r → base (sup t r , s)) P x
  := lifts (base (t , s)) (base (1₂ , s)) (\ r → base (sup t r , s)) x

#def vertical-lift-in-dependent-triangle uses (B P base lifts)
  ( s : Δ¹)
  ( y : P (base (1₂ , s)))
  : cocartesian-lift B (base (1₂ , s)) (base (1₂ , 1₂))
      (\ r → base (1₂ , sup s r)) P y
  := lifts (base (1₂ , s)) (base (1₂ , 1₂)) (\ r → base (1₂ , sup s r)) y

#def triangle-map-from-terminal-fiber uses (B P base lifts)
  ( S : U)
  ( f : P (base (1₂ , 1₂)) → S)
  : triangle-dependent-shape-total B P base → S
  :=
    rec-dependent-shape-total (2 × 2) Δ² (\ p → P (base p)) S
      (\ (t , s) x →
        let y := first (horizontal-lift-in-dependent-triangle (t , s) x) in
        f (first (vertical-lift-in-dependent-triangle s y)))

#def path-from-two-arrows-into-discrete-target
  ( S : U)
  ( disc-S : is-discrete S)
  ( a b c : S)
  ( f : hom S a b)
  ( g : hom S b c)
  : a = c
  :=
    concat S a b c
      (section-is-equiv (a = b) (hom S a b) (hom-eq S a b) (disc-S a b) f)
      (section-is-equiv (b = c) (hom S b c) (hom-eq S b c) (disc-S b c) g)

#def is-equiv-restrict-to-dependent-horn-into-discrete-type uses (B P base lifts)
  ( S : U)
  ( funext : FunExt)
  ( disc-S : is-discrete S)
  : is-equiv-restrict-maps-to-horn-dependent-shape-total B S P base
  :=
    let T := triangle-dependent-shape-total B P base in
    let H := horn-dependent-shape-total B P base in
    let incl := horn-to-triangle-dependent-shape-total B P base in
    let point-T : (p : Δ²) → P (base p) → T := shape-total-point (2 × 2) Δ² (\ p → P (base p)) in
    let point-H : (p : Λ) → P (base p) → H := shape-total-point (2 × 2) Λ²₁ (\ p → P (base p)) in
    let res : (T → S) → H → S := \ f z → f (incl z) in
    let ext : (H → S) → T → S := \ g →
      triangle-map-from-terminal-fiber S (\ z → g (point-H (1₂ , 1₂) z)) in
    let retr : (f : T → S) → ext (res f) = f := \ f →
      let law : (z : T) → f z = ext (res f) z :=
        ind-dependent-shape-total (2 × 2) Δ² (\ p → P (base p))
          (\ z → f z = ext (res f) z)
          (\ (t , s) x →
            let (y , (h , _)) := horizontal-lift-in-dependent-triangle (t , s) x in
            let (z , (k , _)) := vertical-lift-in-dependent-triangle s y in
            path-from-two-arrows-into-discrete-target S disc-S
              (f (point-T (t , s) x)) (f (point-T (1₂ , s) y)) (f (point-T (1₂ , 1₂) z))
              (\ r → f (point-T (sup t r , s) (h r)))
              (\ r → f (point-T (1₂ , sup s r) (k r)))) in
      rev (T → S) f (ext (res f))
        (eq-htpy funext T (\ _ → S) f (ext (res f)) law) in
    let sect : (g : H → S) → res (ext g) = g := \ g →
      let law : (z : H) → g z = res (ext g) z :=
        ind-dependent-shape-total (2 × 2) Λ²₁ (\ p → P (base p))
          (\ z → g z = res (ext g) z)
          (\ (t , s) x →
            let (y , (h , _)) := horizontal-lift-in-dependent-triangle (t , s) x in
            let (z , (k , _)) := vertical-lift-in-dependent-triangle s y in
            path-from-two-arrows-into-discrete-target S disc-S
              (g (point-H (t , s) x)) (g (point-H (1₂ , s) y)) (g (point-H (1₂ , 1₂) z))
              (\ r → g (point-H (sup t r , s) (h r)))
              (\ r → g (point-H (1₂ , sup s r) (k r)))) in
      rev (H → S) g (res (ext g))
        (eq-htpy funext H (\ _ → S) g (res (ext g)) law) in
    ((ext , retr) , (ext , sect))

#def is-equiv-restrict-to-dependent-edge-pushout-into-discrete-type uses (B P base lifts)
  ( funext : FunExt)
  ( S : U)
  ( disc-S : is-discrete S)
  : is-equiv (triangle-dependent-shape-total B P base → S) (dependent-edge-pushout B P base → S)
      (\ k z → k (dependent-edge-pushout-to-triangle-total B P base funext z))
  :=
    first (iff-flatness-and-mapping-equivalence-from-dependent-edge-pushout B P base funext S)
      (is-equiv-restrict-to-dependent-horn-into-discrete-type S funext disc-S)

#end end-of-dependent-triangle
#def is-rezk-fiberwise-functor-total-into-discrete-type-from-horn-comparison
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( disc-S : is-discrete S)
  ( lifts : has-cocartesian-lifts B P)
  : is-rezk (total-type B (\ b → P b → S))
  :=
    is-rezk-fiberwise-functor-total-from-segal funext extext B S P rezk-B
      (is-rezk-is-discrete extext S disc-S)
      (is-segal-total-type-from-relative-inner-horn-filling B (\ b → P b → S) (first rezk-B)
        (\ base → second (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P base funext)
          (is-equiv-restrict-to-dependent-horn-into-discrete-type B P base lifts S funext disc-S)))
```

## Total-space localization tested by discrete types

Given a marked localization of the base, the Rezk mapping total
constructed above yields its lifted universal property when
tested by any discrete type.

```rzk
#def is-equiv-total-localization-restriction-at-discrete-target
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
  ( lifts : has-cocartesian-lifts L P)
  ( S : U)
  ( disc-S : is-discrete S)
  : is-equiv
      (localization-target-total L P → S)
      (maps-inverting-marking (localization-source-total A L eta P)
        (marking-by-lifts A L W rezk-L eta inverts P) S (first (is-rezk-is-discrete extext S disc-S)))
      (restrict-locally-inverting-map (localization-source-total A L eta P) (localization-target-total L P)
        (marking-by-lifts A L W rezk-L eta inverts P) (is-segal-total-type-is-inner L P inner-P)
        (localization-total-map A L eta P) (total-map-inverts-lifts A L W rezk-L eta inverts P inner-P)
        S (first (is-rezk-is-discrete extext S disc-S)))
  :=
    is-equiv-total-localization-restriction-at-fixed-target A L W rezk-L eta inverts P inner-P funext extext universal
      S (is-rezk-is-discrete extext S disc-S)
      (is-rezk-fiberwise-functor-total-into-discrete-type-from-horn-comparison funext extext L S P rezk-L disc-S lifts)
```

## Descent along a Grothendieck colimit

A classifying map on the Grothendieck construction descends along
the marked localization of the base. The descended family has
cocartesian lifts and the fiberwise comparison squares are
homotopy cartesian. Its total-space map has the lifted universal
property on discrete targets.

```rzk
#section grothendieck-descent-into-discrete-targets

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

#def has-discrete-target-localization-for-descended-total
  uses (I L Y lifts rezk-L eta inverts extext)
  ( Q : L → U)
  ( inner-Q : is-inner-family L Q)
  : U
  :=
    let A := grothendieck-descent-base I Y in
    let W := grothendieck-descent-marking I Y lifts in
    let E := localization-source-total A L eta Q in
    let F := localization-target-total L Q in
    let lifted := marking-by-lifts A L W rezk-L eta inverts Q in
    let total-map := localization-total-map A L eta Q in
    let total-inverts := total-map-inverts-lifts A L W rezk-L eta inverts Q inner-Q in
    (S : U) → (discrete-S : is-discrete S) →
      let seg-S := first (is-rezk-is-discrete extext S discrete-S) in
      is-equiv (F → S) (maps-inverting-marking E lifted S seg-S)
        (restrict-locally-inverting-map E F lifted (is-segal-total-type-is-inner L Q inner-Q) total-map total-inverts S seg-S)

#def grothendieck-descent-with-total-localization-at-discrete-targets
  uses (I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext)
  : Σ (g : L → X) ,
      product ((\ a → g (eta a)) =_{grothendieck-descent-base I Y → X} first f)
        (Σ (inner-Q : is-inner-family L (\ l → P (g l))) ,
          product (has-cocartesian-lifts L (\ l → P (g l)))
            (product
              (Σ (compare : (a : grothendieck-descent-base I Y) → R a → P (g (eta a))) ,
                (i : I) → is-homotopy-cartesian (Y i) (\ y → R (i , y)) L (\ l → P (g l))
                  (\ y → eta (i , y)) (\ y → compare (i , y)))
              (has-discrete-target-localization-for-descended-total (\ l → P (g l)) inner-Q)))
  :=
    let A := grothendieck-descent-base I Y in
    let W := grothendieck-descent-marking I Y lifts in
    let (g , (beta , (inner-Q , (cocart-Q , (compare , square))))) :=
      descend-classified-cocartesian-family A L X W (first rezk-L) eta inverts universal rezk-X
        P inner-P cocart-P R f classified in
    (g , (beta , (inner-Q , (cocart-Q , ((compare , \ i y → square (i , y)) ,
      \ S discrete-S → is-equiv-total-localization-restriction-at-discrete-target funext extext A L W rezk-L eta inverts universal
        (\ l → P (g l)) inner-Q cocart-Q S discrete-S)))))

#end grothendieck-descent-into-discrete-targets
```
