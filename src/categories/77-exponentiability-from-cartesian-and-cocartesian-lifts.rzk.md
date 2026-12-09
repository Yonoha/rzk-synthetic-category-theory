# Exponentiability with cartesian and cocartesian lifts

For each pullback of a family along a base triangle, evaluation of
sections at any point of the triangle has a section. To extend an
element over one point to another point, take the coordinatewise
meet of the two points, transport back to the meet and then forward
to the second point. At the original point both transports are
along identities. These retractions into the type of sections are
the triangle retractions used in the Segal exponentiability test.

```rzk
#lang rzk-1

#def is-iso-arrow-if-postcomposition-is-equiv
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x y : A)
  ( f : hom A x y)
  ( E : (z : A) → is-equiv (hom A z x) (hom A z y) (postcomp-is-segal A seg-A x y f z))
  : is-iso-arrow A seg-A x y f
  :=
    let post : (z : A) → hom A z x → hom A z y := postcomp-is-segal A seg-A x y f in
    let inv : has-section (hom A y x) (hom A y y) (post y) :=
      has-section-is-equiv (hom A y x) (hom A y y) (post y) (E y) in
    let g : hom A y x := first inv (id-hom A y) in
    let fg : post y g = id-hom A y := second inv (id-hom A y) in
    let D : U := hom A x x in
    let H : U := hom A x y in
    let gf : D := comp-is-segal A seg-A x y x f g in
    let path-image : post x gf = post x (id-hom A x) :=
      let mid : H := comp-is-segal A seg-A x y y f (post y g) in
      let to-id : H := comp-is-segal A seg-A x y y f (id-hom A y) in
      quadruple-concat H (post x gf) mid to-id f (post x (id-hom A x))
        (associative-is-segal extext A seg-A x y x y f g f)
        (ap (hom A y y) H (post y g) (id-hom A y) (comp-is-segal A seg-A x y y f) fg)
        (comp-id-is-segal A seg-A x y f)
        (rev H (post x (id-hom A x)) f (id-comp-is-segal A seg-A x y f)) in
    let gf-id : gf = id-hom A x :=
      section-is-equiv (gf = id-hom A x) (post x gf = post x (id-hom A x))
        (ap D H gf (id-hom A x) (post x))
        (is-emb-is-equiv D H (post x) (E x) gf (id-hom A x)) path-image in
    ((g , gf-id) , (g , fg))

#def cartesian-transport-in-family
  ( B : U)
  ( P : B → U)
  ( lifts : has-cartesian-lifts B P)
  ( a b : B)
  ( u : hom B a b)
  : P b → P a
  := \ x → first (lifts a b u x)

#def cartesian-transport-identity
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cartesian-lifts B P)
  ( b : B)
  ( x : P b)
  : cartesian-transport-in-family B P lifts b b (id-hom B b) x = x
  :=
    let A : U := P b in
    let seg-A : is-segal A := first (rezk-P b) in
    let (y , (f , cart-f)) := lifts b b (id-hom B b) x in
    let E : (z : A) → Equiv (hom A z y) (hom A z x) := \ z →
      hom-equiv-from-cartesian-lift B P inner-P b b (id-hom B b) z y x f cart-f in
    let post-eq : (z : A) → is-equiv (hom A z y) (hom A z x) (postcomp-is-segal A seg-A y x f z) :=
      \ z →
        let H : U := hom A z y in
        let K : U := hom A z x in
        let m : H → K := first (E z) in
        let post : H → K := postcomp-is-segal A seg-A y x f z in
        let same : (g : H) → post g = m g := \ g →
          let c := first (is-contr-dependent-composites-over-triangle B P inner-P b b b
            (id-hom B b) (id-hom B b) (id-hom B b) (\ _ → b) z y x g f) in
          uniqueness-comp-is-segal A seg-A z y x g f (first c) (second c) in
        is-equiv-homotopy H K post m same (second (E z)) in
    eq-iso-is-rezk A (rezk-P b) y x (f , is-iso-arrow-if-postcomposition-is-equiv extext A seg-A y x f post-eq)

#def triangle-base-at-meet
  ( B : U)
  ( base : Δ² → B)
  ( p q : Δ²)
  : B
  := base (inf (first p) (first q) , inf (second p) (second q))

#def triangle-base-arrow-from-meet
  ( B : U)
  ( base : Δ² → B)
  ( p q : Δ²)
  : hom B (triangle-base-at-meet B base p q) (base q)
  :=
    \ r → base
      ( sup (inf (first p) (first q)) (inf r (first q))
      , sup (inf (second p) (second q)) (inf r (second q)))

#def is-retract-of-sections-over-triangle-from-cartesian-and-cocartesian-lifts
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( cart-P : has-cartesian-lifts B P)
  ( cocart-P : has-cocartesian-lifts B P)
  ( base : Δ² → B)
  ( p : Δ²)
  : is-retract-of (P (base p)) ((q : Δ²) → P (base q))
  :=
    let X : U := P (base p) in
    let extend : X → (q : Δ²) → P (base q) := \ x q →
      let meet : B := triangle-base-at-meet B base p q in
      let to-p : hom B meet (base p) := triangle-base-arrow-from-meet B base q p in
      let to-q : hom B meet (base q) := triangle-base-arrow-from-meet B base p q in
      cocartesian-transport-in-family B P cocart-P meet (base q) to-q
        (cartesian-transport-in-family B P cart-P meet (base p) to-p x) in
    let res : ((q : Δ²) → P (base q)) → X := \ h → h p in
    let law : (x : X) → res (extend x) = x := \ x →
      let x' : X := cartesian-transport-in-family B P cart-P (base p) (base p) (id-hom B (base p)) x in
      concat X (res (extend x)) x' x
        (cocartesian-transport-identity funext extext B P inner-P rezk-P cocart-P (base p) x')
        (cartesian-transport-identity extext B P inner-P rezk-P cart-P (base p) x) in
    (extend , (res , law))

#def is-segal-exponentiable-family-from-cartesian-and-cocartesian-lifts
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( cart-P : has-cartesian-lifts B P)
  ( cocart-P : has-cocartesian-lifts B P)
  : is-segal-exponentiable-family B P
  :=
    is-segal-exponentiable-family-from-triangle-retracts funext extext B P
      (\ base → (q : Δ²) → P (base q))
      (is-retract-of-sections-over-triangle-from-cartesian-and-cocartesian-lifts
        funext extext B P inner-P rezk-P cart-P cocart-P)

#def has-cartesian-lifts-of-fiberwise-functor-family-from-both-lifts
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( cart-P : has-cartesian-lifts B P)
  ( cocart-P : has-cocartesian-lifts B P)
  ( seg-S : is-segal S)
  : has-cartesian-lifts B (\ b → P b → S)
  :=
    has-cartesian-lifts-fiberwise-functor-family-from-exponentiability
      funext extext B S P inner-P rezk-P cocart-P seg-S
      (is-segal-exponentiable-family-from-cartesian-and-cocartesian-lifts
        funext extext B P inner-P rezk-P cart-P cocart-P)

#def is-rezk-fiberwise-functor-total-from-both-lifts
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( rezk-S : is-rezk S)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( cart-P : has-cartesian-lifts B P)
  ( cocart-P : has-cocartesian-lifts B P)
  : is-rezk (total-type B (\ b → P b → S))
  :=
    is-rezk-fiberwise-functor-total-from-exponentiability funext extext B S P rezk-B rezk-S
      (is-segal-exponentiable-family-from-cartesian-and-cocartesian-lifts
        funext extext B P inner-P rezk-P cart-P cocart-P)

#def localization-total-type-at-lifted-marks-of-family-with-both-lifts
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
  ( cart-P : has-cartesian-lifts L P)
  ( cocart-P : has-cocartesian-lifts L P)
  : is-marked-localization
      (localization-source-total A L eta P) (localization-target-total L P)
      (marking-by-lifts A L W rezk-L eta inverts P)
      (is-segal-total-type-is-inner L P inner-P) (localization-total-map A L eta P)
      (total-map-inverts-lifts A L W rezk-L eta inverts P inner-P)
  :=
    localization-total-type-at-lifted-marks-of-exponentiable-family funext extext A L W rezk-L eta inverts universal P inner-P
      (is-segal-exponentiable-family-from-cartesian-and-cocartesian-lifts
        funext extext L P inner-P rezk-P cart-P cocart-P)

#def grothendieck-localization-of-descent-total-with-classifier-lifts-in-both-directions
  ( I L X : U)
  ( Y : I → U)
  ( lifts : has-cocartesian-lifts I Y)
  ( rezk-L : is-rezk L)
  ( eta : grothendieck-descent-base I Y → L)
  ( inverts : sends-marked-arrows-to-isos (grothendieck-descent-base I Y)
    (grothendieck-descent-marking I Y lifts) L (first rezk-L) eta)
  ( universal : is-marked-localization (grothendieck-descent-base I Y) L
    (grothendieck-descent-marking I Y lifts) (first rezk-L) eta inverts)
  ( rezk-X : is-rezk X)
  ( P : X → U)
  ( inner-P : is-inner-family X P)
  ( cocart-P : has-cocartesian-lifts X P)
  ( R : grothendieck-descent-base I Y → U)
  ( f : maps-inverting-marking (grothendieck-descent-base I Y) (grothendieck-descent-marking I Y lifts) X (first rezk-X))
  ( classified : (a : grothendieck-descent-base I Y) → Equiv (R a) (P (first f a)))
  ( funext : FunExt)
  ( extext : ExtExt)
  ( rezk-P : (x : X) → is-rezk (P x))
  ( cart-P : has-cartesian-lifts X P)
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    grothendieck-localization-of-descent-total-with-exponentiable-classifier
      I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext
      (is-segal-exponentiable-family-from-cartesian-and-cocartesian-lifts
        funext extext X P inner-P rezk-P cart-P cocart-P)
```
