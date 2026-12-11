# The actual pullback square of the two chosen loop maps

For a chosen pointed Segal fiber structure, the two loop boundaries
into the mixed span fiber receive the actual chosen loop maps
of the span legs. The simultaneous-fiber test calculation compares
the actual representable cone classifier with this two-coordinate
pullback. The projection computations are for the maps obtained by
applying the actual loop function to the supplied span. The decoder
retains the full test cone and identifies its identity type with the
identity type of the source loop. See Cnossen,
Definitions 1.3.13 and 4.1.5 and the proof of Theorem 4.2.2.

```rzk
#lang rzk-1

#section chosen-loop-span

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z

#def equiv-hom-to-chosen-loop-path-at-test uses (extext A seg-A z zero-z fibers)
  ( t v : A)
  : let ov := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let zero := zero-morphism A seg-A z zero-z t v in
    Equiv (hom A t ov) (zero = zero)
  :=
    let (ov , (p , square)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v in
    (represented-path-in-loop-square extext A seg-A z zero-z t v ov p ,
      is-equiv-represented-path-in-loop-square extext A seg-A z zero-z t v ov p square)

#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def equiv-actual-loop-span-test-to-simultaneous-boundary-cones
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let Pure := simultaneous-loop-boundary-cones D V W F G zx zy zw af ag in
    Equiv Cone Pure
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let (dy , first-test) := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let (dw , second-test) := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let Y := hom A t (O y) in
    let Z := hom A t (O w) in
    let H := hom A t a in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let py := equiv-hom-to-chosen-loop-path-at-test t y in
    let pw := equiv-hom-to-chosen-loop-path-at-test t w in
    let Mixed := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let E := equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t in
    let left := postcomp-is-segal A seg-A (O y) a dy t in
    let right := postcomp-is-segal A seg-A (O w) a dw t in
    let pure-left := first-simultaneous-loop-boundary D V W F G zx zy zw af ag in
    let pure-right := second-simultaneous-loop-boundary D V W F G zx zy zw af ag in
    let Q := zy = zy in
    let R := zw = zw in
    let left-path := \ (h : Y) → rev Mixed (first E (left h)) (pure-left (first py h)) (first-test t h) in
    let right-path := second-test t in
    let map := map-homotopy-pullback-of-cospans Y Z H Q R Mixed left right pure-left pure-right
      (first py) (first pw) (first E) left-path right-path in
    (map , is-equiv-map-homotopy-pullback-of-equivalent-cospans
      Y Z H Q R Mixed left right pure-left pure-right (first py) (first pw) (first E) left-path right-path
      (second py) (second pw) (second E))

#def actual-loop-span-test-equivalence uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    Σ (E : Equiv (hom A t (O x)) Cone) ,
      product
        ((h : hom A t (O x)) → first (second (first E h)) =
          comp-is-segal A seg-A t (O x) (O y) h (ap-hom A A O x y f))
        ((h : hom A t (O x)) → first (first E h) =
          comp-is-segal A seg-A t (O x) (O w) h (ap-hom A A O x w g))
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let X := hom A t (O x) in
    let Y := hom A t (O y) in
    let Z := hom A t (O w) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let px := equiv-hom-to-chosen-loop-path-at-test t x in
    let py := equiv-hom-to-chosen-loop-path-at-test t y in
    let pw := equiv-hom-to-chosen-loop-path-at-test t w in
    let Q := zy = zy in
    let R := zw = zw in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let Pure := simultaneous-loop-boundary-cones D V W F G zx zy zw af ag in
    let iso := equiv-actual-loop-span-test-to-simultaneous-boundary-cones t in
    let encode := source-loop-to-simultaneous-boundary-cone D V W F G zx zy zw af ag in
    let pure-equiv : Equiv (zx = zx) Pure := (encode ,
      is-equiv-source-loop-to-simultaneous-boundary-cone D V W F G zx zy zw af ag) in
    let comp-equiv := equiv-comp X (zx = zx) Cone px
      (equiv-comp (zx = zx) Pure Cone pure-equiv (inv-equiv Cone Pure iso)) in
    ( comp-equiv
    , ( (\ (h : X) →
          let c := first comp-equiv h in
          let goal := comp-is-segal A seg-A t (O x) (O y) h (ap-hom A A O x y f) in
          let y0 := first (second c) in
          let map-path := inv-equiv-cancel' Cone Pure iso (encode (first px h)) in
          let q := first (second (encode (first px h))) in
          let projection := ap Pure Q (first iso c) (encode (first px h))
            (\ raw → first (second raw)) map-path in
          let actual := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x y f h in
          let agrees := concat Q (first py y0) q (first py goal) projection (rev Q (first py goal) q actual) in
          first (inv-equiv (y0 = goal) (first py y0 = first py goal)
            (equiv-ap-is-equiv Y Q (first py) (second py) y0 goal)) agrees)
      , (\ (h : X) →
          let c := first comp-equiv h in
          let goal := comp-is-segal A seg-A t (O x) (O w) h (ap-hom A A O x w g) in
          let w0 := first c in
          let map-path := inv-equiv-cancel' Cone Pure iso (encode (first px h)) in
          let r := first (encode (first px h)) in
          let projection := ap Pure R (first iso c) (encode (first px h)) (\ raw → first raw) map-path in
          let actual := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x w g h in
          let agrees := concat R (first pw w0) r (first pw goal) projection (rev R (first pw goal) r actual) in
          first (inv-equiv (w0 = goal) (first pw w0 = first pw goal)
            (equiv-ap-is-equiv Z R (first pw) (second pw) w0 goal)) agrees)))

#def equiv-actual-loop-span-test-cones-to-source-loop
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    Equiv Cone (zx = zx)
  :=
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let Pure := simultaneous-loop-boundary-cones D V W F G zx zy zw af ag in
    equiv-comp Cone Pure (zx = zx)
      (equiv-actual-loop-span-test-to-simultaneous-boundary-cones t)
      (equiv-simultaneous-loop-boundary-cones-to-loops D V W F G zx zy zw af ag)

#def actual-loop-span-test-cone-source-path-computation
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let Mixed := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    (c : Cone) →
    let image := first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones t) c in
    let left := first-simultaneous-loop-boundary D V W F G zx zy zw af ag (first (second image)) in
    let right := second-simultaneous-loop-boundary D V W F G zx zy zw af ag (first image) in
    first (equiv-actual-loop-span-test-cones-to-source-loop t) c =
      ap Mixed D left right (\ p → first p) (second (second image))
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    \ c → simultaneous-boundary-cone-decoder-is-source-projection D V W F G zx zy zw af ag
      (first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones t) c)

#def actual-loop-span-test-equivalence-source-loop
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    (h : hom A t (O x)) →
    first (equiv-actual-loop-span-test-cones-to-source-loop t)
      (first (first (actual-loop-span-test-equivalence t)) h) =
      first (equiv-hom-to-chosen-loop-path-at-test t x) h
  :=
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let Pure := simultaneous-loop-boundary-cones D V W F G zx zy zw af ag in
    let span-map := equiv-actual-loop-span-test-to-simultaneous-boundary-cones t in
    let pure-decoder := equiv-simultaneous-loop-boundary-cones-to-loops D V W F G zx zy zw af ag in
    let encode := source-loop-to-simultaneous-boundary-cone D V W F G zx zy zw af ag in
    \ h →
      let l := first (equiv-hom-to-chosen-loop-path-at-test t x) h in
      let c := first (inv-equiv Cone Pure span-map) (encode l) in
      let step := ap Pure (zx = zx) (first span-map c) (encode l) (first pure-decoder)
        (inv-equiv-cancel' Cone Pure span-map (encode l)) in
      concat (zx = zx) (first pure-decoder (first span-map c)) (first pure-decoder (encode l)) l step
        (simultaneous-boundary-cone-source-loop-roundtrip D V W F G zx zy zw af ag l)

#def eq-actual-loop-span-test-cones-of-eq-source-loop
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    (c c' : Cone) →
    (first (equiv-actual-loop-span-test-cones-to-source-loop t) c =
      first (equiv-actual-loop-span-test-cones-to-source-loop t) c') → c = c'
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let zero := zero-morphism A seg-A z zero-z t x in
    let E := equiv-actual-loop-span-test-cones-to-source-loop t in
    \ c c' p → first (inv-equiv (c = c') (first E c = first E c')
      (equiv-ap-is-equiv Cone (zero = zero) (first E) (second E) c c')) p

#def chosen-loop-span-test-identity-marks uses (extext A seg-A z zero-z fibers x y w f g)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    let c := first (first (actual-loop-span-test-equivalence (O x))) (id-hom A (O x)) in
    product (first (second c) = omega-f) (first c = omega-g)
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    let tests := actual-loop-span-test-equivalence in
    let id := id-hom A (O x) in
    let top := first (second (tests (O x))) id in
    let left := second (second (tests (O x))) id in
    let c := first (first (tests (O x))) id in
    ( concat (hom A (O x) (O y)) (first (second c)) (comp-is-segal A seg-A (O x) (O x) (O y) id omega-f) omega-f top
        (id-comp-is-segal A seg-A (O x) (O y) omega-f)
    , concat (hom A (O x) (O w)) (first c) (comp-is-segal A seg-A (O x) (O x) (O w) id omega-g) omega-g left
        (id-comp-is-segal A seg-A (O x) (O w) omega-g))

#variable funext : FunExt

#def actual-chosen-loop-span-pullback uses (funext extext A seg-A z zero-z fibers x y w f g)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    Σ (p : comp-is-segal A seg-A (O x) (O y) a omega-f dy =
        comp-is-segal A seg-A (O x) (O w) a omega-g dw) ,
      has-pullback-hom-mapping-property extext A seg-A (O x) (O y) (O w) a omega-f omega-g dy dw p
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    let tests := actual-loop-span-test-equivalence in
    let (top , left) := chosen-loop-span-test-identity-marks in
    pullback-square-from-test-equivalence-with-actual-legs funext extext A seg-A (O x) (O y) (O w) a
      omega-f omega-g dy dw (\ (v : A) → first (tests v)) top left

#def actual-chosen-loop-span-pullback-classifier-comparison
  uses (funext extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    (h : hom A t (O x)) →
    first (first (actual-loop-span-test-equivalence t)) h =
    restrict-hom-to-pullback-cone extext A seg-A (O x) (O y) (O w) a omega-f omega-g dy dw
      (first actual-chosen-loop-span-pullback) t h
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    let tests := actual-loop-span-test-equivalence in
    let (top , left) := chosen-loop-span-test-identity-marks in
    test-equivalence-agrees-with-actual-pullback-classifier funext extext A seg-A (O x) (O y) (O w) a
      omega-f omega-g dy dw (\ (v : A) → first (tests v)) top left t

#def actual-chosen-loop-span-pullback-classifier-source-loop
  uses (funext extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    (h : hom A t (O x)) →
    first (equiv-actual-loop-span-test-cones-to-source-loop t)
      (restrict-hom-to-pullback-cone extext A seg-A (O x) (O y) (O w) a omega-f omega-g dy dw
        (first actual-chosen-loop-span-pullback) t h) =
    first (equiv-hom-to-chosen-loop-path-at-test t x) h
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let omega-f := ap-hom A A O x y f in
    let omega-g := ap-hom A A O x w g in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw t in
    let zero := zero-morphism A seg-A z zero-z t x in
    let decoder := first (equiv-actual-loop-span-test-cones-to-source-loop t) in
    \ h →
      let c := first (first (actual-loop-span-test-equivalence t)) h in
      let run := restrict-hom-to-pullback-cone extext A seg-A (O x) (O y) (O w) a omega-f omega-g dy dw
        (first actual-chosen-loop-span-pullback) t h in
      let l := first (equiv-hom-to-chosen-loop-path-at-test t x) h in
      let agrees := actual-chosen-loop-span-pullback-classifier-comparison t h in
      concat (zero = zero) (decoder run) (decoder c) l
        (ap Cone (zero = zero) run c decoder (rev Cone c run agrees))
        (actual-loop-span-test-equivalence-source-loop t h)

#end chosen-loop-span
```
