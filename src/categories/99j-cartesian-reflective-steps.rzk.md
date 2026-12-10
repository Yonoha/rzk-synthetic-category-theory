# Cartesian arrows in a reflective pushout step

A reflective step is the colimit of the span formed by the counit
\(\varepsilon_x:F(Rx)\to x\) and the image of the unit
\(F(\eta_{Rx}):F(Rx)\to F(VG(Rx))\). In Artin gluing, the two maps
used to test an object are \(\varepsilon_x\) and \(\eta_{Rx}\).
The finite step compares the two natural transformations on
this span and then takes their colimits. This is the pushout step
in [Sattler–Wärn, Lemma 4.5](https://arxiv.org/pdf/2603.28688#page=15).

```rzk
#lang rzk-1

#def reflective-span-shape ( (t , s) : 2 × 2) : TOPE := (s ≡ 0₂) ∨ (t ≡ 0₂)

#def realised-reflective-span : U := realised-shape (2 × 2) reflective-span-shape

#def reflective-span-source : realised-reflective-span :=
  realised-shape-point (2 × 2) reflective-span-shape (0₂ , 0₂)

#def reflective-span-left : realised-reflective-span :=
  realised-shape-point (2 × 2) reflective-span-shape (1₂ , 0₂)

#def reflective-span-right : realised-reflective-span :=
  realised-shape-point (2 × 2) reflective-span-shape (0₂ , 1₂)

#def reflective-span-left-arrow
  : hom realised-reflective-span reflective-span-source reflective-span-left
  := \ t → realised-shape-point (2 × 2) reflective-span-shape (t , 0₂)

#def reflective-span-right-arrow
  : hom realised-reflective-span reflective-span-source reflective-span-right
  := \ t → realised-shape-point (2 × 2) reflective-span-shape (0₂ , t)

#def reflective-span-diagram
  ( C : U)
  ( a b c : C)
  ( f : hom C a b)
  ( g : hom C a c)
  : realised-reflective-span → C
  :=
    rec-realised-shape (2 × 2) reflective-span-shape C
      (\ (t , s) → recOR (s ≡ 0₂ ↦ f t, t ≡ 0₂ ↦ g s))

#def arrow-class ( C : U) : U := (x y : C) → hom C x y → U

#def is-closed-under-composition-of-arrows
  ( C : U)
  ( K : arrow-class C)
  : U
  :=
    (x y z : C) → (f : hom C x y) → (g : hom C y z) → (h : hom C x z) →
    hom2 C x y z f g h → K x y f → K y z g → K x z h

#def is-closed-under-cancellation-of-second-arrow
  ( C : U)
  ( K : arrow-class C)
  : U
  :=
    (x y z : C) → (f : hom C x y) → (g : hom C y z) → (h : hom C x z) →
    hom2 C x y z f g h → K y z g → K x z h → K x y f

#def preserves-arrow-class
  ( C D : U)
  ( K : arrow-class C)
  ( L : arrow-class D)
  ( F : C → D)
  : U
  := (x y : C) → (f : hom C x y) → K x y f → L (F x) (F y) (ap-hom C D F x y f)

#def span-edges-belong-to-arrow-class
  ( C : U)
  ( K : arrow-class C)
  ( S : realised-reflective-span → C)
  : U
  :=
    product
      (K (S reflective-span-source) (S reflective-span-left) (\ t → S (reflective-span-left-arrow t)))
      (K (S reflective-span-source) (S reflective-span-right) (\ t → S (reflective-span-right-arrow t)))

#def colimit-legs-of-spans-belong-to-arrow-class
  ( C : U)
  ( K : arrow-class C)
  : U
  :=
    (S : realised-reflective-span → C) → (c : colimit realised-reflective-span C S) →
    span-edges-belong-to-arrow-class C K S →
    (i : realised-reflective-span) → K (S i) (first (first c)) (\ t → second (first c) t i)

#def colimit-maps-of-spans-belong-to-arrow-class
  ( C : U)
  ( K : arrow-class C)
  : U
  :=
    let I := realised-reflective-span in
    (S T : I → C) → (c : colimit I C S) → (d : colimit I C T) →
    (e : hom (I → C) S T) → (k : hom C (first (first c)) (first (first d))) →
    is-compatible-cocone-map I C S T (first c) (first d) e k →
    span-edges-belong-to-arrow-class C K S → span-edges-belong-to-arrow-class C K T →
    K (S reflective-span-source) (T reflective-span-source) (\ t → e t reflective-span-source) →
    K (S reflective-span-left) (T reflective-span-left) (\ t → e t reflective-span-left) →
    K (S reflective-span-right) (T reflective-span-right) (\ t → e t reflective-span-right) →
    K (first (first c)) (first (first d)) k

#def arrow-class-of-source-component-by-naturality
  ( C D : U)
  ( seg-D : is-segal D)
  ( K : arrow-class D)
  ( compose : is-closed-under-composition-of-arrows D K)
  ( cancel : is-closed-under-cancellation-of-second-arrow D K)
  ( F G : C → D)
  ( alpha : hom (C → D) F G)
  ( x y : C)
  ( k : hom C x y)
  ( Fk : K (F x) (F y) (ap-hom C D F x y k))
  ( Gk : K (G x) (G y) (ap-hom C D G x y k))
  ( alpha-y : K (F y) (G y) (\ t → alpha t y))
  : K (F x) (G x) (\ t → alpha t x)
  :=
    let f := ap-hom C D F x y k in
    let g := ap-hom C D G x y k in
    let u : hom D (F x) (G x) := \ t → alpha t x in
    let v : hom D (F y) (G y) := \ t → alpha t y in
    let h := comp-is-segal D seg-D (F x) (F y) (G y) f v in
    let l := comp-is-segal D seg-D (F x) (G x) (G y) u g in
    let h-K := compose (F x) (F y) (G y) f v h
      (witness-comp-is-segal D seg-D (F x) (F y) (G y) f v) Fk alpha-y in
    let l-K := transport (hom D (F x) (G y)) (K (F x) (G y)) h l
      (naturality-nat-trans-is-segal C D seg-D F G alpha x y k) h-K in
    cancel (F x) (G x) (G y) u g l (witness-comp-is-segal D seg-D (F x) (G x) (G y) u g) Gk l-K

#def postcompose-colimit-with-preserving-map
  ( I C D : U)
  ( p : C → D)
  ( preserves : preserves-colimits-of-shape I C D p)
  ( S : I → C)
  ( c : colimit I C S)
  : colimit I D (\ i → p (S i))
  := (postcompose-cocone-with-map I C D S p (first c) , preserves S c)
```


## The span conditions for an Artin gluing

The two local hypotheses on spans are imposed in the arrow
category of \(B\), where cartesian arrows describe pullback
squares. The descent hypothesis checks the two edges of the
span. The interchange hypothesis checks both spans and the
three components of their comparison. Both hypotheses transfer
to \(\operatorname{Gl}(p)\) by projecting its colimit cocones.

```rzk
#def arrow-span-descent
  ( B : U)
  : U
  :=
    let I := realised-reflective-span in
    let C := artin-gluing B B (identity B) in
    let K := is-cartesian-artin-gluing-arrow B B (identity B) in
    (S : I → C) → (c : cocone I C S) → arrow-cocone-has-colimit-projections I B S c →
    span-edges-belong-to-arrow-class C K S →
    (i : I) → K (S i) (first c) (\ t → second c t i)

#def arrow-span-interchange
  ( B : U)
  : U
  :=
    let I := realised-reflective-span in
    let C := artin-gluing B B (identity B) in
    let K := is-cartesian-artin-gluing-arrow B B (identity B) in
    (S T : I → C) → (c : cocone I C S) → (d : cocone I C T) →
    (e : hom (I → C) S T) → (k : hom C (first c) (first d)) →
    is-compatible-cocone-map I C S T c d e k →
    arrow-cocone-has-colimit-projections I B S c → arrow-cocone-has-colimit-projections I B T d →
    span-edges-belong-to-arrow-class C K S → span-edges-belong-to-arrow-class C K T →
    K (S reflective-span-source) (T reflective-span-source) (\ t → e t reflective-span-source) →
    K (S reflective-span-left) (T reflective-span-left) (\ t → e t reflective-span-left) →
    K (S reflective-span-right) (T reflective-span-right) (\ t → e t reflective-span-right) →
    K (first c) (first d) k

#def artin-gluing-cartesian-span-colimit-legs
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : realised-reflective-span → A) → colimit realised-reflective-span A F)
  ( colims-B : (F : realised-reflective-span → B) → colimit realised-reflective-span B F)
  ( preserves : preserves-colimits-of-shape realised-reflective-span A B p)
  ( descent : arrow-span-descent B)
  : colimit-legs-of-spans-belong-to-arrow-class (artin-gluing A B p) (is-cartesian-artin-gluing-arrow A B p)
  :=
    let I := realised-reflective-span in
    let C := artin-gluing A B p in
    let Ar := artin-gluing B B (identity B) in
    let j := artin-gluing-into-arrows A B p in
    let transfer := is-cartesian-artin-gluing-arrow-iff-image-is-cartesian extext A B seg-B p in
    \ S c (left , right) i →
      second (transfer (S i) (first (first c)) (\ t → second (first c) t i))
        (descent (\ z → j (S z)) (postcompose-cocone-with-map I C Ar S j (first c))
          (artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
            funext extext I A B seg-A seg-B p colims-A colims-B preserves S c)
          ( first (transfer (S reflective-span-source) (S reflective-span-left)
              (\ t → S (reflective-span-left-arrow t))) left
          , first (transfer (S reflective-span-source) (S reflective-span-right)
              (\ t → S (reflective-span-right-arrow t))) right) i)

#def artin-gluing-cartesian-span-colimit-maps
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : realised-reflective-span → A) → colimit realised-reflective-span A F)
  ( colims-B : (F : realised-reflective-span → B) → colimit realised-reflective-span B F)
  ( preserves : preserves-colimits-of-shape realised-reflective-span A B p)
  ( interchange : arrow-span-interchange B)
  : colimit-maps-of-spans-belong-to-arrow-class (artin-gluing A B p) (is-cartesian-artin-gluing-arrow A B p)
  :=
    let I := realised-reflective-span in
    let C := artin-gluing A B p in
    let Ar := artin-gluing B B (identity B) in
    let j := artin-gluing-into-arrows A B p in
    let projections := artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
      funext extext I A B seg-A seg-B p colims-A colims-B preserves in
    let transfer := is-cartesian-artin-gluing-arrow-iff-image-is-cartesian extext A B seg-B p in
    let span-transfer :
      (S : I → C) → span-edges-belong-to-arrow-class C (is-cartesian-artin-gluing-arrow A B p) S →
      span-edges-belong-to-arrow-class Ar (is-cartesian-artin-gluing-arrow B B (identity B)) (\ i → j (S i)) :=
      \ S (left , right) →
        (first (transfer (S reflective-span-source) (S reflective-span-left) (\ t → S (reflective-span-left-arrow t))) left ,
         first (transfer (S reflective-span-source) (S reflective-span-right) (\ t → S (reflective-span-right-arrow t))) right) in
    \ S T c d e k compatible span-S span-T source left right →
      second (transfer (first (first c)) (first (first d)) k)
        (interchange (\ i → j (S i)) (\ i → j (T i))
          (postcompose-cocone-with-map I C Ar S j (first c))
          (postcompose-cocone-with-map I C Ar T j (first d))
          (\ t i → j (e t i)) (\ t → j (k t)) (\ ts i → j (compatible ts i))
          (projections S c) (projections T d) (span-transfer S span-S) (span-transfer T span-T)
          (first (transfer (S reflective-span-source) (T reflective-span-source) (\ t → e t reflective-span-source)) source)
          (first (transfer (S reflective-span-left) (T reflective-span-left) (\ t → e t reflective-span-left)) left)
          (first (transfer (S reflective-span-right) (T reflective-span-right) (\ t → e t reflective-span-right)) right))


#def artin-gluing-cartesian-class-composition-of-arrows
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  : is-closed-under-composition-of-arrows (artin-gluing A B p) (is-cartesian-artin-gluing-arrow A B p)
  :=
    let P := artin-gluing-over-domain A B p in
    let inner-P := is-inner-artin-gluing-over-domain extext A B seg-A seg-B p in
    \ (b , (a , h)) (b' , (a' , h')) (b'' , (a'' , h'')) f g k T →
      is-cartesian-composite extext A P inner-P a a' a''
        (\ t → first (second (f t))) (\ t → first (second (g t))) (\ t → first (second (k t)))
        (\ ts → first (second (T ts))) (b , h) (b' , h') (b'' , h'')
        (\ t → (first (f t) , second (second (f t))))
        (\ t → (first (g t) , second (second (g t))))
        (\ t → (first (k t) , second (second (k t))))
        (\ ts → (first (T ts) , second (second (T ts))))


#def artin-gluing-cartesian-class-cancellation-of-second-arrow
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  : is-closed-under-cancellation-of-second-arrow (artin-gluing A B p) (is-cartesian-artin-gluing-arrow A B p)
  :=
    let P := artin-gluing-over-domain A B p in
    let inner-P := is-inner-artin-gluing-over-domain extext A B seg-A seg-B p in
    \ (b , (a , h)) (b' , (a' , h')) (b'' , (a'' , h'')) f g k T →
      is-cartesian-first-edge-of-cartesian-composite extext A P inner-P a a' a''
        (\ t → first (second (f t))) (\ t → first (second (g t))) (\ t → first (second (k t)))
        (\ ts → first (second (T ts))) (b , h) (b' , h') (b'' , h'')
        (\ t → (first (f t) , second (second (f t))))
        (\ t → (first (g t) , second (second (g t))))
        (\ t → (first (k t) , second (second (k t))))
        (\ ts → (first (T ts) , second (second (T ts))))
```


## The finite reflective step

The naturality squares determine the components at the common
source of the two spans. On each of these squares, the other
three edges are in the arrow class, so composition and
cancellation give the fourth. The maps between the pushouts
are then in the arrow class by span interchange.

```rzk
#section cartesian-reflective-step

#variables D X Y : U
#variable seg-D : is-segal D
#variable seg-X : is-segal X
#variable F : D → X
#variable R : X → D
#variable G : D → Y
#variable V : Y → D
#variable adj-F : is-transposing-adj D X F R
#variable adj-G : is-transposing-adj D Y G V
#variable K-D : arrow-class D
#variable K-X : arrow-class X

#def reflective-step-span
  uses (D X Y F R G V adj-F adj-G)
  ( x : X)
  : realised-reflective-span → X
  :=
    reflective-span-diagram X (F (R x)) x (F (V (G (R x))))
      (reflective-step-counit D X F R adj-F x)
      (reflective-step-image-of-unit D X Y F G R V adj-G x)

#def is-good-for-reflective-step
  uses (D X Y F R G V adj-F adj-G K-D K-X)
  ( x : X)
  : U
  :=
    product
      (K-X (F (R x)) x (reflective-step-counit D X F R adj-F x))
      (K-D (R x) (V (G (R x))) (transposing-unit-component D Y G V adj-G (R x)))

#variable compose-D : is-closed-under-composition-of-arrows D K-D
#variable compose-X : is-closed-under-composition-of-arrows X K-X
#variable cancel-D : is-closed-under-cancellation-of-second-arrow D K-D
#variable cancel-X : is-closed-under-cancellation-of-second-arrow X K-X
#variable preserves-R : preserves-arrow-class X D K-X K-D R
#variable preserves-VG : preserves-arrow-class D D K-D K-D (\ z → V (G z))
#variable preserves-F : (a b : D) → (k : hom D a b) → K-D a b k →
  K-D b (V (G b)) (transposing-unit-component D Y G V adj-G b) →
  K-X (F a) (F b) (ap-hom D X F a b k)
#variable good-on-image : (y : Y) → is-good-for-reflective-step (F (V y))
#variable unit-on-right-image : (y : Y) →
  K-D (V y) (V (G (V y))) (transposing-unit-component D Y G V adj-G (V y))
#variable preserves-colimits-R : preserves-colimits-of-shape realised-reflective-span X D R
#variable preserves-colimits-VGR : preserves-colimits-of-shape realised-reflective-span X D (\ z → V (G (R z)))
#variable preserves-colimits-FR : preserves-colimits-of-shape realised-reflective-span X X (\ z → F (R z))
#variable interchange-D : colimit-maps-of-spans-belong-to-arrow-class D K-D
#variable interchange-X : colimit-maps-of-spans-belong-to-arrow-class X K-X
#variable descent-X : colimit-legs-of-spans-belong-to-arrow-class X K-X

#def reflective-step-preserves-goodness-and-leg
  uses (D X Y seg-D seg-X F R G V adj-F adj-G K-D K-X compose-D compose-X cancel-D cancel-X
    preserves-R preserves-VG preserves-F good-on-image unit-on-right-image
    preserves-colimits-R preserves-colimits-VGR preserves-colimits-FR interchange-D interchange-X descent-X)
  ( x : X)
  ( good : is-good-for-reflective-step x)
  ( c : colimit realised-reflective-span X (reflective-step-span x))
  : product
      (is-good-for-reflective-step (first (first c)))
      (K-X x (first (first c)) (\ t → second (first c) t reflective-span-left))
  :=
    let I := realised-reflective-span in
    let S := reflective-step-span x in
    let sx := first (first c) in
    let m := F (R x) in
    let n := F (V (G (R x))) in
    let VGR : X → D := \ z → V (G (R z)) in
    let FR : X → X := \ z → F (R z) in
    let eps : hom (X → X) FR (identity X) :=
      \ t z → transposing-counit-component D X F R adj-F z t in
    let u : hom (X → D) R VGR :=
      \ t z → transposing-unit-component D Y G V adj-G (R z) t in
    let left := reflective-step-counit D X F R adj-F x in
    let right := reflective-step-image-of-unit D X Y F G R V adj-G x in
    let eps-x := first good in
    let u-x := second good in
    let good-n := good-on-image (G (R x)) in
    let right-is-in-class := preserves-F (R x) (V (G (R x)))
      (transposing-unit-component D Y G V adj-G (R x)) u-x (unit-on-right-image (G (R x))) in
    let r-left := ap-hom X D R m x left in
    let r-right := ap-hom X D R m n right in
    let r-left-in-class := preserves-R m x left eps-x in
    let r-right-in-class := preserves-R m n right right-is-in-class in
    let vgr-left-in-class := preserves-VG (R m) (R x) r-left r-left-in-class in
    let vgr-right-in-class := preserves-VG (R m) (R n) r-right r-right-in-class in
    let fr-left-in-class := preserves-F (R m) (R x) r-left r-left-in-class u-x in
    let fr-right-in-class := preserves-F (R m) (R n) r-right r-right-in-class (second good-n) in
    let u-m := arrow-class-of-source-component-by-naturality X D seg-D K-D compose-D cancel-D
      R VGR u m x left r-left-in-class vgr-left-in-class u-x in
    let eps-m := arrow-class-of-source-component-by-naturality X X seg-X K-X compose-X cancel-X
      FR (identity X) eps m x left fr-left-in-class eps-x eps-x in
    let c-R := postcompose-colimit-with-preserving-map I X D R preserves-colimits-R S c in
    let c-VGR := postcompose-colimit-with-preserving-map I X D VGR preserves-colimits-VGR S c in
    let c-FR := postcompose-colimit-with-preserving-map I X X FR preserves-colimits-FR S c in
    let u-sx := interchange-D (\ i → R (S i)) (\ i → VGR (S i)) c-R c-VGR
      (\ t i → u t (S i)) (\ t → u t sx) (\ (t , r) i → u t (second (first c) r i))
      (r-left-in-class , r-right-in-class) (vgr-left-in-class , vgr-right-in-class)
      u-m u-x (second good-n) in
    let eps-sx := interchange-X (\ i → FR (S i)) S c-FR c
      (\ t i → eps t (S i)) (\ t → eps t sx) (\ (t , r) i → eps t (second (first c) r i))
      (fr-left-in-class , fr-right-in-class) (eps-x , right-is-in-class)
      eps-m eps-x (first good-n) in
    ((eps-sx , u-sx) , descent-X S c (eps-x , right-is-in-class) reflective-span-left)


#variable choose-step : (x : X) → colimit realised-reflective-span X (reflective-step-span x)
#variable initial : X

#def cartesian-reflective-sequence
  uses (D X Y F R G V adj-F adj-G choose-step initial)
  : sequence-index → X
  := rec-sequence-index X initial (\ _ x → first (first (choose-step x)))

#def cartesian-reflective-sequence-arrow
  uses (D X Y F R G V adj-F adj-G choose-step initial)
  ( n : sequence-index)
  : hom X (cartesian-reflective-sequence n) (cartesian-reflective-sequence (sequence-next n))
  := \ t → second (first (choose-step (cartesian-reflective-sequence n))) t reflective-span-left

#def stages-of-reflective-sequence-are-good-and-arrows-are-in-class
  uses (D X Y seg-D seg-X F R G V adj-F adj-G K-D K-X compose-D compose-X cancel-D cancel-X
    preserves-R preserves-VG preserves-F good-on-image unit-on-right-image
    preserves-colimits-R preserves-colimits-VGR preserves-colimits-FR interchange-D interchange-X descent-X
    choose-step initial)
  ( good-initial : is-good-for-reflective-step initial)
  : product
      ((n : sequence-index) → is-good-for-reflective-step (cartesian-reflective-sequence n))
      ((n : sequence-index) → K-X (cartesian-reflective-sequence n)
        (cartesian-reflective-sequence (sequence-next n)) (cartesian-reflective-sequence-arrow n))
  :=
    let S := cartesian-reflective-sequence in
    let advance : (n : sequence-index) → is-good-for-reflective-step (S n) →
      product (is-good-for-reflective-step (S (sequence-next n)))
        (K-X (S n) (S (sequence-next n)) (cartesian-reflective-sequence-arrow n)) :=
      \ n good → reflective-step-preserves-goodness-and-leg (S n) good (choose-step (S n)) in
    let good-stage := ind-sequence-index (\ n → is-good-for-reflective-step (S n)) good-initial
      (\ n good → first (advance n good)) in
    (good-stage , \ n → second (advance n (good-stage n)))

#end cartesian-reflective-step
```


## The unit on the image of the right adjoint

Full faithfulness of \(V\) makes precomposition with \(\eta_{Vy}\)
an equivalence on maps into objects in the image of \(V\).
Testing at \(Vy\) provides one inverse, and testing at \(VG(Vy)\)
proves the other inverse law.

```rzk
#def reflective-unit-on-right-image-is-iso
  ( extext : ExtExt)
  ( D Y : U)
  ( seg-D : is-segal D)
  ( seg-Y : is-segal Y)
  ( G : D → Y)
  ( V : Y → D)
  ( adj : is-transposing-adj D Y G V)
  ( full : (y y' : Y) → is-equiv (hom Y y y') (hom D (V y) (V y')) (ap-hom Y D V y y'))
  ( y : Y)
  : is-iso-arrow D seg-D (V y) (V (G (V y))) (transposing-unit-component D Y G V adj (V y))
  :=
    let a := V y in
    let b := V (G a) in
    let u := transposing-unit-component D Y G V adj a in
    let E := hom D b a in
    let H := hom D a a in
    let pre-a := precomp-is-segal D seg-D a b u a in
    let eq-a : Equiv E H := (pre-a ,
      is-equiv-precomposition-with-reflective-unit D Y seg-D seg-Y G V adj a y (full (G a) y)) in
    let g := first (inv-equiv E H eq-a) (id-hom D a) in
    let left := inv-equiv-cancel' E H eq-a (id-hom D a) in
    let K := hom D b b in
    let M := hom D a b in
    let pre-b := precomp-is-segal D seg-D a b u b in
    let eq-b : Equiv K M := (pre-b ,
      is-equiv-precomposition-with-reflective-unit D Y seg-D seg-Y G V adj a (G a) (full (G a) (G a))) in
    let gu := comp-is-segal D seg-D b a b g u in
    let ug := comp-is-segal D seg-D a b a u g in
    let first-id := comp-is-segal D seg-D a a b (id-hom D a) u in
    let other := triple-concat M (pre-b gu)
      (comp-is-segal D seg-D a a b ug u) first-id u
      (rev-associative-is-segal extext D seg-D a b a b u g u)
      (ap H M ug (id-hom D a) (\ t → comp-is-segal D seg-D a a b t u) left)
      (id-comp-is-segal D seg-D a b u) in
    let right := eq-from-equivalence-image K M eq-b gu (id-hom D b)
      (zig-zag-concat M (pre-b gu) u (pre-b (id-hom D b)) other
        (comp-id-is-segal D seg-D a b u)) in
    ((g , left) , (g , right))
```


```rzk
#def is-cartesian-artin-gluing-isomorphism
  ( extext : ExtExt)
  ( A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( p : A → B)
  ( x y : artin-gluing A B p)
  ( h : hom (artin-gluing A B p) x y)
  ( iso : is-iso-arrow (artin-gluing A B p)
      (is-segal-artin-gluing extext A B (first rezk-A) (first rezk-B) p) x y h)
  : is-cartesian-artin-gluing-arrow A B p x y h
  :=
    let P := artin-gluing-over-domain A B p in
    let C := artin-gluing A B p in
    let E := total-type A P in
    let inner-P := is-inner-artin-gluing-over-domain extext A B (first rezk-A) (first rezk-B) p in
    let rezk-E := is-rezk-artin-gluing-over-domain extext A B rezk-A rezk-B p in
    let reorder := first (equiv-artin-gluing-total-over-domain A B p) in
    let reordered := ap-hom C E reorder x y h in
    let reordered-iso := ap-hom-is-iso-arrow C E
      (is-segal-artin-gluing extext A B (first rezk-A) (first rezk-B) p) (first rezk-E) reorder x y h iso in
    is-cartesian-iso-in-rezk-total-type A P inner-P rezk-E (reorder x) (reorder y) (reordered , reordered-iso)

#def reflective-unit-on-right-image-is-cartesian-in-artin-gluing
  ( extext : ExtExt)
  ( A B Y : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( seg-Y : is-segal Y)
  ( p : A → B)
  ( G : artin-gluing A B p → Y)
  ( V : Y → artin-gluing A B p)
  ( adj : is-transposing-adj (artin-gluing A B p) Y G V)
  ( full : (y y' : Y) → is-equiv (hom Y y y')
      (hom (artin-gluing A B p) (V y) (V y')) (ap-hom Y (artin-gluing A B p) V y y'))
  ( y : Y)
  : is-cartesian-artin-gluing-arrow A B p (V y) (V (G (V y)))
      (transposing-unit-component (artin-gluing A B p) Y G V adj (V y))
  :=
    let D := artin-gluing A B p in
    let seg-D := is-segal-artin-gluing extext A B (first rezk-A) (first rezk-B) p in
    let u := transposing-unit-component D Y G V adj (V y) in
    is-cartesian-artin-gluing-isomorphism extext A B rezk-A rezk-B p (V y) (V (G (V y))) u
      (reflective-unit-on-right-image-is-iso extext D Y seg-D seg-Y G V adj full y)
```
