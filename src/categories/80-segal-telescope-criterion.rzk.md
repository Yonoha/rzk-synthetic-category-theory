# The lifting criterion for the attachment telescope

A chosen extension along an attaching map gives a point in each
fiber of restriction. A chosen extension along its codiagonal
compares any two points of that fiber. For an inner horn, the two
lifting operations together imply the Segal condition.

```rzk
#lang rzk-1

#def is-equiv-map-with-sections-of-it-and-its-diagonal
  ( A B : U)
  ( f : A → B)
  ( section-f : has-section A B f)
  ( lift-diagonal : (b a : A) → (d : f a = f b) →
    let C : U := Σ (v : A) , Σ (u : A) , f u = f v in
    Σ (x : A) , (x , (x , refl)) =_{C} (b , (a , d)))
  : is-equiv A B f
  :=
    let C : U := Σ (v : A) , Σ (u : A) , f u = f v in
    let P : C → U := \ (v , (u , d)) →
      (z : B) → (q : f v = z) →
      (u , concat B (f u) (f v) z d q) =_{fib A B f z} (v , q) in
    let trivial : (x : A) → P (x , (x , refl)) :=
      \ x z q →
        ap (f x = z) (fib A B f z) (concat B (f x) (f x) z refl q) q (\ h → (x , h))
          (left-unit-concat B (f x) z q) in
    let compare : (a b : A) → (d : f a = f b) → P (b , (a , d)) := \ a b d →
      let (x , e) := lift-diagonal b a d in
      transport C P (x , (x , refl)) (b , (a , d)) e (trivial x) in
    is-equiv-is-contr-map A B f (\ z →
      let F : U := fib A B f z in
      let center : F := (first section-f z , second section-f z) in
      (center , \ (b , q) →
        ind-fib A B f
          (\ z' (b' , q') → (a : A) → (d : f a = z') → (a , d) =_{fib A B f z'} (b' , q'))
          (\ b' a d → compare a b' d (f b') refl)
          z (b , q) (first center) (second center)))

#def fold-cocone-of-a-single-map
  ( funext : FunExt)
  ( X Y : U)
  ( i : X → Y)
  ( S : U)
  ( g : Y → S)
  : restrict-to-pushout-cocone X Y Y i i S (\ z → g (horn-codiagonal X Y i z)) =
      (g , (g , \ _ → refl))
  :=
    let Q : U := homotopy-pushout X Y Y i i in
    let fold : Q → Y := horn-codiagonal X Y i in
    let H : U := (x : X) → g (i x) = g (i x) in
    let glue-image : H := second (second (restrict-to-pushout-cocone X Y Y i i S (\ z → g (fold z)))) in
    let path : (x : X) → glue-image x = refl := \ x →
      let l : Q := pushout-left X Y Y i i (i x) in
      let r : Q := pushout-right X Y Y i i (i x) in
      let p : l = r := pushout-glue X Y Y i i x in
      let P : U := g (i x) = g (i x) in
      let image : P := ap Y S (i x) (i x) g (ap Q Y l r fold p) in
      concat P (glue-image x) image refl (ap-comp Q Y S l r fold g p)
        (ap (i x =_{Y} i x) P (ap Q Y l r fold p) refl (ap Y S (i x) (i x) g)
          (compute-rec-homotopy-pushout-pushout-glue X Y Y i i Y (identity Y) (identity Y) (\ _ → refl) x)) in
    ap H (homotopy-pushout-cocones X Y Y i i S) glue-image (\ _ → refl) (\ h → (g , (g , h)))
      (eq-htpy funext X (\ x → g (i x) = g (i x)) glue-image (\ _ → refl) path)

#def is-equiv-restriction-from-sections-for-attachment-and-fold
  ( funext : FunExt)
  ( X Y : U)
  ( i : X → Y)
  ( S : U)
  ( section-i : has-section (Y → S) (X → S) (\ g x → g (i x)))
  ( section-fold : has-section (Y → S) (homotopy-pushout X Y Y i i → S)
      (\ g z → g (horn-codiagonal X Y i z)))
  : is-equiv (Y → S) (X → S) (\ g x → g (i x))
  :=
    let A : U := Y → S in
    let B : U := X → S in
    let r : A → B := \ g x → g (i x) in
    let T : U := homotopy-pushout X Y Y i i → S in
    let C : U := Σ (b : A) , Σ (a : A) , r a = r b in
    let H : U := homotopy-pushout-cocones X Y Y i i S in
    let as-homotopy : C → H := \ (b , (a , d)) → (b , (a , htpy-eq X (\ _ → S) (r a) (r b) d)) in
    let inner : (b : A) →
        Equiv (Σ (a : A) , r a = r b) (Σ (a : A) , (x : X) → a (i x) = b (i x)) :=
      \ b → total-equiv-family-of-equiv A (\ a → r a = r b) (\ a → (x : X) → a (i x) = b (i x))
        (\ a → (htpy-eq X (\ _ → S) (r a) (r b) , funext X (\ _ → S) (r a) (r b))) in
    let equiv-homotopy : Equiv C H := total-equiv-family-of-equiv A
      (\ b → Σ (a : A) , r a = r b) (\ b → Σ (a : A) , (x : X) → a (i x) = b (i x)) inner in
    let decompose : Equiv T H := equiv-restrict-to-pushout-cocone funext X Y Y i i S in
    let diag : A → C := \ g → (g , (g , refl)) in
    let lift-diag : (b a : A) → (d : r a = r b) → Σ (g : A) , diag g = (b , (a , d)) :=
      \ b a d →
        let c : C := (b , (a , d)) in
        let g' : T := first (second (second decompose)) (as-homotopy c) in
        let g : A := first section-fold g' in
        let fg : T := \ z → g (horn-codiagonal X Y i z) in
        let diag-image : H := as-homotopy (diag g) in
        let p : first decompose fg = diag-image := fold-cocone-of-a-single-map funext X Y i S g in
        let q : first decompose g' = as-homotopy c := second (second (second decompose)) (as-homotopy c) in
        let reaches : diag-image = as-homotopy c :=
          triple-concat H diag-image (first decompose fg) (first decompose g') (as-homotopy c)
            (rev H (first decompose fg) diag-image p)
            (ap T H fg g' (first decompose) (second section-fold g')) q in
        (g , section-is-equiv (diag g = c) (diag-image = as-homotopy c)
          (ap C H (diag g) c as-homotopy)
          (is-emb-is-equiv C H as-homotopy (second equiv-homotopy) (diag g) c) reaches) in
    is-equiv-map-with-sections-of-it-and-its-diagonal A B r section-i lift-diag
```

## Passing from the stages to the telescope

A source factors through the stages if every map from it to
the telescope is homotopic to a map from a single stage followed
by inclusion. The relative attachment sequence is Segal when both
the realised inner horn and its double satisfy this factorization
property. The proof uses a successor stage to extend the factored
map, so it requires neither strict factorization nor a bound on
the stage chosen for each map.

```rzk
#def maps-into-sequential-colimit-factor-through-stage
  ( D : sequence-index → U)
  ( step : (n : sequence-index) → D n → D (sequence-next n))
  ( X : U)
  : U
  :=
    (f : X → sequential-colimit D step) →
    Σ (n : sequence-index) , Σ (g : X → D n) ,
      (\ x → sequential-inclusion D step n (g x)) =_{X → sequential-colimit D step} f

#def has-section-restriction-to-stage-factorizing-source
  ( funext : FunExt)
  ( D : sequence-index → U)
  ( step : (n : sequence-index) → D n → D (sequence-next n))
  ( X Y : U)
  ( i : X → Y)
  ( factor : maps-into-sequential-colimit-factor-through-stage D step X)
  ( stage-lift : (n : sequence-index) → (g : X → D n) →
    Σ (h : Y → D (sequence-next n)) , (x : X) → h (i x) = step n (g x))
  : has-section (Y → sequential-colimit D step) (X → sequential-colimit D step) (\ g x → g (i x))
  :=
    let Q : U := sequential-colimit D step in
    let extend-data : (f : X → Q) → fib (Y → Q) (X → Q) (\ g x → g (i x)) f := \ f →
      let (n , (g , e)) := factor f in
      let m := sequence-next n in
      let (h , boundary) := stage-lift n g in
      let incl := sequential-inclusion D step in
      ( \ y → incl m (h y)
      , eq-htpy funext X (\ _ → Q) (\ x → incl m (h (i x))) f
          (\ x → triple-concat Q (incl m (h (i x))) (incl m (step n (g x))) (incl n (g x)) (f x)
            (ap (D m) Q (h (i x)) (step n (g x)) (incl m) (boundary x))
            (rev Q (incl n (g x)) (incl m (step n (g x))) (sequential-glue D step n (g x)))
            (htpy-eq X (\ _ → Q) (\ z → incl n (g z)) f e x))) in
    (\ f → first (extend-data f) , \ f → second (extend-data f))

#def relative-attachment-filler-if-base-local
  ( X Y A B : U)
  ( i : X → Y)
  ( p : A → B)
  ( local : is-equiv (Y → B) (X → B) (\ g x → g (i x)))
  ( g : X → A)
  : Σ (h : Y → relative-attachment X Y A B i p) ,
      (x : X) → h (i x) = relative-attachment-unit X Y A B i p (g x)
  :=
    let res : (Y → B) → X → B := \ h x → h (i x) in
    let f : X → B := \ x → p (g x) in
    let h : Y → B := section-is-equiv (Y → B) (X → B) res local f in
    let e : res h = f := second (has-section-is-equiv (Y → B) (X → B) res local) f in
    let cell := relative-attachment-filler X Y A B i p (g , (h , htpy-eq X (\ _ → B) (res h) f e)) in
    (first cell , first (second (second cell)))

#section telescope-segal-condition

#variable funext : FunExt
#variables A B : U
#variable p : A → B
#variable seg-B : is-segal B

#def telescope-inner-horn-restriction-has-section uses (funext A B p seg-B)
  ( factor : maps-into-sequential-colimit-factor-through-stage
    (relative-inner-horn-stage-type A B p) (relative-inner-horn-stage-map A B p) realised-inner-horn)
  : has-section (realised-triangle → relative-inner-horn-telescope A B p)
      (realised-inner-horn → relative-inner-horn-telescope A B p)
      (\ g x → g (realised-inner-horn-inclusion x))
  :=
    let D := relative-inner-horn-stage-type A B p in
    let step := relative-inner-horn-stage-map A B p in
    let X : U := realised-inner-horn in
    let Y : U := realised-triangle in
    let i : X → Y := realised-inner-horn-inclusion in
    let local-B := is-equiv-realised-inner-horn-restriction-into-segal funext B seg-B in
    has-section-restriction-to-stage-factorizing-source funext D step X Y i factor
      (\ n g →
        let q : D n → B := second (relative-inner-horn-stage A B p n) in
        let (h , law) := relative-attachment-filler-if-base-local X Y (D n) B i q local-B g in
        let W : U := relative-inner-horn-attachment (D n) B q in
        let m : W → D (sequence-next n) :=
          relative-inner-horn-path-attachment-unit W B (relative-inner-horn-attachment-projection (D n) B q) in
        (\ y → m (h y) , \ x → ap W (D (sequence-next n)) (h (i x))
          (relative-inner-horn-attachment-unit (D n) B q (g x)) m (law x)))

#def telescope-inner-horn-fold-restriction-has-section uses (funext A B p seg-B)
  ( factor : maps-into-sequential-colimit-factor-through-stage
    (relative-inner-horn-stage-type A B p) (relative-inner-horn-stage-map A B p) double-inner-horn)
  : has-section (realised-triangle → relative-inner-horn-telescope A B p)
      (double-inner-horn → relative-inner-horn-telescope A B p)
      (\ g x → g (fold-double-inner-horn x))
  :=
    let D := relative-inner-horn-stage-type A B p in
    let step := relative-inner-horn-stage-map A B p in
    let X : U := double-inner-horn in
    let Y : U := realised-triangle in
    let i : X → Y := fold-double-inner-horn in
    let local-B := is-equiv-restrict-along-codiagonal funext realised-inner-horn Y realised-inner-horn-inclusion B
      (is-equiv-realised-inner-horn-restriction-into-segal funext B seg-B) in
    has-section-restriction-to-stage-factorizing-source funext D step X Y i factor
      (\ n g →
        let q : D n → B := second (relative-inner-horn-stage A B p n) in
        let W : U := relative-inner-horn-attachment (D n) B q in
        let m : W → B := relative-inner-horn-attachment-projection (D n) B q in
        relative-attachment-filler-if-base-local X Y W B i m local-B
          (\ x → relative-inner-horn-attachment-unit (D n) B q (g x)))

#def is-segal-relative-inner-horn-telescope-from-stage-factorization uses (funext A B p seg-B)
  ( horn-factor : maps-into-sequential-colimit-factor-through-stage
    (relative-inner-horn-stage-type A B p) (relative-inner-horn-stage-map A B p) realised-inner-horn)
  ( double-factor : maps-into-sequential-colimit-factor-through-stage
    (relative-inner-horn-stage-type A B p) (relative-inner-horn-stage-map A B p) double-inner-horn)
  : is-segal (relative-inner-horn-telescope A B p)
  :=
    let S : U := relative-inner-horn-telescope A B p in
    let X : U := realised-inner-horn in
    let Y : U := realised-triangle in
    let i : X → Y := realised-inner-horn-inclusion in
    let realised-local := is-equiv-restriction-from-sections-for-attachment-and-fold funext X Y i S
      (telescope-inner-horn-restriction-has-section horn-factor)
      (telescope-inner-horn-fold-restriction-has-section double-factor) in
    is-segal-is-local-horn-inclusion S
      (is-equiv-Equiv-is-equiv' (Y → S) (X → S) (\ g x → g (i x)) (Δ² → S) (Λ → S)
        (horn-restriction S) (equiv-of-maps-realised-and-shape-horn-restriction funext S) realised-local)

#end telescope-segal-condition
```

## Application to the flatness comparison

For the inclusion of the realised horn total into the realised
triangle total, the telescope still maps to the triangle total.
The restriction to the horn and restriction to the telescope
are equivalent tests on every Segal target. This identifies the
comparison out of the telescope that would establish the
mapping-space part of flatness.

```rzk
#def iff-horn-restriction-and-relative-inner-horn-telescope-projection
  ( funext : FunExt)
  ( B S : U)
  ( P : B → U)
  ( alpha : Δ² → B)
  ( seg-S : is-segal S)
  : let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let i : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    iff (is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha)
      (is-equiv (T → S) (relative-inner-horn-telescope H T i → S)
        (\ g z → g (relative-inner-horn-telescope-projection H T i z)))
  :=
    let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let i : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    let W : U := relative-inner-horn-telescope H T i in
    let project : W → T := relative-inner-horn-telescope-projection H T i in
    let embed : H → W := relative-inner-horn-telescope-unit H T i in
    let f : (T → S) → W → S := \ g x → g (project x) in
    let g : (W → S) → H → S := \ k x → k (embed x) in
    let local-g := is-equiv-restrict-along-relative-inner-horn-telescope H T i funext S seg-S in
    (is-equiv-right-factor (T → S) (W → S) (H → S) f g local-g ,
      \ local-f → is-equiv-comp (T → S) (W → S) (H → S) f local-f g local-g)
```
