# A diagonal chart criterion for inner horn fillers

At a point of a triangle, consider translates of its diagonal
whose origin lies directly below that point and whose triangle
preserves the inner horn. Package these
choices of chart and dependent diagonal into a type at that
point. Evaluation from this type into the fiber has a section
on the horn itself, obtained by starting the chart at the point
of evaluation. If evaluation also has sections throughout the
triangle, the images of these diagonals determine a contractible
type of fillers into every Segal target.

```rzk
#lang rzk-1

#def diagonal-chart-parameters
  ( (t , s) : Δ²)
  : ((2 × 2) × 2) → TOPE
  :=
    \ ((k , m) , d) → m ≤ k ∧ (m ≡ 0₂ ∨ k ≡ 1₂) ∧ k ≡ t ∧ d ≤ k ∧ sup m d ≡ s

#def translated-base-triangle
  ( B : U)
  ( base : Δ² → B)
  ( (k , m) : Δ²)
  : Δ² → B
  := \ (r , q) → base (sup k r , sup m q)

#section diagonal-chart-coverage

#variable B : U
#variable P : B → U
#variable base : Δ² → B

#def translated-diagonal-sections uses (B P base)
  ( (k , m) : Δ²)
  : U
  :=
    (r : Δ¹) → P (translated-base-triangle B base (k , m) (r , r))

#def lifted-diagonal-charts uses (B P base)
  ( p : Δ²)
  : U
  :=
    dependent-shape-total ((2 × 2) × 2) (diagonal-chart-parameters p)
      (\ ((k , m) , _) → translated-diagonal-sections (k , m))

#def evaluate-lifted-diagonal-chart uses (B P base)
  ( p : Δ²)
  : lifted-diagonal-charts p → P (base p)
  :=
    rec-dependent-shape-total ((2 × 2) × 2) (diagonal-chart-parameters p)
      (\ ((k , m) , _) → translated-diagonal-sections (k , m)) (P (base p))
      (\ ((k , m) , d) h → h d)

#def has-section-evaluate-lifted-diagonal-chart-on-horn uses (B P base)
  ( lifts : has-cocartesian-lifts B P)
  ( (t , s) : Λ)
  : has-section (lifted-diagonal-charts (t , s)) (P (base (t , s))) (evaluate-lifted-diagonal-chart (t , s))
  :=
    let chart : Δ² → B := translated-base-triangle B base (t , s) in
    let u : hom B (base (t , s)) (base (1₂ , 1₂)) := \ r → chart (r , r) in
    ( \ x →
        let last := lifts (base (t , s)) (base (1₂ , 1₂)) u x in
        shape-total-point ((2 × 2) × 2) (diagonal-chart-parameters (t , s))
          (\ ((k , m) , _) → translated-diagonal-sections (k , m)) ((t , s) , 0₂)
          (first (second last))
    , \ _ → refl)

#def precompose-with-diagonal-chart-evaluation uses (B P base)
  ( S : U)
  ( p : Δ²)
  ( g : P (base p) → S)
  : lifted-diagonal-charts p → S
  :=
    rec-dependent-shape-total ((2 × 2) × 2) (diagonal-chart-parameters p)
      (\ ((k , m) , _) → translated-diagonal-sections (k , m)) S
      (\ ((k , m) , d) h → g (h d))

#def compute-precompose-with-diagonal-chart-evaluation uses (B P base)
  ( S : U)
  ( p : Δ²)
  ( g : P (base p) → S)
  ( c : lifted-diagonal-charts p)
  : precompose-with-diagonal-chart-evaluation S p g c = g (evaluate-lifted-diagonal-chart p c)
  :=
    ind-dependent-shape-total ((2 × 2) × 2) (diagonal-chart-parameters p)
      (\ ((k , m) , _) → translated-diagonal-sections (k , m))
      (\ c → precompose-with-diagonal-chart-evaluation S p g c = g (evaluate-lifted-diagonal-chart p c))
      (\ _ _ → refl) c

#end diagonal-chart-coverage
```

## Assembling the images of the charts

It suffices to normalize images for the charts with first
coordinate fixed at the right edge. For points on the original
horn, either the image is normalized in this way or the point of
evaluation is the initial endpoint of the chart diagonal. In both cases
evaluation agrees strictly with the original horn data.

```rzk
#def horn-preserving-translation
  : ((2 × 2) × 2) → TOPE
  := \ ((k , m) , d) → m ≤ k ∧ (m ≡ 0₂ ∨ k ≡ 1₂)

#section diagonal-chart-images

#variables B S : U
#variable P : B → U
#variable base : Δ² → B
#variable boundary : (p : Λ) → P (base p) → S
#variable seg-S : is-segal S
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable lifts : has-cocartesian-lifts B P

#def translated-horn-boundary uses (B S P base boundary)
  ( (k , m) : (2 × 2) | m ≤ k ∧ (m ≡ 0₂ ∨ k ≡ 1₂))
  : (q : Λ) → P (translated-base-triangle B base (k , m) q) → S
  := \ (r , q) → boundary (sup k r , sup m q)

#def coherent-images-in-diagonal-chart uses (B S P base boundary seg-S)
  ( ((k , m) , _) : horn-preserving-translation)
  : U
  :=
    (h : translated-diagonal-sections B P base (k , m)) →
      coherent-diagonal-image-of-section B S P seg-S (translated-base-triangle B base (k , m))
        (translated-horn-boundary (k , m)) h

#def is-contr-coherent-images-in-diagonal-chart uses (B S P base boundary seg-S funext extext inner-P lifts)
  ( ((k , m) , _) : horn-preserving-translation)
  : is-contr (coherent-images-in-diagonal-chart ((k , m) , 0₂))
  :=
    let chart : Δ² → B := translated-base-triangle B base (k , m) in
    let b := translated-horn-boundary (k , m) in
    weakfunext-funext funext (translated-diagonal-sections B P base (k , m))
      (\ h → coherent-diagonal-image-of-section B S P seg-S chart b h)
      (\ h → is-contr-coherent-diagonal-image-of-section B S P seg-S chart b h funext extext inner-P lifts)

#def normalized-diagonal-charts-on-right uses (B S P base boundary seg-S funext)
  ( ((k , m) , d) : ((2 × 2) × 2) | horn-preserving-translation ((k , m) , d) ∧ k ≡ 1₂)
  : coherent-images-in-diagonal-chart ((k , m) , d)
  :=
    \ h → coherent-diagonal-image-of-section-from-filler B S P seg-S
      (translated-base-triangle B base (k , m)) (translated-horn-boundary (k , m)) h funext
      (\ (r , q) → boundary (1₂ , sup m q))

#def diagonal-image-fields uses (B S P base boundary seg-S funext)
  : U
  :=
    (((k , m) , d) : horn-preserving-translation) → coherent-images-in-diagonal-chart ((k , m) , d)
      [k ≡ 1₂ ↦ normalized-diagonal-charts-on-right ((k , m) , d)]

#def is-contr-diagonal-image-fields uses (B S P base boundary seg-S funext extext inner-P lifts)
  : is-contr diagonal-image-fields
  :=
    is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) ((2 × 2) × 2) horn-preserving-translation
      (\ ((k , _) , _) → k ≡ 1₂) coherent-images-in-diagonal-chart
      (\ ((k , m) , d) → is-contr-coherent-images-in-diagonal-chart ((k , m) , d))
      normalized-diagonal-charts-on-right

#def horn-fillers-restricted-to-diagonal-charts uses (B S P base boundary)
  : U
  :=
    (p : Δ²) → (lifted-diagonal-charts B P base p → S)
      [Λ p ↦ precompose-with-diagonal-chart-evaluation B P base S p (boundary p)]

#def evaluate-diagonal-image-field uses (B S P base boundary seg-S funext)
  ( images : diagonal-image-fields)
  : horn-fillers-restricted-to-diagonal-charts
  :=
    \ (t , s) → rec-dependent-shape-total ((2 × 2) × 2) (diagonal-chart-parameters (t , s))
      (\ ((k , m) , _) → translated-diagonal-sections B P base (k , m)) S
      (\ ((k , m) , d) h → first (images ((k , m) , d) h) d)

#def diagonal-image-field-of-horn-filler uses (B S P base boundary seg-S funext)
  ( fill : original-horn-fillers-for-lifted-diagonals B S P base boundary)
  : diagonal-image-fields
  :=
    \ ((k , m) , d) h →
      coherent-diagonal-image-of-section-from-filler B S P seg-S
        (translated-base-triangle B base (k , m)) (translated-horn-boundary (k , m)) h funext
        (\ (r , q) → fill (sup k r , sup m q))

#def is-contr-inner-horn-fillers-if-diagonal-chart-evaluation-has-sections
  uses (B S P base boundary seg-S funext extext inner-P lifts)
  ( cover : (p : Δ²) → has-section (lifted-diagonal-charts B P base p) (P (base p)) (evaluate-lifted-diagonal-chart B P base p))
  : is-contr (original-horn-fillers-for-lifted-diagonals B S P base boundary)
  :=
    let X : U := original-horn-fillers-for-lifted-diagonals B S P base boundary in
    let K : U := diagonal-image-fields in
    let Q : Δ² → U := \ p → P (base p) → S in
    let Q' : Δ² → U := \ p → lifted-diagonal-charts B P base p → S in
    let R : (p : Δ²) → is-retract-of (Q p) (Q' p) := \ p →
      let e := evaluate-lifted-diagonal-chart B P base p in
      let (j , law) := cover p in
      ( precompose-with-diagonal-chart-evaluation B P base S p
      , ( \ h x → h (j x)
        , \ g → eq-htpy funext (P (base p)) (\ _ → S) (\ x → precompose-with-diagonal-chart-evaluation B P base S p g (j x)) g
            (\ x → concat S (precompose-with-diagonal-chart-evaluation B P base S p g (j x)) (g (e (j x))) (g x)
              (compute-precompose-with-diagonal-chart-evaluation B P base S p g (j x))
              (ap (P (base p)) S (e (j x)) x g (law x))))) in
    let r := is-retract-of-extensions-are-retract-of extext (2 × 2) Δ² (\ p → Λ p) Q Q' R boundary in
    let back : K → X := \ k → first (second r) (evaluate-diagonal-image-field k) in
    let to : X → K := diagonal-image-field-of-horn-filler in
    let comparison : (x : X) → evaluate-diagonal-image-field (to x) = first r x := \ x → refl in
    let forward-back : (x : X) → back (to x) = x := \ x →
      concat X (back (to x)) (first (second r) (first r x)) x
        (ap horn-fillers-restricted-to-diagonal-charts X (evaluate-diagonal-image-field (to x))
          (first r x) (first (second r)) (comparison x))
        (second (second r) x) in
    is-contr-is-retract-of-is-contr X K (to , (back , forward-back)) is-contr-diagonal-image-fields

#end diagonal-chart-images

#def is-equiv-restrict-to-horn-if-diagonal-chart-evaluation-has-sections
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( base : Δ² → B)
  ( seg-S : is-segal S)
  ( inner-P : is-inner-family B P)
  ( lifts : has-cocartesian-lifts B P)
  ( cover : (p : Δ²) → has-section (lifted-diagonal-charts B P base p) (P (base p)) (evaluate-lifted-diagonal-chart B P base p))
  : is-equiv-restrict-maps-to-horn-dependent-shape-total B S P base
  :=
    first (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P base funext)
      (\ b → is-contr-inner-horn-fillers-if-diagonal-chart-evaluation-has-sections B S P base b seg-S funext extext inner-P lifts cover)
```
