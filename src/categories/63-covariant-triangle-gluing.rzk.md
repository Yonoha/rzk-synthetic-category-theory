# Gluing a triangle of covariant fibers

A covariant family has a contractible type of sections over a
base triangle with specified initial value. The proof uses the
contractible lifts of the arrows from the initial vertex to
each point. Restricting the chosen section gives a square between
the realised horn and triangle with constant coefficients in
the initial fiber and the two realised totals of the given family.

If that square is a homotopy pushout on mapping types, its lower
inclusion induces an equivalence on maps into Segal targets: this
holds for the upper inclusion by Segalness. The construction below
proves the reduction to that pushout comparison. It retains the
pushout comparison as an explicit input.

```rzk
#lang rzk-1

#def is-contr-covariant-triangle-sections-with-initial-value
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( alpha : Δ² → B)
  ( x : P (alpha (0₂ , 0₂)))
  : is-contr (((t , s) : Δ²) → P (alpha (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ x])
  :=
    let a : B := alpha (0₂ , 0₂) in
    let L : Δ² → U := \ q → dhom-from B a (alpha q) (triangle-arrow-from-first-vertex B alpha q) P x in
    let origin : Δ² → TOPE := \ (t , s) → t ≡ 0₂ ∧ s ≡ 0₂ in
    let known : (q : (2 × 2) | Δ² q ∧ origin q) → L q := \ _ → (x , \ _ → x) in
    let lifts : U := (q : Δ²) → L q [origin q ↦ known q] in
    let sections : U := ((t , s) : Δ²) → P (alpha (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ x] in
    let from-section : sections → lifts := \ f (t , s) →
      ( f (t , s)
      , \ r → recOR (r ≤ s ↦ f (r , r), s ≤ r ∧ r ≤ t ↦ f (r , s), t ≤ r ↦ f (t , s))) in
    let project : lifts → sections := \ f p → first (f p) in
    is-contr-is-retract-of-is-contr sections lifts (from-section , (project , \ _ → refl))
      (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) (2 × 2) Δ² origin L
        (\ p → cov-P a (alpha p) (triangle-arrow-from-first-vertex B alpha p) x) known)

#section covariant-triangle-comparison

#variable extext : ExtExt
#variable funext : FunExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable alpha : Δ² → B

#def initial-covariant-triangle-fiber uses (B P alpha) : U := P (alpha (0₂ , 0₂))

#def chosen-section-of-covariant-triangle uses (extext B P cov-P alpha)
  ( x : initial-covariant-triangle-fiber)
  : ((t , s) : Δ²) → P (alpha (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ x]
  := first (is-contr-covariant-triangle-sections-with-initial-value extext B P cov-P alpha x)

#def constant-triangle-total uses (B P alpha) : U :=
  triangle-dependent-shape-total B (\ _ → initial-covariant-triangle-fiber) alpha
#def constant-horn-total uses (B P alpha) : U :=
  horn-dependent-shape-total B (\ _ → initial-covariant-triangle-fiber) alpha
#def constant-horn-to-triangle uses (B P alpha) : constant-horn-total → constant-triangle-total :=
  horn-to-triangle-dependent-shape-total B (\ _ → initial-covariant-triangle-fiber) alpha

#def comparison-from-constant-triangle uses (extext B P cov-P alpha)
  : constant-triangle-total → triangle-dependent-shape-total B P alpha
  :=
    rec-dependent-shape-total (2 × 2) Δ² (\ _ → initial-covariant-triangle-fiber)
      (triangle-dependent-shape-total B P alpha)
      (\ p x → shape-total-point (2 × 2) Δ² (\ q → P (alpha q)) p (chosen-section-of-covariant-triangle x p))

#def comparison-from-constant-horn uses (extext B P cov-P alpha)
  : constant-horn-total → horn-dependent-shape-total B P alpha
  :=
    rec-dependent-shape-total (2 × 2) Λ²₁ (\ _ → initial-covariant-triangle-fiber)
      (horn-dependent-shape-total B P alpha)
      (\ p x → shape-total-point (2 × 2) Λ²₁ (\ q → P (alpha q)) p (chosen-section-of-covariant-triangle x p))

#def constant-triangle-comparison-commutes uses (extext B P cov-P alpha)
  ( x : constant-horn-total)
  : comparison-from-constant-triangle (constant-horn-to-triangle x) =
    horn-to-triangle-dependent-shape-total B P alpha (comparison-from-constant-horn x)
  :=
    ind-dependent-shape-total (2 × 2) Λ²₁ (\ _ → initial-covariant-triangle-fiber)
      (\ z → comparison-from-constant-triangle (constant-horn-to-triangle z) =
        horn-to-triangle-dependent-shape-total B P alpha (comparison-from-constant-horn z))
      (\ _ _ → refl) x

#variable S : U

#def compatible-covariant-triangle-maps uses (extext B P cov-P alpha S)
  : U
  :=
    Σ (h : horn-dependent-shape-total B P alpha → S) ,
      fib (constant-triangle-total → S) (constant-horn-total → S)
        (\ f z → f (constant-horn-to-triangle z)) (\ z → h (comparison-from-constant-horn z))

#def restrict-to-covariant-triangle-gluing-data uses (extext funext B P cov-P alpha S)
  ( f : triangle-dependent-shape-total B P alpha → S)
  : compatible-covariant-triangle-maps
  :=
    ( \ h → f (horn-to-triangle-dependent-shape-total B P alpha h)
    , ( \ z → f (comparison-from-constant-triangle z)
      , eq-htpy funext constant-horn-total (\ _ → S)
          (\ z → f (comparison-from-constant-triangle (constant-horn-to-triangle z)))
          (\ z → f (horn-to-triangle-dependent-shape-total B P alpha (comparison-from-constant-horn z)))
          (\ z → ap (triangle-dependent-shape-total B P alpha) S
            (comparison-from-constant-triangle (constant-horn-to-triangle z))
            (horn-to-triangle-dependent-shape-total B P alpha (comparison-from-constant-horn z))
            f (constant-triangle-comparison-commutes z))))

#def is-equiv-forget-constant-covariant-triangle-gluing-data uses (extext funext B P cov-P alpha S)
  ( seg-S : is-segal S)
  : is-equiv compatible-covariant-triangle-maps (horn-dependent-shape-total B P alpha → S) (\ data → first data)
  :=
    let Y : U := horn-dependent-shape-total B P alpha → S in
    let const-family : B → U := \ _ → initial-covariant-triangle-fiber in
    let test : U := initial-covariant-triangle-fiber → S in
    let seg-test := is-segal-function-type funext initial-covariant-triangle-fiber (\ _ → S) (\ _ → seg-S) in
    let restrict-const : (constant-triangle-total → S) → (constant-horn-total → S) :=
      \ g z → g (constant-horn-to-triangle z) in
    let equiv-const := first
      (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S const-family alpha funext)
      (has-unique-inner-extensions-is-segal test seg-test) in
    let fiber-over : Y → U := \ h →
      fib (constant-triangle-total → S) (constant-horn-total → S) restrict-const
        (\ z → h (comparison-from-constant-horn z)) in
    is-equiv-projection-total-type-is-contr-fiber Y fiber-over
      (\ h → is-contr-map-is-equiv (constant-triangle-total → S) (constant-horn-total → S)
        restrict-const equiv-const (\ z → h (comparison-from-constant-horn z)))

#def is-equiv-restrict-maps-to-covariant-horn-from-gluing
  uses (extext funext B P cov-P alpha S)
  ( seg-S : is-segal S)
  ( gluing : is-equiv (triangle-dependent-shape-total B P alpha → S)
    compatible-covariant-triangle-maps restrict-to-covariant-triangle-gluing-data)
  : is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha
  :=
    is-equiv-comp (triangle-dependent-shape-total B P alpha → S) compatible-covariant-triangle-maps
      (horn-dependent-shape-total B P alpha → S) restrict-to-covariant-triangle-gluing-data gluing
      (\ data → first data) (is-equiv-forget-constant-covariant-triangle-gluing-data seg-S)

#end covariant-triangle-comparison
```

It is enough to establish the comparison just for covariant
representables on the classifier base. Under this criterion, the
descent theorem obtains the Rezk mapping-family condition from the
classifier and the Rezk fibers.

```rzk
#def has-covariant-representable-triangle-gluing
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  : U
  :=
    (a : B) → (alpha : Δ² → B) → (S : U) → is-segal S →
      let P : B → U := hom B a in
      let cov-P : is-covariant B P := is-covariant-representable-is-segal B seg-B a in
      is-equiv (triangle-dependent-shape-total B P alpha → S)
        (compatible-covariant-triangle-maps extext B P cov-P alpha S)
        (restrict-to-covariant-triangle-gluing-data extext funext B P cov-P alpha S)

#def is-segal-exponentiable-representables-from-triangle-gluing
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( gluing : has-covariant-representable-triangle-gluing funext extext B seg-B)
  : has-segal-exponentiable-covariant-representables B
  :=
    \ a S seg-S alpha →
      let P : B → U := hom B a in
      let cov-P : is-covariant B P := is-covariant-representable-is-segal B seg-B a in
      second (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P alpha funext)
        (is-equiv-restrict-maps-to-covariant-horn-from-gluing extext funext B P cov-P alpha S seg-S
          (gluing a alpha S seg-S))

#def grothendieck-localization-of-descent-total-from-representable-gluing
  ( funext : FunExt)
  ( extext : ExtExt)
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
  ( rezk-P : (x : X) → is-rezk (P x))
  ( cocart-P : has-cocartesian-lifts X P)
  ( R : grothendieck-descent-base I Y → U)
  ( f : maps-inverting-marking (grothendieck-descent-base I Y)
    (grothendieck-descent-marking I Y lifts) X (first rezk-X))
  ( classified : (a : grothendieck-descent-base I Y) → Equiv (R a) (P (first f a)))
  ( gluing : has-covariant-representable-triangle-gluing funext extext X (first rezk-X))
  : grothendieck-descent-with-total-localization I L X Y lifts rezk-L eta inverts rezk-X P inner-P R f
  :=
    let exponentiable-P : is-segal-exponentiable-family X P := \ S seg-S alpha boundary →
      is-segal-exponentiable-cocartesian-family-from-representables funext extext X
        (is-segal-exponentiable-representables-from-triangle-gluing funext extext X (first rezk-X) gluing)
        P inner-P rezk-P cocart-P S seg-S alpha boundary in
    grothendieck-localization-of-descent-total-with-exponentiable-classifier
      I L X Y lifts rezk-L eta inverts universal rezk-X P inner-P cocart-P R f classified funext extext exponentiable-P
```
