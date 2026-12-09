# Relative lifts in covariant triangle pushouts

The lift of a triangle of coefficients can be chosen with a
specified comparison on the inner horn. Its restriction is
identified with the horn leg of the pushout, and applying the
comparison map sends this identification to the restriction of
the triangle comparison. On the chosen section this is the
computation rule for the pushout path. Contractibility of
pointed covariant sections transports the computation to any
section.

```rzk
#lang rzk-1

#section relative-covariant-triangle-lifts

#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable base : Δ² → B

#def horn-leg-of-covariant-triangle-pushout uses (extext B P cov-P base)
  : horn-dependent-shape-total B P base → covariant-triangle-pushout extext B P cov-P base
  :=
    pushout-right (constant-horn-total B P base) (constant-triangle-total B P base)
      (horn-dependent-shape-total B P base) (constant-horn-to-triangle B P base)
      (comparison-from-constant-horn extext B P cov-P base)

#def lifted-horn-of-covariant-triangle-section uses (extext B P cov-P base)
  ( f : (p : Δ²) → P (base p))
  : Λ → covariant-triangle-pushout extext B P cov-P base
  :=
    \ p → horn-leg-of-covariant-triangle-pushout
      (shape-total-point (2 × 2) Λ²₁ (\ q → P (base q)) p (f p))

#def relative-lifts-of-covariant-triangle-section uses (extext B P cov-P base)
  ( f : (p : Δ²) → P (base p))
  : U
  :=
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let T := triangle-dependent-shape-total B P base in
    let compare := compare-covariant-triangle-pushout extext B P cov-P base in
    let target := dependent-triangle-from-section B P base f in
    let boundary := lifted-horn-of-covariant-triangle-section f in
    Σ (lift : Δ² → Q) ,
    Σ (on-triangle : (p : Δ²) → compare (lift p) = target p) ,
    Σ (on-horn : (p : Λ) → lift p = boundary p) ,
      (p : Λ) → ap Q T (lift p) (boundary p) compare (on-horn p) = on-triangle p

#def relative-lift-of-chosen-covariant-triangle-section uses (extext B P cov-P base)
  ( x : initial-covariant-triangle-fiber B P base)
  : relative-lifts-of-covariant-triangle-section
      (\ p → chosen-section-of-covariant-triangle extext B P cov-P base x p)
  :=
    let F := initial-covariant-triangle-fiber B P base in
    let H0 := constant-horn-total B P base in
    let T0 := constant-triangle-total B P base in
    let H := horn-dependent-shape-total B P base in
    let T := triangle-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let incl0 := constant-horn-to-triangle B P base in
    let to-horn := comparison-from-constant-horn extext B P cov-P base in
    let to-triangle := comparison-from-constant-triangle extext B P cov-P base in
    let incl := horn-to-triangle-dependent-shape-total B P base in
    let commutes := constant-triangle-comparison-commutes extext B P cov-P base in
    let left : T0 → Q := pushout-left H0 T0 H incl0 to-horn in
    let constant-point : Λ → H0 := \ p → shape-total-point (2 × 2) Λ²₁ (\ _ → F) p x in
    let repair := compute-rec-homotopy-pushout-pushout-glue H0 T0 H incl0 to-horn T to-triangle incl commutes in
    ( (\ p → left (shape-total-point (2 × 2) Δ² (\ _ → F) p x))
    , ( (\ _ → refl)
      , ( (\ p → pushout-glue H0 T0 H incl0 to-horn (constant-point p))
        , \ p → repair (constant-point p))))

#def relative-lift-of-covariant-triangle-section uses (extext B P cov-P base)
  ( f : (p : Δ²) → P (base p))
  : relative-lifts-of-covariant-triangle-section f
  :=
    let x := f (0₂ , 0₂) in
    let pointed : U := ((t , s) : Δ²) → P (base (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ x] in
    let chosen := chosen-section-of-covariant-triangle extext B P cov-P base x in
    let given : pointed := \ p → f p in
    let same := all-elements-equal-is-contr pointed
      (is-contr-covariant-triangle-sections-with-initial-value extext B P cov-P base x) chosen given in
    transport pointed (\ g → relative-lifts-of-covariant-triangle-section (\ p → g p))
      chosen given same (relative-lift-of-chosen-covariant-triangle-section x)

#end relative-covariant-triangle-lifts
```

## Prescribing a lift on the inner horn

The comparison fibers over points of the horn are contractible.
Thus any prescribed lift there agrees, as a section of the
comparison fibers, with the restriction of the lift on the
triangle. Extension-type weakening gives a section with the
prescribed restriction judgmentally.

```rzk
#def comparison-fibers-of-covariant-triangle-section
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( f : (p : Δ²) → P (base p))
  ( p : Δ²)
  : U
  :=
    fib (covariant-triangle-pushout extext B P cov-P base)
      (triangle-dependent-shape-total B P base) (compare-covariant-triangle-pushout extext B P cov-P base)
      (dependent-triangle-from-section B P base f p)

#def lift-covariant-triangle-section-with-prescribed-lift-on-horn
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( f : (p : Δ²) → P (base p))
  ( on-horn : (p : Λ) → comparison-fibers-of-covariant-triangle-section extext B P cov-P base f p)
  : (p : Δ²) → comparison-fibers-of-covariant-triangle-section extext B P cov-P base f p [Λ p ↦ on-horn p]
  :=
    let F := comparison-fibers-of-covariant-triangle-section extext B P cov-P base f in
    let (lifting , (on-triangle , _)) := relative-lift-of-covariant-triangle-section extext B P cov-P base f in
    let lift : (p : Δ²) → F p := \ p → (lifting p , on-triangle p) in
    let contractible-on-horn : (p : Λ) → is-contr (F p) := \ p →
      is-contr-covariant-triangle-comparison-fiber-over-horn funext extext B P cov-P base
        (shape-total-point (2 × 2) Λ²₁ (\ q → P (base q)) p (f p)) in
    let path : (\ (p : Λ) → lift p) = on-horn :=
      naiveextext-extext extext (2 × 2) Λ²₁ (\ _ → BOT) (\ p → F p) (\ _ → recBOT)
        (\ p → lift p) on-horn
        (\ p → all-elements-equal-is-contr (F p) (contractible-on-horn p) (lift p) (on-horn p)) in
    let A : U := (p : Δ²) → F p [Λ p ↦ on-horn p] in
    let C : U := fib ((p : Δ²) → F p) ((p : Λ) → F p) (\ g p → g p) on-horn in
    let e : Equiv A C := extension-type-weakening (2 × 2) Δ² (\ p → Λ p) F on-horn in
    first (first (second e)) (lift , path)
```
