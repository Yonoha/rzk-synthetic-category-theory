# Flat points of triangle shape totals

Every flat point of the realised triangle total comes from the
inner-horn total. Flat cube coordinates satisfy endpoint
exhaustivity in Rzk 0.11.4. The construction produces a point
of the homotopy fiber of the horn inclusion over a flat argument.

```rzk
#lang rzk-1

#def horn-presentation-from-flat-coordinates
  ( B : U)
  ( P : B → U)
  ( base : Δ² → B)
  ( t :♭ 2)
  ( s :♭ 2 | s ≤ t)
  ( v : P (base (t , s)))
  : fib (horn-dependent-shape-total B P base) (triangle-dependent-shape-total B P base)
      (horn-to-triangle-dependent-shape-total B P base)
      (shape-total-point (2 × 2) Δ² (\ p → P (base p)) (t , s) v)
  :=
    recOR
      ( s ≡ 0₂ ↦ (shape-total-point (2 × 2) Λ²₁ (\ p → P (base p)) (t , s) v , refl)
      , t ≡ 1₂ ↦ (shape-total-point (2 × 2) Λ²₁ (\ p → P (base p)) (t , s) v , refl))

#def horn-presentation-of-flat-triangle-point
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( z :♭ triangle-dependent-shape-total B P base)
  : fib (horn-dependent-shape-total B P base) (triangle-dependent-shape-total B P base)
      (horn-to-triangle-dependent-shape-total B P base) z
  :=
    ind-b-dependent-shape-total (2 × 2) Δ² (\ p → P (base p))
      (\ z-flat → fib (horn-dependent-shape-total B P base) (triangle-dependent-shape-total B P base)
        (horn-to-triangle-dependent-shape-total B P base) z-flat)
      (\ p x → horn-presentation-from-flat-coordinates B P base (first p) (second p) x) z

#def has-section-evaluate-lifted-diagonal-chart-at-flat-coordinates
  ( B : U)
  ( P : B → U)
  ( base : Δ² → B)
  ( lifts : has-cocartesian-lifts B P)
  ( t :♭ 2)
  ( s :♭ 2 | s ≤ t)
  : has-section (lifted-diagonal-charts B P base (t , s)) (P (base (t , s)))
      (evaluate-lifted-diagonal-chart B P base (t , s))
  :=
    recOR
      ( s ≡ 0₂ ↦ has-section-evaluate-lifted-diagonal-chart-on-horn B P base lifts (t , s)
      , t ≡ 1₂ ↦ has-section-evaluate-lifted-diagonal-chart-on-horn B P base lifts (t , s))
```
