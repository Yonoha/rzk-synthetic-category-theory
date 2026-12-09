# Sections of triangles in the covariant pushout comparison

A section of the covariant family over the triangle determines
a diagram in its realised total. The chosen section with the
same initial value agrees with it by covariant lifting. Thus the
entire diagram lifts along the constant-fiber leg of the
comparison. For a translated triangle with flat origin, either
the origin is unchanged or the translated shape lies in the
right edge. The latter diagrams lift along the horn leg.

```rzk
#lang rzk-1

#section diagrams-in-the-covariant-pushout

#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable base : Δ² → B

#def dependent-triangle-from-section uses (B P base)
  ( f : (p : Δ²) → P (base p))
  : Δ² → triangle-dependent-shape-total B P base
  :=
    \ p → shape-total-point (2 × 2) Δ² (\ q → P (base q)) p (f p)

#def lift-diagram-of-covariant-triangle-section uses (extext B P cov-P base)
  ( f : (p : Δ²) → P (base p))
  : fib (Δ² → covariant-triangle-pushout extext B P cov-P base) (Δ² → triangle-dependent-shape-total B P base)
      (\ g p → compare-covariant-triangle-pushout extext B P cov-P base (g p))
      (dependent-triangle-from-section f)
  :=
    let i := f (0₂ , 0₂) in
    let F := initial-covariant-triangle-fiber B P base in
    let T0 := constant-triangle-total B P base in
    let H := horn-dependent-shape-total B P base in
    let T := triangle-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let left : T0 → Q :=
      pushout-left (constant-horn-total B P base) T0 H (constant-horn-to-triangle B P base)
        (comparison-from-constant-horn extext B P cov-P base) in
    let lift : Δ² → Q := \ p → left (shape-total-point (2 × 2) Δ² (\ _ → F) p i) in
    let pointed-sections : U :=
      ((t , s) : Δ²) → P (base (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ i] in
    let contr := is-contr-covariant-triangle-sections-with-initial-value extext B P cov-P base i in
    let chosen := chosen-section-of-covariant-triangle extext B P cov-P base i in
    let given : pointed-sections := \ p → f p in
    let assemble : pointed-sections → (Δ² → T) := \ h → dependent-triangle-from-section (\ p → h p) in
    (lift , ap pointed-sections (Δ² → T) chosen given assemble
      (all-elements-equal-is-contr pointed-sections contr chosen given))

#end diagrams-in-the-covariant-pushout

#def lift-diagram-of-flat-translated-covariant-triangle-section
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( k :♭ 2)
  ( m :♭ 2 | m ≤ k)
  ( f : ((r , q) : Δ²) → P (base (sup k r , sup m q)))
  : fib (Δ² → covariant-triangle-pushout extext B P cov-P base) (Δ² → triangle-dependent-shape-total B P base)
      (\ g p → compare-covariant-triangle-pushout extext B P cov-P base (g p))
      (\ (r , q) → shape-total-point (2 × 2) Δ² (\ p → P (base p)) (sup k r , sup m q) (f (r , q)))
  :=
    let H := horn-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let right : H → Q :=
      pushout-right (constant-horn-total B P base) (constant-triangle-total B P base) H
        (constant-horn-to-triangle B P base) (comparison-from-constant-horn extext B P cov-P base) in
    recOR
      ( k ≡ 0₂ ↦ lift-diagram-of-covariant-triangle-section extext B P cov-P base (\ p → f p)
      , k ≡ 1₂ ↦
        ( (\ (r , q) → right (shape-total-point (2 × 2) Λ²₁ (\ p → P (base p)) (1₂ , sup m q) (f (r , q))))
        , refl))
```
