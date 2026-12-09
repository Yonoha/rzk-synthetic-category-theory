# Flat equivalence of dependent horn inclusions

Flat coordinates of the triangle exhaust the inner horn. The
modal eliminators for realised dependent shapes allow the
horn presentation to be chosen in the flat type. Restriction
of the modal comparison and its inverse reduces to the
identity on constructors.

```rzk
#lang rzk-1

#def flat-horn-to-triangle
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( w : ♭ (horn-dependent-shape-total B P base))
  : ♭ (triangle-dependent-shape-total B P base)
  :=
    let mod ♭ z := w in mod ♭ (horn-to-triangle-dependent-shape-total B P base z)

#def flat-horn-point-from-coordinates
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( t :♭ 2)
  ( s :♭ 2 | s ≤ t)
  ( x :♭ P (base (t , s)))
  : ♭ (horn-dependent-shape-total B P base)
  :=
    recOR
      ( s ≡ 0₂ ↦ mod ♭ (shape-total-point (2 × 2) Λ²₁ (\ p → P (base p)) (t , s) x)
      , t ≡ 1₂ ↦ mod ♭ (shape-total-point (2 × 2) Λ²₁ (\ p → P (base p)) (t , s) x))

#def flat-triangle-to-horn
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( w : ♭ (triangle-dependent-shape-total B P base))
  : ♭ (horn-dependent-shape-total B P base)
  :=
    let mod ♭ z := w in
    rec-b-dependent-shape-total (2 × 2) Δ² (\ p → P (base p)) (♭ (horn-dependent-shape-total B P base))
      (\ p x → flat-horn-point-from-coordinates B P base (first p) (second p) x) z

#def flat-triangle-to-horn-retraction
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( w : ♭ (horn-dependent-shape-total B P base))
  : flat-triangle-to-horn B P base (flat-horn-to-triangle B P base w) = w
  :=
    let mod ♭ h := w into (\ v → flat-triangle-to-horn B P base (flat-horn-to-triangle B P base v) = v) in
    ind-b-dependent-shape-total (2 × 2) Λ²₁ (\ p → P (base p))
      (\ h-point → flat-triangle-to-horn B P base (flat-horn-to-triangle B P base (mod ♭ h-point)) = mod ♭ h-point)
      (\ p x → refl) h

#def flat-triangle-to-horn-section-at-coordinates
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( t :♭ 2)
  ( s :♭ 2 | s ≤ t)
  ( x :♭ P (base (t , s)))
  : flat-horn-to-triangle B P base (flat-horn-point-from-coordinates B P base t s x) =
      mod ♭ (shape-total-point (2 × 2) Δ² (\ p → P (base p)) (t , s) x)
  :=
    recOR (s ≡ 0₂ ↦ refl , t ≡ 1₂ ↦ refl)

#def flat-triangle-to-horn-section
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  ( w : ♭ (triangle-dependent-shape-total B P base))
  : flat-horn-to-triangle B P base (flat-triangle-to-horn B P base w) = w
  :=
    let mod ♭ triangle := w into (\ v → flat-horn-to-triangle B P base (flat-triangle-to-horn B P base v) = v) in
    ind-b-dependent-shape-total (2 × 2) Δ² (\ p → P (base p))
      (\ point → flat-horn-to-triangle B P base (flat-triangle-to-horn B P base (mod ♭ point)) = mod ♭ point)
      (\ p x → flat-triangle-to-horn-section-at-coordinates B P base (first p) (second p) x) triangle

#def is-equiv-flat-horn-to-triangle
  ( B :♭ U)
  ( P :♭ (B → U))
  ( base :♭ (Δ² → B))
  : is-equiv (♭ (horn-dependent-shape-total B P base)) (♭ (triangle-dependent-shape-total B P base))
      (flat-horn-to-triangle B P base)
  :=
    ((flat-triangle-to-horn B P base , flat-triangle-to-horn-retraction B P base) ,
      (flat-triangle-to-horn B P base , flat-triangle-to-horn-section B P base))

```

## The covariant pushout comparison at flat points

Over a flat point the horn leg already supplies a point of its
propositional fiber. The join description of the comparison
fiber then gives an ordinary contraction over that point. The
flat comparison map has a section through the horn leg of the
pushout.

```rzk
#def is-contr-covariant-triangle-comparison-fiber-at-flat-point
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B :♭ U)
  ( P :♭ (B → U))
  ( cov-P : is-covariant B P)
  ( base :♭ (Δ² → B))
  ( point :♭ triangle-dependent-shape-total B P base)
  : is-contr (fib (covariant-triangle-pushout extext B P cov-P base)
      (triangle-dependent-shape-total B P base) (compare-covariant-triangle-pushout extext B P cov-P base) point)
  :=
    let (from-horn , path) := horn-presentation-of-flat-triangle-point B P base point in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let T := triangle-dependent-shape-total B P base in
    let k := compare-covariant-triangle-pushout extext B P cov-P base in
    transport T (\ p → is-contr (fib Q T k p))
      (horn-to-triangle-dependent-shape-total B P base from-horn) point path
      (is-contr-covariant-triangle-comparison-fiber-over-horn funext extext B P cov-P base from-horn)
#def flat-compare-covariant-triangle-pushout
  ( extext :♭ ExtExt)
  ( B :♭ U)
  ( P :♭ (B → U))
  ( cov-P :♭ is-covariant B P)
  ( base :♭ (Δ² → B))
  ( w : ♭ (covariant-triangle-pushout extext B P cov-P base))
  : ♭ (triangle-dependent-shape-total B P base)
  :=
    let mod ♭ from-pushout := w in
    mod ♭ (compare-covariant-triangle-pushout extext B P cov-P base from-pushout)

#def has-section-flat-compare-covariant-triangle-pushout
  ( extext :♭ ExtExt)
  ( B :♭ U)
  ( P :♭ (B → U))
  ( cov-P :♭ is-covariant B P)
  ( base :♭ (Δ² → B))
  : has-section (♭ (covariant-triangle-pushout extext B P cov-P base)) (♭ (triangle-dependent-shape-total B P base))
      (flat-compare-covariant-triangle-pushout extext B P cov-P base)
  :=
    let mod ♭ H := mod ♭ (horn-dependent-shape-total B P base) in
    let mod ♭ T := mod ♭ (triangle-dependent-shape-total B P base) in
    let mod ♭ Q := mod ♭ (covariant-triangle-pushout extext B P cov-P base) in
    let mod ♭ horn-leg := mod ♭ (pushout-right (constant-horn-total B P base) (constant-triangle-total B P base) H
      (constant-horn-to-triangle B P base) (comparison-from-constant-horn extext B P cov-P base)) in
    let from-horn : (♭ H) → (♭ Q) := \ w → let mod ♭ horn-point := w in mod ♭ (horn-leg horn-point) in
    let compare := flat-compare-covariant-triangle-pushout extext B P cov-P base in
    let commute : (w : ♭ H) → compare (from-horn w) = flat-horn-to-triangle B P base w :=
      \ w → let mod ♭ endpoint := w into (\ v → compare (from-horn v) = flat-horn-to-triangle B P base v) in refl in
    ( \ w → from-horn (flat-triangle-to-horn B P base w)
    , \ w → concat (♭ T)
        (compare (from-horn (flat-triangle-to-horn B P base w)))
        (flat-horn-to-triangle B P base (flat-triangle-to-horn B P base w)) w
        (commute (flat-triangle-to-horn B P base w)) (flat-triangle-to-horn-section B P base w))
```

## The endpoints of the interval

The inclusion of the two endpoints of the realised interval is
also an equivalence after applying the flat modality. Ordinary
restriction along it has a fiber over a pair of endpoint values:
the directed hom type between those values. In particular,
extension of every endpoint assignment into a discrete type
would force that type to be a proposition.

```rzk
#def realised-interval-boundary : U := realised-shape 2 ∂Δ¹

#def realised-interval-boundary-inclusion : realised-interval-boundary → realised-interval :=
  rec-realised-shape 2 ∂Δ¹ realised-interval realised-interval-point

#def flat-interval-boundary-inclusion
  ( w : ♭ realised-interval-boundary)
  : ♭ realised-interval
  := let mod ♭ endpoint := w in mod ♭ (realised-interval-boundary-inclusion endpoint)

#def flat-interval-boundary-point
  ( t :♭ 2)
  : ♭ realised-interval-boundary
  :=
    recOR
      ( t ≡ 0₂ ↦ mod ♭ (realised-shape-point 2 ∂Δ¹ t)
      , t ≡ 1₂ ↦ mod ♭ (realised-shape-point 2 ∂Δ¹ t))

#def flat-interval-to-boundary
  ( w : ♭ realised-interval)
  : ♭ realised-interval-boundary
  :=
    let mod ♭ interval-point := w in
    rec-b-realised-shape 2 Δ¹ (♭ realised-interval-boundary) flat-interval-boundary-point interval-point

#def is-equiv-flat-interval-boundary-inclusion
  : is-equiv (♭ realised-interval-boundary) (♭ realised-interval) flat-interval-boundary-inclusion
  :=
    let retr : (w : ♭ realised-interval-boundary) → flat-interval-to-boundary (flat-interval-boundary-inclusion w) = w :=
      \ w → let mod ♭ endpoint := w into (\ v → flat-interval-to-boundary (flat-interval-boundary-inclusion v) = v) in
        ind-b-realised-shape 2 ∂Δ¹
          (\ ep → flat-interval-to-boundary (flat-interval-boundary-inclusion (mod ♭ ep)) = mod ♭ ep)
          (\ _ → refl) endpoint in
    let sect : (w : ♭ realised-interval) → flat-interval-boundary-inclusion (flat-interval-to-boundary w) = w :=
      \ w → let mod ♭ interval-point := w into (\ v → flat-interval-boundary-inclusion (flat-interval-to-boundary v) = v) in
        ind-b-realised-shape 2 Δ¹
          (\ pt → flat-interval-boundary-inclusion (flat-interval-to-boundary (mod ♭ pt)) = mod ♭ pt)
          (\ t → recOR (t ≡ 0₂ ↦ refl , t ≡ 1₂ ↦ refl)) interval-point in
    ((flat-interval-to-boundary , retr) , (flat-interval-to-boundary , sect))

#def realised-interval-endpoint-assignment
  ( S : U)
  ( a b : S)
  : realised-interval-boundary → S
  :=
    rec-realised-shape 2 ∂Δ¹ S (\ t → recOR (t ≡ 0₂ ↦ a , t ≡ 1₂ ↦ b))

#def equiv-interval-boundary-restriction-fiber-and-hom
  ( funext : FunExt)
  ( S : U)
  ( a b : S)
  : Equiv (fib (realised-interval → S) (realised-interval-boundary → S)
      (\ h t → h (realised-interval-boundary-inclusion t)) (realised-interval-endpoint-assignment S a b))
      (hom S a b)
  :=
    let I := realised-interval in
    let V := realised-interval-boundary in
    let f : (I → S) → V → S := \ h t → h (realised-interval-boundary-inclusion t) in
    let g : (Δ¹ → S) → ∂Δ¹ → S := \ h t → h t in
    let upper := equiv-maps-from-realised-shape funext 2 Δ¹ S in
    let lower := equiv-maps-from-realised-shape funext 2 ∂Δ¹ S in
    let boundary := realised-interval-endpoint-assignment S a b in
    let on-ends : ∂Δ¹ → S := \ t → recOR (t ≡ 0₂ ↦ a , t ≡ 1₂ ↦ b) in
    let comparison : Equiv-of-maps (I → S) (V → S) f (Δ¹ → S) (∂Δ¹ → S) g :=
      (((first upper , first lower) , \ _ → refl) , (second upper , second lower)) in
    let square-fiber := Equiv-of-fibers-Equiv-of-maps (I → S) (V → S) f (Δ¹ → S) (∂Δ¹ → S) g
      comparison boundary in
    equiv-comp (fib (I → S) (V → S) f boundary)
      (fib (Δ¹ → S) (∂Δ¹ → S) g on-ends) (hom S a b)
      square-fiber
      (inv-equiv (hom S a b) (fib (Δ¹ → S) (∂Δ¹ → S) g on-ends)
        (extension-type-weakening 2 Δ¹ (\ t → ∂Δ¹ t) (\ _ → S) on-ends))

#def is-prop-discrete-target-if-interval-boundary-restriction-has-section
  ( funext : FunExt)
  ( S : U)
  ( disc-S : is-discrete S)
  ( extension : has-section (realised-interval → S) (realised-interval-boundary → S)
      (\ h t → h (realised-interval-boundary-inclusion t)))
  : is-prop S
  :=
    is-prop-all-elements-equal S (\ a b →
      let endpoints := realised-interval-endpoint-assignment S a b in
      let lift : fib (realised-interval → S) (realised-interval-boundary → S)
        (\ h t → h (realised-interval-boundary-inclusion t)) endpoints :=
        (first extension endpoints , second extension endpoints) in
      let f := first (equiv-interval-boundary-restriction-fiber-and-hom funext S a b) lift in
      path-from-arrow-in-discrete S disc-S a b f)
```
