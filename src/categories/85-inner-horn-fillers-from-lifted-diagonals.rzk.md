# Inner horn fillers from lifted diagonals

An inner horn determines the image of any dependent diagonal by
the contractibility result of [§59](59-diagonal-images-of-cocartesian-horns.rzk.md).
A point of a base triangle lies on the diagonal of a smaller
triangle whose inner horn maps into the original horn. If every
element of the fiber at that point lies on a section of such a
diagonal, the diagonal images assemble to a unique filler of the
original horn.

```rzk
#lang rzk-1

#section coherent-image-of-section

#variables B S : U
#variable P : B → U
#variable seg-S : is-segal S
#variable base : Δ² → B
#variable boundary : (p : Λ) → P (base p) → S
#variable edge : (t : Δ¹) → P (base (t , t))

#def coherent-diagonal-image-of-section uses (B S P seg-S base boundary edge)
  : U
  :=
    coherent-diagonal-image B S P seg-S (base (0₂ , 0₂)) (base (1₂ , 0₂)) (base (1₂ , 1₂))
      (\ t → base (t , 0₂)) (\ t → base (1₂ , t)) (\ t → base (t , t)) base
      (boundary (0₂ , 0₂)) (boundary (1₂ , 0₂)) (boundary (1₂ , 1₂))
      (\ t → boundary (t , 0₂)) (\ t → boundary (1₂ , t)) (edge 0₂) (edge 1₂) edge

#def is-contr-coherent-diagonal-image-of-section uses (B S P seg-S base boundary edge)
  ( funext : FunExt)
  ( extext : ExtExt)
  ( inner-P : is-inner-family B P)
  ( lifts : has-cocartesian-lifts B P)
  : is-contr coherent-diagonal-image-of-section
  :=
    is-contr-coherent-diagonal-image funext extext B S P inner-P seg-S
      (base (0₂ , 0₂)) (base (1₂ , 0₂)) (base (1₂ , 1₂))
      (\ t → base (t , 0₂)) (\ t → base (1₂ , t)) (\ t → base (t , t)) base
      (boundary (0₂ , 0₂)) (boundary (1₂ , 0₂)) (boundary (1₂ , 1₂))
      (\ t → boundary (t , 0₂)) (\ t → boundary (1₂ , t)) (edge 0₂) (edge 1₂) edge
      (lifts (base (0₂ , 0₂)) (base (1₂ , 0₂)) (\ t → base (t , 0₂)) (edge 0₂))

#def coherent-diagonal-image-of-section-from-filler uses (B S P seg-S base boundary edge)
  ( funext : FunExt)
  ( fill : (p : Δ²) → (P (base p) → S) [Λ p ↦ boundary p])
  : coherent-diagonal-image-of-section
  :=
    coherent-diagonal-image-of-horn-filler funext B S P seg-S
      (base (0₂ , 0₂)) (base (1₂ , 0₂)) (base (1₂ , 1₂))
      (\ t → base (t , 0₂)) (\ t → base (1₂ , t)) (\ t → base (t , t)) base
      (boundary (0₂ , 0₂)) (boundary (1₂ , 0₂)) (boundary (1₂ , 1₂))
      (\ t → boundary (t , 0₂)) (\ t → boundary (1₂ , t)) (edge 0₂) (edge 1₂) edge fill

#end coherent-image-of-section

#section lifted-diagonals

#variables B S : U
#variable P : B → U
#variable base : Δ² → B

#def anchored-base-triangle uses (B base)
  ( t : Δ¹)
  : Δ² → B
  := \ (r , q) → base (sup t r , q)

#def anchored-diagonal-sections uses (B P base)
  ( t : Δ¹)
  : U
  := (r : Δ¹) → P (anchored-base-triangle t (r , r))

#def anchored-diagonal-cover uses (B P base)
  : U
  :=
    ((t , s) : Δ²) → (x : P (base (t , s))) →
      Σ (edge : anchored-diagonal-sections t) , edge s = x

#variable cover : anchored-diagonal-cover
#variable inner-P : is-inner-family B P
#variable lifts : has-cocartesian-lifts B P
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-S : is-segal S
#variable boundary : (p : Λ) → P (base p) → S

#def anchored-horn uses (B S P base boundary)
  ( t : Δ¹)
  : (p : Λ) → P (anchored-base-triangle t p) → S
  := \ (r , q) → boundary (sup t r , q)

#def coherent-images-at-point uses (B S P base seg-S cover boundary)
  ( (t , s) : Δ²)
  : U
  :=
    (x : P (base (t , s))) →
      coherent-diagonal-image-of-section B S P seg-S (anchored-base-triangle t) (anchored-horn t)
        (first (cover (t , s) x))

#def is-contr-coherent-images-at-point uses (B S P base cover inner-P lifts funext extext seg-S boundary)
  ( (t , s) : Δ²)
  : is-contr (coherent-images-at-point (t , s))
  :=
    weakfunext-funext funext (P (base (t , s)))
      (\ x → coherent-diagonal-image-of-section B S P seg-S (anchored-base-triangle t) (anchored-horn t)
        (first (cover (t , s) x)))
      (\ x → is-contr-coherent-diagonal-image-of-section B S P seg-S (anchored-base-triangle t) (anchored-horn t)
        (first (cover (t , s) x)) funext extext inner-P lifts)

#def coherent-images-on-right-edge uses (B S P base cover funext seg-S boundary)
  ( (t , s) : (2 × 2) | Δ² (t , s) ∧ t ≡ 1₂)
  : coherent-images-at-point (t , s)
  :=
    \ x → coherent-diagonal-image-of-section-from-filler B S P seg-S (anchored-base-triangle t) (anchored-horn t)
      (first (cover (t , s) x)) funext (\ (r , q) → boundary (1₂ , q))

#def coherent-images-on-triangle uses (B S P base cover funext seg-S boundary)
  : U
  := ((t , s) : Δ²) → coherent-images-at-point (t , s) [t ≡ 1₂ ↦ coherent-images-on-right-edge (t , s)]

#def is-contr-coherent-images-on-triangle uses (B S P base cover inner-P lifts funext extext seg-S boundary)
  : is-contr coherent-images-on-triangle
  :=
    is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) (2 × 2) Δ²
      (\ (t , s) → t ≡ 1₂) coherent-images-at-point is-contr-coherent-images-at-point coherent-images-on-right-edge

#def original-horn-fillers-for-lifted-diagonals uses (B S P base boundary)
  : U
  := (p : Δ²) → (P (base p) → S) [Λ p ↦ boundary p]

#def precomposed-horn-fillers-for-lifted-diagonals uses (B S P base boundary cover)
  : U
  :=
    ((t , s) : Δ²) → (P (base (t , s)) → S)
      [Λ (t , s) ↦ \ x → boundary (t , s) (first (cover (t , s) x) s)]

#def coherent-images-from-inner-horn-filler uses (B S P base boundary cover funext seg-S)
  ( fill : original-horn-fillers-for-lifted-diagonals)
  : coherent-images-on-triangle
  :=
    \ (t , s) x →
      coherent-diagonal-image-of-section-from-filler B S P seg-S (anchored-base-triangle t) (anchored-horn t)
        (first (cover (t , s) x)) funext (\ (r , q) → fill (sup t r , q))

#def evaluate-coherent-images-on-triangle uses (B S P base boundary cover funext seg-S)
  ( images : coherent-images-on-triangle)
  : precomposed-horn-fillers-for-lifted-diagonals
  := \ (t , s) x → first (images (t , s) x) s

#def equiv-precompose-fillers-with-lifted-diagonals uses (B S P base boundary cover funext extext)
  : Equiv original-horn-fillers-for-lifted-diagonals precomposed-horn-fillers-for-lifted-diagonals
  :=
    let Q : Δ² → U := \ p → P (base p) → S in
    let e : (p : Δ²) → Equiv (Q p) (Q p) := \ (t , s) →
      let A : U := P (base (t , s)) in
      let f : A → A := \ x → first (cover (t , s) x) s in
      let f-equiv : Equiv A A :=
        (f , is-equiv-homotopy A A f (identity A) (\ x → second (cover (t , s) x)) (is-equiv-identity A)) in
      (\ g x → g (f x) , is-equiv-precompose-with-equivalence funext A A S f-equiv) in
    equiv-extensions-equiv extext (2 × 2) Δ² (\ p → Λ p) Q Q e boundary

#def is-contr-inner-horn-fillers-from-lifted-diagonals uses (B S P base cover inner-P lifts funext extext seg-S boundary)
  : is-contr original-horn-fillers-for-lifted-diagonals
  :=
    let X : U := original-horn-fillers-for-lifted-diagonals in
    let Y : U := precomposed-horn-fillers-for-lifted-diagonals in
    let K : U := coherent-images-on-triangle in
    let e : Equiv X Y := equiv-precompose-fillers-with-lifted-diagonals in
    let retract : K → X :=
      \ image → first (first (second e)) (evaluate-coherent-images-on-triangle image) in
    is-contr-is-retract-of-is-contr X K
      (coherent-images-from-inner-horn-filler , (retract , second (first (second e))))
      is-contr-coherent-images-on-triangle

#end lifted-diagonals
```
