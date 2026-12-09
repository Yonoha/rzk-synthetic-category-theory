# Pointed sections of covariant horns

The two edges of an inner horn of a covariant family can be
lifted in order from a chosen initial value. This contracts the
type of sections of the horn with that value. Together with the
corresponding contraction on the triangle it gives unique
relative horn filling over an arbitrary base type.

```rzk
#lang rzk-1

#def is-contr-covariant-horn-sections-with-initial-value
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( initial : P (base (0₂ , 0₂)))
  : is-contr (((t , s) : Λ) → P (base (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ initial])
  :=
    let A : U := (t : Δ¹) → P (base (t , 0₂)) [t ≡ 0₂ ↦ initial] in
    let C : A → U := \ f → (s : Δ¹) → P (base (1₂ , s)) [s ≡ 0₂ ↦ f 1₂] in
    let H : U := ((t , s) : Λ) → P (base (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ initial] in
    let split : H → (Σ (f : A) , C f) := \ h → ((\ t → h (t , 0₂)) , \ s → h (1₂ , s)) in
    let paste : (Σ (f : A) , C f) → H :=
      \ (f , g) (t , s) → recOR (s ≡ 0₂ ↦ f t , t ≡ 1₂ ↦ g s) in
    let uniq := has-unique-fixed-domain-lifts-is-covariant B P cov-P in
    is-contr-equiv-is-contr' H (Σ (f : A) , C f) (split , ((paste , \ _ → refl) , (paste , \ _ → refl)))
      (is-contr-sum-of-contractible-fibers A C
        (uniq (base (0₂ , 0₂)) (base (1₂ , 0₂)) (\ t → base (t , 0₂)) initial)
        (\ f → uniq (base (1₂ , 0₂)) (base (1₂ , 1₂)) (\ s → base (1₂ , s)) (f 1₂)))

#def is-equiv-restrict-covariant-sections-to-inner-horn
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  : is-equiv ((p : Δ²) → P (base p)) ((p : Λ) → P (base p)) (\ h p → h p)
  :=
    let T : U := (p : Δ²) → P (base p) in
    let H : U := (p : Λ) → P (base p) in
    let res : T → H := \ f p → f p in
    let extend : H → T := \ h p → chosen-section-of-covariant-triangle extext B P cov-P base (h (0₂ , 0₂)) p in
    let retr : (f : T) → extend (res f) = f := \ f →
      let x := f (0₂ , 0₂) in
      let A : U := ((t , s) : Δ²) → P (base (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ x] in
      let given : A := \ p → f p in
      let k := is-contr-covariant-triangle-sections-with-initial-value extext B P cov-P base x in
      ap A T (first k) given (\ g p → g p) (second k given) in
    let sect : (h : H) → res (extend h) = h := \ h →
      let x := h (0₂ , 0₂) in
      let A : U := ((t , s) : Λ) → P (base (t , s)) [t ≡ 0₂ ∧ s ≡ 0₂ ↦ x] in
      let given : A := \ p → h p in
      let extended : A := \ p → extend h p in
      let k := is-contr-covariant-horn-sections-with-initial-value B P cov-P base x in
      ap A H extended given (\ g p → g p) (all-elements-equal-is-contr A k extended given) in
    ((extend , retr) , (extend , sect))

#def is-contr-inner-horn-extensions-of-covariant-family
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  : has-unique-inner-horn-extensions-in-family B P
  :=
    \ base h →
      let T : U := (p : Δ²) → P (base p) in
      let H : U := (p : Λ) → P (base p) in
      let ext : U := (p : Δ²) → P (base p) [Λ p ↦ h p] in
      let restriction : T → H := \ f p → f p in
      is-contr-equiv-is-contr' ext (fib T H restriction h)
        (extension-type-weakening (2 × 2) Δ² (\ p → Λ p) (\ p → P (base p)) h)
        (is-contr-map-is-equiv T H restriction
          (is-equiv-restrict-covariant-sections-to-inner-horn extext B P cov-P base) h)
```

## Lifting from horn data

The coefficient horn extends, and its extension has the
relative lift through the covariant pushout. The lift
compares to the prescribed horn through the horn leg.

```rzk
#def relative-lift-of-covariant-triangle-from-horn
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( h : (p : Λ) → P (base p))
  : Σ (f : (p : Δ²) → P (base p) [Λ p ↦ h p]) ,
      relative-lifts-of-covariant-triangle-section extext B P cov-P base (\ p → f p)
  :=
    let f := first (is-contr-inner-horn-extensions-of-covariant-family extext B P cov-P base h) in
    (f , relative-lift-of-covariant-triangle-section extext B P cov-P base (\ p → f p))
```
