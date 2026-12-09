# Transport towards the diagonal of a base triangle

The triangle retracts onto its diagonal by raising its second
coordinate to the first. Cocartesian transport along those lines
gives an extension of fiberwise functors on the diagonal. The same
formula extends them to the outer horn made of the diagonal and
right edge, compatibly with restriction.

```rzk
#lang rzk-1

#def diagonal-transverse-arrow
  ( B : U)
  ( base : Δ² → B)
  ( p : Δ²)
  : hom B (base p) (base (first p , first p))
  :=
    \ r → base (first p , sup (second p) (inf (first p) r))

#def right-and-diagonal-horn
  : (2 × 2) → TOPE
  := \ (t , s) → s ≤ t ∧ (t ≡ 1₂ ∨ t ≡ s)

#section diagonal-transports

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable base : Δ² → B

#def diagonal-transport-lift-type uses (B P base)
  ( p : Δ²)
  ( x : P (base p))
  : U
  := cocartesian-lift B (base p) (base (first p , first p)) (diagonal-transverse-arrow B base p) P x

#def diagonal-boundary-lift uses (funext extext B P inner-P rezk-P lifts base)
  ( (t , s) : right-and-diagonal-horn)
  ( x : P (base (t , s)))
  : diagonal-transport-lift-type (t , s) x
  :=
    recOR
      ( t ≡ s ↦ (x , ((\ _ → x) , is-cocartesian-identity B P inner-P (base (t , t)) x))
      , t ≡ 1₂ ↦
          suffix-lifts-for-endpoint-sections funext extext B P inner-P rezk-P lifts
            (base (1₂ , 0₂)) (base (1₂ , 1₂)) (\ r → base (1₂ , r)) s x)

#def diagonal-transport-lifts uses (funext extext B P inner-P rezk-P lifts base)
  : ((t , s) : Δ²) → ((x : P (base (t , s))) → diagonal-transport-lift-type (t , s) x)
      [t ≡ s ∨ t ≡ 1₂ ↦ diagonal-boundary-lift (t , s)]
  :=
    let K : Δ² → U := \ p → (x : P (base p)) → diagonal-transport-lift-type p x in
    first (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) (2 × 2) Δ²
      (\ (t , s) → t ≡ s ∨ t ≡ 1₂) K
      (\ p → weakfunext-funext funext (P (base p)) (diagonal-transport-lift-type p)
        (\ x →
          let a : B := base p in
          let b : B := base (first p , first p) in
          let w := diagonal-transverse-arrow B base p in
          is-contr-cocartesian-lift funext extext B P inner-P a b w x (rezk-P b) (lifts a b w x)))
      diagonal-boundary-lift)

#def point-along-diagonal-transport uses (funext extext B P inner-P rezk-P lifts base)
  ( p : Δ²)
  ( r : Δ¹)
  ( x : P (base p))
  : P (base (first p , sup (second p) (inf (first p) r)))
  :=
    first (second (diagonal-transport-lifts p x)) r

#def tail-of-diagonal-transport uses (funext extext B P inner-P rezk-P lifts base)
  ( p : Δ²)
  ( r : Δ¹)
  ( x : P (base p))
  : diagonal-transport-lift-type (first p , sup (second p) (inf (first p) r))
      (point-along-diagonal-transport p r x)
  :=
    let a : B := base p in
    let b : B := base (first p , first p) in
    let w := diagonal-transverse-arrow B base p in
    let lift := diagonal-transport-lifts p x in
    ( first lift
    , ( \ s → point-along-diagonal-transport p (sup r s) x
      , is-cocartesian-subarrow-of-cocartesian-lift funext extext B P inner-P rezk-P lifts a b w x lift (r , 1₂)))

#def endpoint-agreement-along-diagonal-transport uses (funext extext B P inner-P rezk-P lifts base)
  ( p : Δ²)
  ( x : P (base p))
  : (r : Δ¹) →
    (first (diagonal-transport-lifts (first p , sup (second p) (inf (first p) r))
      (point-along-diagonal-transport p r x)) = first (diagonal-transport-lifts p x))
    [r ≡ 0₂ ↦ refl, r ≡ 1₂ ↦ refl]
  :=
    let C : Δ¹ → U := \ r →
      let start := point-along-diagonal-transport p r x in
      let E : P (base (first p , first p)) → U := \ y →
        dhom B (base (first p , sup (second p) (inf (first p) r))) (base (first p , first p)) (diagonal-transverse-arrow B base (first p , sup (second p) (inf (first p) r))) P start y in
      let m := diagonal-transport-lifts (first p , sup (second p) (inf (first p) r)) start in
      let n := tail-of-diagonal-transport p r x in
      Eq-Σ (P (base (first p , first p))) E (first m , first (second m)) (first n , first (second n)) in
    let at0 : C 0₂ := (refl , refl) in
    let at1 : C 1₂ := (refl , refl) in
    let comparisons := first (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext)
      2 Δ¹ ∂Δ¹ C
      (\ r →
        let start := point-along-diagonal-transport p r x in
        is-contr-pair-of-lift-comparisons funext extext B P inner-P rezk-P
          (base (first p , sup (second p) (inf (first p) r))) (base (first p , first p)) (diagonal-transverse-arrow B base (first p , sup (second p) (inf (first p) r))) start
          (diagonal-transport-lifts (first p , sup (second p) (inf (first p) r)) start) (tail-of-diagonal-transport p r x))
      (\ r → recOR (r ≡ 0₂ ↦ at0 , r ≡ 1₂ ↦ at1))) in
    \ r → first (comparisons r)

#end diagonal-transports
```
