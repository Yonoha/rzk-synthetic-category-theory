# Cocartesian cancellation and coherent lifts over an interval

If the first and the composite edges of a dependent triangle are
cocartesian, the second edge is cocartesian as well. The proof uses
the source outer tetrahedron filler with a cocartesian first edge.
It applies to the naturality square of a family of lifts issuing
from a fixed source, giving cocartesian subarrows of the resulting
section over an interval.

```rzk
#lang rzk-1

#def is-cocartesian-second-edge-of-cocartesian-composite
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( k : hom B a c)
  ( base-triangle : hom2 B a b c u v k)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( f : dhom B a b u P x y)
  ( g : dhom B b c v P y z)
  ( j : dhom B a c k P x z)
  ( triangle : dhom2 B a b c u v k base-triangle P x y z f g j)
  ( cocart-f : is-cocartesian-arrow B a b u P x y f)
  ( cocart-j : is-cocartesian-arrow B a c k P x z j)
  : is-cocartesian-arrow B b c v P y z g
  :=
    \ d w l tau q h →
      let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
      let k03 : hom B a d := comp-is-segal B seg-B a c d k w in
      let base023 : hom2 B a c d k w k03 := witness-comp-is-segal B seg-B a c d k w in
      let outer-base : (p : Λ³₂) → B := \ ((t , s) , r) →
        recOR (r ≡ 0₂ ↦ base-triangle (t , s), t ≡ s ↦ base023 (t , r), t ≡ 1₂ ↦ tau (s , r)) in
      let base : (p : Δ³) → B [Λ³₂ p ↦ outer-base p] :=
        first (is-contr-fill-second-inner-horn-is-segal extext B seg-B outer-base) in
      let base013 : hom2 B a b d u l k03 := tetra-base-013 B base in
      let composite := first (is-contr-dependent-composites-over-triangle B P inner-P
        a b d u l k03 base013 x y q f h) in
      let h03 := first composite in
      let T013 := second composite in
      let JFactors : U :=
        Σ (m : dhom B c d w P z q) , dhom2 B a c d k w k03 base023 P x z q j m h03 in
      let GFactors : U :=
        Σ (m : dhom B c d w P z q) , dhom2 B b c d v w l tau P y z q g m h in
      let fill : JFactors → U := \ (_ , T023) →
        (((t , s) , r) : Δ³) → P (base ((t , s) , r))
          [r ≡ 0₂ ↦ triangle (t , s), t ≡ s ↦ T023 (t , r), s ≡ r ↦ T013 (t , s)] in
      let witnesses : U := total-type JFactors fill in
      let forget : witnesses → GFactors := \ ((m , _) , H) → (m , \ (s , r) → H ((1₂ , s) , r)) in
      let extend : GFactors → witnesses := \ (m , T123) →
        let horn : (p : Λ³₁) → P (base p) := \ ((t , s) , r) →
          recOR (r ≡ 0₂ ↦ triangle (t , s), s ≡ r ↦ T013 (t , s), t ≡ 1₂ ↦ T123 (s , r)) in
        let H := first (is-contr-fill-dependent-first-inner-horn extext B P inner-P base horn) in
        ((m , \ (t , r) → H ((t , t) , r)) , \ p → H p) in
      is-contr-is-retract-of-is-contr GFactors witnesses (extend , (forget , \ _ → refl))
        (is-contr-sum-of-contractible-fibers JFactors fill (cocart-j d w k03 base023 q h03)
          (\ (m , T023) →
            is-contr-fill-dependent-source-outer-horn-with-cocartesian-edge extext B P inner-P
              base x y z q f g m cocart-f j h03 h triangle T023 T013))

#def interval-prefix
  ( B : U)
  ( a b : B)
  ( u : hom B a b)
  ( t : Δ¹)
  : hom B a (u t)
  := \ r → u (inf t r)

#def interval-subarrow
  ( B : U)
  ( a b : B)
  ( u : hom B a b)
  ( (s , r) : (2 × 2) | s ≤ r)
  : hom B (u s) (u r)
  := \ t → u (sup s (inf r t))

#def is-contr-cocartesian-prefix-lifts-with-last-value
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( last-lift : cocartesian-lift B a b u P x)
  : is-contr ((t : Δ¹) → cocartesian-lift B a (u t) (interval-prefix B a b u t) P x
      [t ≡ 0₂ ↦ (x , ((\ _ → x) , is-cocartesian-identity B P inner-P a x)),
       t ≡ 1₂ ↦ last-lift])
  :=
    let K : Δ¹ → U := \ t → cocartesian-lift B a (u t) (interval-prefix B a b u t) P x in
    let boundary : (t : ∂Δ¹) → K t :=
      \ t → recOR (t ≡ 0₂ ↦ (x , ((\ _ → x) , is-cocartesian-identity B P inner-P a x)),
        t ≡ 1₂ ↦ last-lift) in
    is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) 2 Δ¹ ∂Δ¹ K
      (\ t → is-contr-cocartesian-lift funext extext B P inner-P a (u t)
        (interval-prefix B a b u t) x (rezk-P (u t)) (lifts a (u t) (interval-prefix B a b u t) x))
      boundary

#def is-cocartesian-subarrow-of-section-of-prefix-lifts
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( prefix : (t : Δ¹) → cocartesian-lift B a (u t) (interval-prefix B a b u t) P x)
  ( (s , r) : (2 × 2) | s ≤ r)
  : is-cocartesian-arrow B (u s) (u r) (interval-subarrow B a b u (s , r)) P
      (first (prefix s)) (first (prefix r)) (\ t → first (prefix (sup s (inf r t))))
  :=
    let y : P (u s) := first (prefix s) in
    let z : P (u r) := first (prefix r) in
    let base-square : (2 × 2) → B := \ (m , t) → u (inf (sup s (inf r m)) t) in
    let square : (p : (2 × 2)) → P (base-square p) :=
      \ (m , t) → first (second (prefix (sup s (inf r m)))) t in
    let diag : hom B a (u r) := \ t → base-square (t , t) in
    let diag-lift : dhom B a (u r) diag P x z := \ t → square (t , t) in
    let top := \ ((t , s') : Δ²) → base-square (s' , t) in
    let bottom := \ ((t , s') : Δ²) → base-square (t , s') in
    let cocart-diag :=
      is-cocartesian-composite extext B P inner-P a a (u r) (id-hom B a) (interval-prefix B a b u r)
        diag bottom x x z (\ _ → x) (first (second (prefix r))) diag-lift
        (\ (t , s') → square (t , s'))
        (is-cocartesian-identity B P inner-P a x) (second (second (prefix r))) in
    is-cocartesian-second-edge-of-cocartesian-composite extext B P inner-P a (u s) (u r)
      (interval-prefix B a b u s) (interval-subarrow B a b u (s , r)) diag top x y z
      (first (second (prefix s))) (\ t → first (prefix (sup s (inf r t)))) diag-lift
      (\ (t , s') → square (s' , t)) (second (second (prefix s))) cocart-diag
```

The endpoints of the prefix-lift field also determine its entire
underlying section over the interval. This follows by applying
the cocartesian identity to the two triangles of the square of
prefix lifts.

```rzk
#def edge-of-normalized-prefix-section
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( l : cocartesian-lift B a b u P x)
  ( prefix : (t : Δ¹) → cocartesian-lift B a (u t) (interval-prefix B a b u t) P x
      [t ≡ 0₂ ↦ (x , ((\ _ → x) , is-cocartesian-identity B P inner-P a x)),
       t ≡ 1₂ ↦ l])
  : (\ (t : Δ¹) → first (prefix t)) =_{dhom B a b u P x (first l)} first (second l)
  :=
    let y : P b := first l in
    let square : (p : (2 × 2)) → P (u (inf (first p) (second p))) :=
      \ (s , t) → first (second (prefix s)) t in
    let diag : dhom B a b u P x y := \ t → square (t , t) in
    let F : U := dhom B a b u P x y in
    let Factors : U := Σ (g : F) ,
      dhom2 B a a b (id-hom B a) u u (\ (_, s) → u s) P x x y (\ _ → x) g diag in
    let contr : is-contr Factors :=
      is-cocartesian-identity B P inner-P a x b u u (\ (_, s) → u s) y diag in
    let top : Factors := (\ s → first (prefix s) , \ (t , s) → square (s , t)) in
    let bottom : Factors := (first (second l) , \ (t , s) → square (t , s)) in
    ap Factors F top bottom (\ g → first g) (all-elements-equal-is-contr Factors contr top bottom)
```

As a consequence, restricting the underlying edge of a chosen
cocartesian lift to a subinterval gives a cocartesian edge.

```rzk
#def is-cocartesian-subarrow-of-cocartesian-lift
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( l : cocartesian-lift B a b u P x)
  ( (s , r) : (2 × 2) | s ≤ r)
  : let edge := first (second l) in
    is-cocartesian-arrow B (u s) (u r) (interval-subarrow B a b u (s , r)) P
      (edge s) (edge r) (\ t → edge (sup s (inf r t)))
  :=
    let prefix := first (is-contr-cocartesian-prefix-lifts-with-last-value funext extext B P inner-P rezk-P lifts
      a b u x l) in
    let Edge : U := dhom B a b u P x (first l) in
    let Mark : Edge → U := \ edge →
      is-cocartesian-arrow B (u s) (u r) (interval-subarrow B a b u (s , r)) P
        (edge s) (edge r) (\ t → edge (sup s (inf r t))) in
    transport Edge Mark (\ t → first (prefix t)) (first (second l))
      (edge-of-normalized-prefix-section B P inner-P a b u x l prefix)
      (is-cocartesian-subarrow-of-section-of-prefix-lifts extext B P inner-P a b u x (\ t → prefix t) (s , r))
```
