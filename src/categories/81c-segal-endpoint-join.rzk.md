# Segal preservation by endpoint data over the realised interval

[HTT Proposition 1.2.8.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=59)
(Joyal, April 9, 2017, printed p. 41) says that joining two
quasicategories gives a quasicategory. The
[Lean proof](https://github.com/higher-category-formalization/lean-formalizations/blob/ae1c59fb581a37f49004cea20a588db6753d7c56/LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean)
uses the interval projection of the simplicial join. An inner horn
lies over a single endpoint or contains both full blocks of its cut.

Here we study the corresponding endpoint data in Rzk. Over a point
of the realised interval we give a map from the paths out of the start
to the left type and a map from the paths out of the end to the right
type. With function extensionality, evaluation at reflexivity recovers
the two input types at the respective endpoints.

Under extension extensionality, this construction preserves Segal types
for all inputs exactly when the realised interval is Segal and the two
endpoint path families are Segal exponentiable. The forward construction
from these three conditions needs no extensionality. The converse uses
extension extensionality only for the Segal structure of the unit type.

This is a partial comparison. We leave open the three conditions on the
realised interval and the comparison of this total type with the ordered
simplicial join in a sound model. The homotopy pushout of the product
projections in module 67 has a different universal property.

```rzk
#lang rzk-1

#def endpoint-join-left-paths
  ( t : realised-interval)
  : U
  := realised-interval-point 0₂ = t

#def endpoint-join-right-paths
  ( t : realised-interval)
  : U
  := realised-interval-point 1₂ = t

#def endpoint-join-family
  ( X Y : U)
  ( t : realised-interval)
  : U
  := product (endpoint-join-left-paths t → X) (endpoint-join-right-paths t → Y)

#def endpoint-join
  ( X Y : U)
  : U
  := total-type realised-interval (endpoint-join-family X Y)

#def endpoint-join-preserves-segal
  : U
  := (X Y : U) → is-segal X → is-segal Y → is-segal (endpoint-join X Y)

#def endpoint-join-conditions
  : U
  :=
    product (is-segal realised-interval)
      (product
        (is-segal-exponentiable-family realised-interval endpoint-join-left-paths)
        (is-segal-exponentiable-family realised-interval endpoint-join-right-paths))
```

## Pairing the two relative fillers

Fix the base triangle. Restriction to its two coordinates exhibits the
type of paired extensions as a retract of the product of extension
types. The relative criterion of module 52 then supplies Segality of
the total type.

```rzk
#def is-segal-endpoint-join
  ( conditions : endpoint-join-conditions)
  : endpoint-join-preserves-segal
  :=
    \ X Y seg-X seg-Y →
      let I := realised-interval in
      let P := endpoint-join-family X Y in
      let left : I → U := \ t → endpoint-join-left-paths t → X in
      let right : I → U := \ t → endpoint-join-right-paths t → Y in
      let lift-left := first (second conditions) X seg-X in
      let lift-right := second (second conditions) Y seg-Y in
      is-segal-total-type-from-relative-inner-horn-filling I P (first conditions)
        (\ base boundary →
          let l : (t : Λ) → left (base t) := \ t → first (boundary t) in
          let r : (t : Λ) → right (base t) := \ t → second (boundary t) in
          let L : U := (t : Δ²) → left (base t) [Λ t ↦ l t] in
          let R : U := (t : Δ²) → right (base t) [Λ t ↦ r t] in
          is-contr-is-retract-of-is-contr
            ((t : Δ²) → P (base t) [Λ t ↦ boundary t]) (product L R)
            ( \ h → ((\ t → first (h t)) , (\ t → second (h t)))
            , ( \ k t → (first k t , second k t) , \ _ → refl))
            (is-contr-product L R (lift-left base l) (lift-right base r)))
```

## Detecting the interval and each path family

The unit type can fill the unused coordinates. With two units, an
interval horn lifts to a horn in the total type and projection exhibits
the original extension type as a retract. With one unit, the same
argument over a fixed triangle gives the exponentiability test for the
other coordinate.

```rzk
#def is-segal-interval-from-endpoint-join
  ( seg-unit : is-segal Unit)
  ( preserves : endpoint-join-preserves-segal)
  : is-segal realised-interval
  :=
    let I := realised-interval in
    let J := endpoint-join Unit Unit in
    let section : I → J := \ t → (t , ((\ _ → unit) , (\ _ → unit))) in
    let seg-J := preserves Unit Unit seg-unit seg-unit in
    is-segal-has-unique-inner-extensions I
      (\ boundary →
        let lifted : Λ → J := \ t → section (boundary t) in
        is-contr-is-retract-of-is-contr
          ((t : Δ²) → I [Λ t ↦ boundary t]) ((t : Δ²) → J [Λ t ↦ lifted t])
          ((\ f t → section (f t)) , ((\ g t → first (g t)) , \ _ → refl))
          (has-unique-inner-extensions-is-segal J seg-J lifted))

#def endpoint-join-conditions-from-preservation
  ( seg-unit : is-segal Unit)
  ( preserves : endpoint-join-preserves-segal)
  : endpoint-join-conditions
  :=
    let I := realised-interval in
    let seg-I := is-segal-interval-from-endpoint-join seg-unit preserves in
    ( seg-I
    , ( \ X seg-X base boundary →
          let P := endpoint-join-family X Unit in
          let relative := relative-inner-horn-filling-from-segal-total-type I P seg-I
            (preserves X Unit seg-X seg-unit) in
          let lifted : (t : Λ) → P (base t) := \ t → (boundary t , \ _ → unit) in
          is-contr-is-retract-of-is-contr
            ((t : Δ²) → (endpoint-join-left-paths (base t) → X) [Λ t ↦ boundary t])
            ((t : Δ²) → P (base t) [Λ t ↦ lifted t])
            ((\ f t → (f t , \ _ → unit)) , ((\ g t → first (g t)) , \ _ → refl))
            (relative base lifted)
      , \ Y seg-Y base boundary →
          let P := endpoint-join-family Unit Y in
          let relative := relative-inner-horn-filling-from-segal-total-type I P seg-I
            (preserves Unit Y seg-unit seg-Y) in
          let lifted : (t : Λ) → P (base t) := \ t → ((\ _ → unit) , boundary t) in
          is-contr-is-retract-of-is-contr
            ((t : Δ²) → (endpoint-join-right-paths (base t) → Y) [Λ t ↦ boundary t])
            ((t : Δ²) → P (base t) [Λ t ↦ lifted t])
            ((\ f t → ((\ _ → unit) , f t)) , ((\ g t → second (g t)) , \ _ → refl))
            (relative base lifted)))

#def iff-endpoint-join-preserves-segal
  ( extext : ExtExt)
  : iff endpoint-join-preserves-segal endpoint-join-conditions
  :=
    ( \ preserves → endpoint-join-conditions-from-preservation (is-segal-Unit extext) preserves
    , \ conditions X Y → is-segal-endpoint-join conditions X Y)
```

## Endpoint evaluation

The path code of module 68 makes every loop at a realised point
equal to reflexivity. A path from the start to the end would give
a realised witness of the inconsistent tope where a point is both
zero and one. Thus the opposite coordinate can always be filled,
even if its target is empty.

```rzk
#def endpoint-join-loop-is-prop
  ( t : Δ¹)
  : is-prop (realised-interval-point t = realised-interval-point t)
  :=
    let x := realised-interval-point t in
    is-prop-Equiv-is-prop (x = x) (realised-cube-point-equality 2 t t)
      (equiv-realised-shape-path-code 2 Δ¹ t x)
      (is-prop-realised-cube-point-equality 2 t t)

#def endpoint-join-cross-path-elim
  ( X : U)
  ( p : realised-interval-point 0₂ = realised-interval-point 1₂)
  : X
  :=
    rec-realised-shape 2 (\ t → t ≡ 0₂ ∧ t ≡ 1₂) X (\ _ → recBOT)
      (encode-realised-shape-path 2 Δ¹ 0₂ (realised-interval-point 1₂) p)

#def equiv-endpoint-join-family-start
  ( funext : FunExt)
  ( X Y : U)
  : Equiv (endpoint-join-family X Y (realised-interval-point 0₂)) X
  :=
    let a := realised-interval-point 0₂ in
    let b := realised-interval-point 1₂ in
    let A : U := a = a in
    let B : U := b = a in
    let P := endpoint-join-family X Y a in
    let evaluate : P → X := \ z → first z refl in
    let empty : (C : U) → B → C := \ C p →
      endpoint-join-cross-path-elim C (rev realised-interval b a p) in
    let insert : X → P := \ x → ((\ _ → x) , (\ p → empty Y p)) in
    let recover : (z : P) → insert (evaluate z) = z := \ z →
      let f := first z in
      let g := second z in
      path-product (A → X) (B → Y) (\ _ → f refl) f (\ p → empty Y p) g
        (eq-htpy funext A (\ _ → X) (\ _ → f refl) f
          (\ p → ap A X refl p f (first (endpoint-join-loop-is-prop 0₂ refl p))))
        (eq-htpy funext B (\ _ → Y) (\ p → empty Y p) g
          (\ p → empty (empty Y p = g p) p)) in
    (evaluate , ((insert , recover) , (insert , \ _ → refl)))

#def equiv-endpoint-join-family-end
  ( funext : FunExt)
  ( X Y : U)
  : Equiv (endpoint-join-family X Y (realised-interval-point 1₂)) Y
  :=
    let a := realised-interval-point 0₂ in
    let b := realised-interval-point 1₂ in
    let A : U := a = b in
    let B : U := b = b in
    let P := endpoint-join-family X Y b in
    let evaluate : P → Y := \ z → second z refl in
    let empty : (C : U) → A → C := \ C p → endpoint-join-cross-path-elim C p in
    let insert : Y → P := \ y → ((\ p → empty X p) , (\ _ → y)) in
    let recover : (z : P) → insert (evaluate z) = z := \ z →
      let f := first z in
      let g := second z in
      path-product (A → X) (B → Y) (\ p → empty X p) f (\ _ → g refl) g
        (eq-htpy funext A (\ _ → X) (\ p → empty X p) f
          (\ p → empty (empty X p = f p) p))
        (eq-htpy funext B (\ _ → Y) (\ _ → g refl) g
          (\ p → ap B Y refl p g (first (endpoint-join-loop-is-prop 1₂ refl p)))) in
    (evaluate , ((insert , recover) , (insert , \ _ → refl)))
```
