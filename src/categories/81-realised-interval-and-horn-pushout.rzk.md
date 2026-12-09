# Realised intervals and the inner horn pushout

The realised inner horn is the homotopy pushout of two realised
intervals joined at their common endpoint. Strict agreement at
that endpoint is equivalent to agreement by a path, by weakening
the endpoint extension type. Also the realised triangle is a
retract of the product of two realised intervals, by sorting the
two coordinates by join and meet.

```rzk
#lang rzk-1

#def realised-interval : U := realised-shape 2 Δ¹

#def realised-interval-point : (t : Δ¹) → realised-interval :=
  realised-shape-point 2 Δ¹

#def is-retract-realised-triangle-of-interval-product
  : is-retract-of realised-triangle (product realised-interval realised-interval)
  :=
    let C : U := realised-triangle in
    let R : U := realised-interval in
    let point-C := realised-shape-point (2 × 2) Δ² in
    let point-R := realised-interval-point in
    let split : C → product R R := rec-realised-shape (2 × 2) Δ² (product R R) (\ (t , s) → (point-R t , point-R s)) in
    let sort : R → R → C := rec-realised-shape 2 Δ¹ (R → C) (\ t →
      rec-realised-shape 2 Δ¹ C (\ s → point-C (sup t s , inf t s))) in
    let join : product R R → C := \ (x , y) → sort x y in
    (split , (join , ind-realised-shape (2 × 2) Δ² (\ z → join (split z) = z) (\ _ → refl)))

#def equiv-endpoint-extension-and-fiber-of-evaluation
  ( t : Δ¹)
  ( F : Δ¹ → U)
  ( x : F t)
  : Equiv ((s : Δ¹) → F s [s ≡ t ↦ x])
      (fib ((s : Δ¹) → F s) (F t) (\ g → g t) x)
  :=
    let D : U := (s : Δ¹) → F s in
    let E : U := F t in
    let M : U := ((s : 2 | Δ¹ s ∧ s ≡ t) → F s) in
    let on-end : M := \ _ → x in
    let r : D → M := \ g s → g s in
    let v : M → E := \ h → h t in
    let inv : E → M := \ a _ → a in
    let e : Equiv-of-maps D M r D E (\ g → g t) :=
      (((identity D , v) , \ _ → refl) ,
        (is-equiv-identity D , ((inv , \ _ → refl) , (inv , \ _ → refl)))) in
    let H : U := (s : Δ¹) → F s [s ≡ t ↦ x] in
    let W : U := fib D M r on-end in
    equiv-comp H W (fib D E (\ g → g t) x)
      (extension-type-weakening 2 Δ¹ (\ s → s ≡ t) F on-end)
      (Equiv-of-fibers-Equiv-of-maps D M r D E (\ g → g t) e on-end)

#def composable-edge-data
  ( S : U)
  : U
  := Σ (v : Δ¹ → S) , Σ (u : Δ¹ → S) , u 1₂ = v 0₂

#def equiv-horn-diagrams-and-composable-edge-data
  ( S : U)
  : Equiv (Λ → S) (composable-edge-data S)
  :=
    let R : U := Δ¹ → S in
    let H : U := Λ → S in
    let W : U := Σ (v : R) , (t : Δ¹) → S [t ≡ 1₂ ↦ v 0₂] in
    let split : H → W := \ k → (\ s → k (1₂ , s) , \ t → k (t , 0₂)) in
    let join : W → H := \ (v , u) (t , s) → recOR (s ≡ 0₂ ↦ u t , t ≡ 1₂ ↦ v s) in
    let e : Equiv H W := (split , ((join , \ _ → refl) , (join , \ _ → refl))) in
    let e' : Equiv W (composable-edge-data S) :=
      total-equiv-family-of-equiv R (\ v → (t : Δ¹) → S [t ≡ 1₂ ↦ v 0₂])
        (\ v → fib R S (\ u → u 1₂) (v 0₂))
        (\ v → equiv-endpoint-extension-and-fiber-of-evaluation 1₂ (\ _ → S) (v 0₂)) in
    equiv-comp H W (composable-edge-data S) e e'

#def realised-interval-end
  : Unit → realised-interval
  := \ _ → realised-interval-point 1₂

#def realised-interval-start
  : Unit → realised-interval
  := \ _ → realised-interval-point 0₂

#def realised-edge-pushout : U :=
  homotopy-pushout Unit realised-interval realised-interval realised-interval-end realised-interval-start

#def realised-edge-pushout-to-inner-horn
  : realised-edge-pushout → realised-inner-horn
  :=
    let point := realised-shape-point (2 × 2) Λ²₁ in
    rec-homotopy-pushout Unit realised-interval realised-interval realised-interval-end realised-interval-start
      realised-inner-horn
      (rec-realised-shape 2 Δ¹ realised-inner-horn (\ t → point (t , 0₂)))
      (rec-realised-shape 2 Δ¹ realised-inner-horn (\ s → point (1₂ , s)))
      (\ _ → refl)

#def equiv-realised-edge-pushout-cocones-and-composable-edge-data
  ( funext : FunExt)
  ( S : U)
  : Equiv (homotopy-pushout-cocones Unit realised-interval realised-interval
        realised-interval-end realised-interval-start S)
      (composable-edge-data S)
  :=
    let A : U := realised-interval → S in
    let B : U := Δ¹ → S in
    let e := equiv-maps-from-realised-shape funext 2 Δ¹ S in
    let F : A → A → U := \ v u → u (realised-interval-point 1₂) = v (realised-interval-point 0₂) in
    let G : B → B → U := \ v u → u 1₂ = v 0₂ in
    let K : U := homotopy-pushout-cocones Unit realised-interval realised-interval
      realised-interval-end realised-interval-start S in
    let M : U := Σ (v : A) , Σ (u : A) , F v u in
    let unUnit : Equiv K M :=
      total-equiv-family-of-equiv A (\ v → Σ (u : A) , Unit → F v u)
        (\ v → Σ (u : A) , F v u)
        (\ v → total-equiv-family-of-equiv A (\ u → Unit → F v u) (F v)
          (\ u →
            let Q : U := F v u in
            ( (\ k → k unit)
            , ( (\ q _ → q , \ k →
                  eq-htpy funext Unit (\ _ → Q) (\ _ → k unit) k
                    (\ x → ap Unit Q unit x k (second is-contr-Unit x)))
              , ((\ q _ → q) , \ _ → refl))))) in
    let e' : Equiv M (composable-edge-data S) :=
      let c : (v : A) → Equiv (Σ (u : A) , F v u) (Σ (u : B) , G (first e v) u) := \ v →
        equiv-total-pullback-is-equiv A B (first e) (second e) (G (first e v)) in
      equiv-comp M (Σ (v : A) , Σ (u : B) , G (first e v) u) (composable-edge-data S)
        (total-equiv-family-of-equiv A (\ v → Σ (u : A) , F v u)
          (\ v → Σ (u : B) , G (first e v) u) c)
        (equiv-total-pullback-is-equiv A B (first e) (second e) (\ v → Σ (u : B) , G v u)) in
    equiv-comp K M (composable-edge-data S) unUnit e'

#def is-equiv-restrict-along-realised-edge-pushout-comparison
  ( funext : FunExt)
  ( S : U)
  : is-equiv (realised-inner-horn → S) (realised-edge-pushout → S)
      (\ g x → g (realised-edge-pushout-to-inner-horn x))
  :=
    let H : U := realised-inner-horn in
    let P : U := realised-edge-pushout in
    let R : U := realised-interval in
    let U0 : Unit → R := realised-interval-start in
    let U1 : Unit → R := realised-interval-end in
    let C : U := homotopy-pushout-cocones Unit R R U1 U0 S in
    let W : U := composable-edge-data S in
    let compare : P → H := realised-edge-pushout-to-inner-horn in
    let precomp : (H → S) → P → S := \ g x → g (compare x) in
    let e-H : Equiv (H → S) W := equiv-comp (H → S) (Λ → S) W
      (equiv-maps-from-realised-shape funext (2 × 2) Λ²₁ S)
      (equiv-horn-diagrams-and-composable-edge-data S) in
    let e-P : Equiv (P → S) W := equiv-comp (P → S) C W
      (equiv-restrict-to-pushout-cocone funext Unit R R U1 U0 S)
      (equiv-realised-edge-pushout-cocones-and-composable-edge-data funext S) in
    let same : (g : H → S) → first e-P (precomp g) = first e-H g := \ g →
      let h : H := realised-shape-point (2 × 2) Λ²₁ (1₂ , 0₂) in
      let l : P := pushout-left Unit R R U1 U0 (U1 unit) in
      let r : P := pushout-right Unit R R U1 U0 (U0 unit) in
      let p : l = r := pushout-glue Unit R R U1 U0 unit in
      let L : R → H := rec-realised-shape 2 Δ¹ H (\ t → realised-shape-point (2 × 2) Λ²₁ (t , 0₂)) in
      let V : R → H := rec-realised-shape 2 Δ¹ H (\ s → realised-shape-point (2 × 2) Λ²₁ (1₂ , s)) in
      let b : g h = g h := ap P S l r (precomp g) p in
      let k : g h = g h := ap H S h h g (ap P H l r compare p) in
      let eq : b = refl := concat (g h = g h) b k refl (ap-comp P H S l r compare g p)
        (ap (h = h) (g h = g h) (ap P H l r compare p) refl (ap H S h h g)
          (compute-rec-homotopy-pushout-pushout-glue Unit R R U1 U0 H L V (\ _ → refl) unit)) in
      let from-cocone := first (equiv-realised-edge-pushout-cocones-and-composable-edge-data funext S) in
      ap (g h = g h) W b refl (\ q → from-cocone (\ v → g (V v) , (\ u → g (L u) , \ _ → q))) eq in
    is-equiv-right-factor (H → S) (P → S) W precomp (first e-P) (second e-P)
      (is-equiv-homotopy (H → S) W (\ g → first e-P (precomp g)) (first e-H) same (second e-H))

#def equiv-realised-edge-pushout-and-inner-horn
  ( funext : FunExt)
  : Equiv realised-edge-pushout realised-inner-horn
  :=
    ( realised-edge-pushout-to-inner-horn
    , is-equiv-from-precomposition-tests realised-edge-pushout realised-inner-horn realised-edge-pushout-to-inner-horn
        (is-equiv-restrict-along-realised-edge-pushout-comparison funext))
```
