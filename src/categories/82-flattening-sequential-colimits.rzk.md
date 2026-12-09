# Flattening sequential colimits

A family over a sequential colimit can be restricted to each
stage. The sequential colimit of the resulting dependent sums
is equivalent to the dependent sum over the original colimit.
The comparison sends a stage element and its fiber element to
the same pair in the total space, and sends a gluing path to the
pair path given by transport in the family.

See [Sojakova, van Doorn and Rijke, Sequential Colimits in Homotopy Type Theory](https://florisvandoorn.com/papers/sequential_colimits_homotopy.pdf).
Here the mapping-space proof reuses the dependent cocone argument
for pushouts in [§66](66-flattening-homotopy-pushouts.rzk.md).

```rzk
#lang rzk-1

#section dependent-sequential-cocones

#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)

#def sequence-vertex uses (D step) : U := sequential-colimit D step

#def sequence-point uses (D step)
  : (n : sequence-index) → D n → sequence-vertex
  := sequential-inclusion D step

#variable C : sequence-vertex → U

#def dependent-sequential-cocones uses (D step C)
  : U
  :=
    Σ (f : (n : sequence-index) → (x : D n) → C (sequence-point n x)) ,
      (n : sequence-index) → (x : D n) →
        transport-for-path-constructor sequence-vertex C (sequence-point n x)
          (sequence-point (sequence-next n) (step n x)) (sequential-glue D step n x) (f n x) =
        f (sequence-next n) (step n x)

#def restrict-to-dependent-sequential-cocone uses (D step C)
  ( g : (z : sequence-vertex) → C z)
  : dependent-sequential-cocones
  :=
    ( \ n x → g (sequence-point n x)
    , \ n x → dependent-action-for-path-constructor sequence-vertex C g (sequence-point n x)
        (sequence-point (sequence-next n) (step n x)) (sequential-glue D step n x))

#def assemble-dependent-sequential-cocone uses (D step C)
  ( (f , h) : dependent-sequential-cocones)
  : (z : sequence-vertex) → C z
  := ind-sequential-colimit D step C f h

#def equiv-restrict-to-dependent-sequential-cocone uses (D step C)
  ( funext : FunExt)
  : Equiv ((z : sequence-vertex) → C z) dependent-sequential-cocones
  :=
    let Q : U := sequence-vertex in
    let incl := sequence-point in
    let glue := sequential-glue D step in
    let decompose := restrict-to-dependent-sequential-cocone in
    let assemble := assemble-dependent-sequential-cocone in
    let retract : (g : (z : Q) → C z) → assemble (decompose g) = g := \ g →
      let g' : (z : Q) → C z := assemble (decompose g) in
      let P : Q → U := \ z → g' z = g z in
      let path-case : (n : sequence-index) → (a : D n) →
          transport-for-path-constructor Q P (incl n a) (incl (sequence-next n) (step n a)) (glue n a) refl = refl :=
        \ n a →
          let x : Q := incl n a in
          let y : Q := incl (sequence-next n) (step n a) in
          let p : x = y := glue n a in
          let z : C y := transport-for-path-constructor Q C x y p (g x) in
          let image : z = g y := dependent-action-for-path-constructor Q C g x y p in
          let image' : z = g y := dependent-action-for-path-constructor Q C g' x y p in
          let beta := compute-ind-sequential-colimit-sequential-glue D step C (first (decompose g)) (second (decompose g)) n a in
          let rhs : z = g y := concat (C y) z z (g y) refl image in
          pathover-of-dependent-pointwise-equality Q C g' g x y p refl refl
            (concat (z = g y) image' image rhs beta
              (rev (z = g y) rhs image (left-unit-concat (C y) z (g y) image))) in
      eq-htpy funext Q C g' g (ind-sequential-colimit D step P (\ _ _ → refl) path-case) in
    let section-law : (c : dependent-sequential-cocones) → decompose (assemble c) = c := \ (f , h) →
      let T : sequence-index → U := \ n → (x : D n) →
        transport-for-path-constructor Q C (incl n x) (incl (sequence-next n) (step n x)) (glue n x) (f n x) =
        f (sequence-next n) (step n x) in
      let k : (n : sequence-index) → T n := second (decompose (assemble (f , h))) in
      let pointwise : (n : sequence-index) → k n = h n := \ n →
        eq-htpy funext (D n) (\ x →
          transport-for-path-constructor Q C (incl n x) (incl (sequence-next n) (step n x)) (glue n x) (f n x) =
          f (sequence-next n) (step n x)) (k n) (h n)
          (compute-ind-sequential-colimit-sequential-glue D step C f h n) in
      ap ((n : sequence-index) → T n) dependent-sequential-cocones k h (\ e → (f , e))
        (eq-htpy funext sequence-index T k h pointwise) in
    (decompose , ((assemble , retract) , (assemble , section-law)))

#end dependent-sequential-cocones
```

## Flattening the dependent sum

```rzk
#section flattening-sequential-colimit

#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)
#variable C : sequential-colimit D step → U

#def flattening-sequential-fiber uses (D step C)
  : (n : sequence-index) → D n → U
  := \ n x → C (sequential-inclusion D step n x)

#def flattening-sequential-stage uses (D step C)
  : sequence-index → U
  := \ n → total-type (D n) (flattening-sequential-fiber n)

#def flattening-sequential-step uses (D step C)
  : (n : sequence-index) → flattening-sequential-stage n → flattening-sequential-stage (sequence-next n)
  :=
    \ n (x , y) → (step n x ,
      transport-for-path-constructor (sequential-colimit D step) C
        (sequential-inclusion D step n x) (sequential-inclusion D step (sequence-next n) (step n x))
        (sequential-glue D step n x) y)

#def flattened-sequential-colimit uses (D step C)
  : U
  := sequential-colimit flattening-sequential-stage flattening-sequential-step

#def flattening-sequential-colimit-point-map uses (D step C)
  : (n : sequence-index) → flattening-sequential-stage n → total-type (sequential-colimit D step) C
  := \ n (x , u) → (sequential-inclusion D step n x , u)

#def flattening-sequential-colimit-path-map uses (D step C)
  : (n : sequence-index) → (z : flattening-sequential-stage n) →
    flattening-sequential-colimit-point-map n z =
    flattening-sequential-colimit-point-map (sequence-next n) (flattening-sequential-step n z)
  :=
    \ n (x , u) → pair-path-for-constructor-transport (sequential-colimit D step) C
      (sequential-inclusion D step n x) (sequential-inclusion D step (sequence-next n) (step n x))
      (sequential-glue D step n x) u

#def flattening-sequential-colimit-comparison uses (D step C)
  : flattened-sequential-colimit → total-type (sequential-colimit D step) C
  :=
    rec-sequential-colimit flattening-sequential-stage flattening-sequential-step
      (total-type (sequential-colimit D step) C) flattening-sequential-colimit-point-map flattening-sequential-colimit-path-map

#def equiv-flattening-sequential-cocones uses (D step C)
  ( funext : FunExt)
  ( S : U)
  : Equiv (dependent-sequential-cocones D step (\ z → C z → S))
      (sequential-colimit-cocones flattening-sequential-stage flattening-sequential-step S)
  :=
    let Q : U := sequential-colimit D step in
    let incl := sequential-inclusion D step in
    let A : U := (n : sequence-index) → (x : D n) → C (incl n x) → S in
    let B : U := (n : sequence-index) → flattening-sequential-stage n → S in
    let eval : A → B := \ f n (x , u) → f n x u in
    let curry : B → A := \ g n x u → g n (x , u) in
    let e : is-equiv A B eval := ((curry , \ _ → refl) , (curry , \ _ → refl)) in
    let paths : A → sequence-index → U := \ f n →
      (x : D n) → transport-for-path-constructor Q (\ z → C z → S) (incl n x)
        (incl (sequence-next n) (step n x)) (sequential-glue D step n x) (f n x) = f (sequence-next n) (step n x) in
    let points : B → sequence-index → U := \ g n →
      (z : flattening-sequential-stage n) → g n z = g (sequence-next n) (flattening-sequential-step n z) in
    let convert : (f : A) → (n : sequence-index) → Equiv (paths f n) (points (eval f) n) := \ f n →
      let m := sequence-next n in
      let F : D n → U := \ x → C (incl n x) in
      let G : (x : D n) → F x → U := \ x u →
        f n x u = eval f m (flattening-sequential-step n (x , u)) in
      let E : D n → U := \ x → transport-for-path-constructor Q (\ z → C z → S) (incl n x) (incl m (step n x))
        (sequential-glue D step n x) (f n x) = f m (step n x) in
      equiv-comp (paths f n) ((x : D n) → (u : F x) → G x u) (points (eval f) n)
        (equiv-function-equiv-family funext (D n) E (\ x → (u : F x) → G x u)
          (\ x → equiv-function-pathover-and-pointwise-path funext Q S C (incl n x) (incl m (step n x))
            (sequential-glue D step n x) (f n x) (f m (step n x))))
        (inv-equiv (points (eval f) n) ((x : D n) → (u : F x) → G x u) (equiv-dependent-curry (D n) F G)) in
    let Raw : U := dependent-sequential-cocones D step (\ z → C z → S) in
    let Mid : U := Σ (f : A) , (n : sequence-index) → points (eval f) n in
    let Out : U := sequential-colimit-cocones flattening-sequential-stage flattening-sequential-step S in
    equiv-comp Raw Mid Out (total-equiv-family-of-equiv A (\ f → (n : sequence-index) → paths f n)
      (\ f → (n : sequence-index) → points (eval f) n)
      (\ f → equiv-function-equiv-family funext sequence-index (paths f) (points (eval f)) (convert f)))
      (equiv-total-pullback-is-equiv A B eval e (\ g → (n : sequence-index) → points g n))

#def equiv-maps-from-sequential-flattening-total uses (D step C)
  ( funext : FunExt)
  ( S : U)
  : Equiv (total-type (sequential-colimit D step) C → S)
      (sequential-colimit-cocones flattening-sequential-stage flattening-sequential-step S)
  :=
    let Q : U := sequential-colimit D step in
    let E : Q → U := \ z → C z → S in
    equiv-triple-comp (total-type Q C → S) ((z : Q) → E z) (dependent-sequential-cocones D step E)
      (sequential-colimit-cocones flattening-sequential-stage flattening-sequential-step S)
      (equiv-dependent-curry Q C (\ _ _ → S))
      (equiv-restrict-to-dependent-sequential-cocone D step E funext)
      (equiv-flattening-sequential-cocones funext S)

#def flattening-sequential-colimit-comparison-respects-cocones uses (D step C)
  ( funext : FunExt)
  ( S : U)
  ( k : total-type (sequential-colimit D step) C → S)
  : restrict-to-sequential-colimit-cocone flattening-sequential-stage flattening-sequential-step S
      (\ z → k (flattening-sequential-colimit-comparison z)) =
    first (equiv-maps-from-sequential-flattening-total funext S) k
  :=
    let Q : U := sequential-colimit D step in
    let T : U := total-type Q C in
    let W : U := flattened-sequential-colimit in
    let compare : W → T := flattening-sequential-colimit-comparison in
    let base := sequential-inclusion D step in
    let incl := sequential-inclusion flattening-sequential-stage flattening-sequential-step in
    let points := flattening-sequential-colimit-point-map in
    let cell := flattening-sequential-colimit-path-map in
    let K : U := sequential-colimit-cocones flattening-sequential-stage flattening-sequential-step S in
    let Path : sequence-index → U := \ n → (a : flattening-sequential-stage n) →
      k (points n a) = k (points (sequence-next n) (flattening-sequential-step n a)) in
    let lhs : (n : sequence-index) → Path n :=
      second (restrict-to-sequential-colimit-cocone flattening-sequential-stage flattening-sequential-step S (\ z → k (compare z))) in
    let rhs : (n : sequence-index) → Path n := second (first (equiv-maps-from-sequential-flattening-total funext S) k) in
    let commutes : (n : sequence-index) → (a : flattening-sequential-stage n) → lhs n a = rhs n a := \ n (x , u) →
      let m := sequence-next n in
      let a : flattening-sequential-stage n := (x , u) in
      let old : W := incl n a in
      let new : W := incl m (flattening-sequential-step n a) in
      let p : old = new := sequential-glue flattening-sequential-stage flattening-sequential-step n a in
      let src : T := points n a in
      let tgt : T := points m (flattening-sequential-step n a) in
      let beta := compute-rec-sequential-colimit-sequential-glue flattening-sequential-stage flattening-sequential-step T points cell n a in
      let E : U := k src = k tgt in
      let lhs' : E := ap T S src tgt k (ap W T old new compare p) in
      let rhs' : E := ap T S src tgt k (cell n a) in
      let comparison := pointwise-action-on-transported-pair funext Q S C (base n x) (base m (step n x))
        (sequential-glue D step n x) k u in
      triple-concat E (lhs n a) lhs' rhs' (rhs n a)
        (ap-comp W T S old new compare k p)
        (ap-eq T S src tgt k (ap W T old new compare p) (cell n a) beta)
        (rev E (rhs n a) rhs' comparison) in
    ap ((n : sequence-index) → Path n) K lhs rhs (\ h → (\ n a → k (points n a) , h))
      (eq-htpy funext sequence-index Path lhs rhs (\ n →
        eq-htpy funext (flattening-sequential-stage n)
          (\ a → k (points n a) = k (points (sequence-next n) (flattening-sequential-step n a)))
          (lhs n) (rhs n) (commutes n)))

#def is-equiv-flattening-sequential-colimit-comparison uses (D step C)
  ( funext : FunExt)
  : is-equiv flattened-sequential-colimit (total-type (sequential-colimit D step) C) flattening-sequential-colimit-comparison
  :=
    let T : U := total-type (sequential-colimit D step) C in
    let W : U := flattened-sequential-colimit in
    is-equiv-from-precomposition-tests W T flattening-sequential-colimit-comparison (\ S →
      let K : U := sequential-colimit-cocones flattening-sequential-stage flattening-sequential-step S in
      let precomp : (T → S) → W → S := \ k z → k (flattening-sequential-colimit-comparison z) in
      let restrict : Equiv (W → S) K := equiv-restrict-to-sequential-colimit-cocone flattening-sequential-stage flattening-sequential-step S funext in
      let compare : Equiv (T → S) K := equiv-maps-from-sequential-flattening-total funext S in
      is-equiv-right-factor (T → S) (W → S) K precomp (first restrict) (second restrict)
        (is-equiv-homotopy (T → S) K (\ k → first restrict (precomp k)) (first compare)
          (flattening-sequential-colimit-comparison-respects-cocones funext S) (second compare)))

#end flattening-sequential-colimit
```

## Restriction to the initial stage after base change

```rzk
#def is-equiv-restrict-to-initial-stage-after-flattening
  ( funext : FunExt)
  ( D : sequence-index → U)
  ( step : (n : sequence-index) → D n → D (sequence-next n))
  ( C : sequential-colimit D step → U)
  ( S : U)
  ( local-step : (n : sequence-index) →
      is-equiv (flattening-sequential-stage D step C (sequence-next n) → S) (flattening-sequential-stage D step C n → S)
        (\ k a → k (flattening-sequential-step D step C n a)))
  : is-equiv (total-type (sequential-colimit D step) C → S) (flattening-sequential-stage D step C sequence-zero → S)
      (\ k a → k (flattening-sequential-colimit-point-map D step C sequence-zero a))
  :=
    let T : U := total-type (sequential-colimit D step) C in
    let W : U := flattened-sequential-colimit D step C in
    let A : U := flattening-sequential-stage D step C sequence-zero in
    let q : W → T := flattening-sequential-colimit-comparison D step C in
    is-equiv-comp (T → S) (W → S) (A → S)
      (\ k z → k (q z))
      (is-equiv-precompose-with-equivalence funext W T S (q , is-equiv-flattening-sequential-colimit-comparison D step C funext))
      (\ k a → k (sequential-inclusion (flattening-sequential-stage D step C) (flattening-sequential-step D step C) sequence-zero a))
      (is-equiv-restrict-to-initial-stage funext (flattening-sequential-stage D step C)
        (flattening-sequential-step D step C) S local-step)
```
