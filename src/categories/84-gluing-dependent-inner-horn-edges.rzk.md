# Gluing the two dependent edges of a horn

After pulling back the realised inner horn along a family on the
triangle, the resulting total is the homotopy pushout of the two
edge totals over the middle fiber. The left leg includes the middle
fiber at the terminal endpoint of the first edge. The right leg
includes it at the initial endpoint of the second edge. This is a
statement about the horn total. The comparison of this pushout with
the triangle total on Segal targets is the separate flatness test.

```rzk
#lang rzk-1

#section gluing-dependent-inner-horn-edges

#variable B : U
#variable P : B → U
#variable alpha : Δ² → B

#def left-interval-in-horn
  : realised-interval → realised-inner-horn
  := rec-realised-shape 2 Δ¹ realised-inner-horn (\ t → realised-shape-point (2 × 2) Λ²₁ (t , 0₂))

#def right-interval-in-horn
  : realised-interval → realised-inner-horn
  := rec-realised-shape 2 Δ¹ realised-inner-horn (\ t → realised-shape-point (2 × 2) Λ²₁ (1₂ , t))

#def realised-horn-coefficients uses (B P alpha)
  : realised-inner-horn → U
  := realised-shape-family (2 × 2) Λ²₁ (\ z → P (alpha z))

#def middle-fiber-of-inner-horn uses (B P alpha)
  : U
  := P (alpha (1₂ , 0₂))

#def left-edge-total uses (B P alpha)
  : U
  := total-type realised-interval (\ r → realised-horn-coefficients (left-interval-in-horn r))

#def right-edge-total uses (B P alpha)
  : U
  := total-type realised-interval (\ r → realised-horn-coefficients (right-interval-in-horn r))

#def equiv-left-dependent-shape-total-and-left-edge-total uses (B P alpha)
  : Equiv (dependent-shape-total 2 Δ¹ (\ t → P (alpha (t , 0₂)))) left-edge-total
  :=
    equiv-dependent-shape-total-and-sum-over-realised-shape 2 Δ¹
      (\ r → realised-horn-coefficients (left-interval-in-horn r))

#def equiv-right-dependent-shape-total-and-right-edge-total uses (B P alpha)
  : Equiv (dependent-shape-total 2 Δ¹ (\ t → P (alpha (1₂ , t)))) right-edge-total
  :=
    equiv-dependent-shape-total-and-sum-over-realised-shape 2 Δ¹
      (\ r → realised-horn-coefficients (right-interval-in-horn r))

#def middle-fiber-to-left-edge-total uses (B P alpha)
  : middle-fiber-of-inner-horn → left-edge-total
  := \ u → (realised-interval-point 1₂ , u)

#def middle-fiber-to-right-edge-total uses (B P alpha)
  : middle-fiber-of-inner-horn → right-edge-total
  := \ u → (realised-interval-point 0₂ , u)

#def dependent-edge-pushout uses (B P alpha)
  : U
  := homotopy-pushout middle-fiber-of-inner-horn left-edge-total right-edge-total
      middle-fiber-to-left-edge-total middle-fiber-to-right-edge-total

#def equiv-dependent-edge-pushout-and-horn-total uses (B P alpha)
  ( funext : FunExt)
  : Equiv dependent-edge-pushout (horn-dependent-shape-total B P alpha)
  :=
    let I : U := realised-interval in
    let Q : U := realised-edge-pushout in
    let H : U := realised-inner-horn in
    let a : Unit → I := realised-interval-end in
    let b : Unit → I := realised-interval-start in
    let incl : Q → H := realised-edge-pushout-to-inner-horn in
    let P-H : H → U := realised-shape-family (2 × 2) Λ²₁ (\ z → P (alpha z)) in
    let P-Q : Q → U := \ z → P-H (incl z) in
    let K : U := flattening-span Unit I I a b P-Q in
    let L : U := left-edge-total in
    let R : U := right-edge-total in
    let middle : U := middle-fiber-of-inner-horn in
    let left : K → L := flattening-span-left Unit I I a b P-Q in
    let right : K → R := flattening-span-right Unit I I a b P-Q in
    let right' : K → R := \ (_ , z) → middle-fiber-to-right-edge-total z in
    let mid : H := realised-shape-point (2 × 2) Λ²₁ (1₂ , 0₂) in
    let il : I → H := left-interval-in-horn in
    let ir : I → H := right-interval-in-horn in
    let same-right : right' = right :=
      eq-htpy funext K (\ _ → R) right' right (\ (s , z) →
        let x : Q := pushout-left Unit I I a b (a s) in
        let y : Q := pushout-right Unit I I a b (b s) in
        let p : x = y := pushout-glue Unit I I a b s in
        let beta : ap Q H x y incl p = refl :=
          compute-rec-homotopy-pushout-pushout-glue Unit I I a b H il ir (\ _ → refl) s in
        let trans : middle := transport-for-path-constructor Q P-Q x y p z in
        let trans' : middle := transport-for-path-constructor H P-H mid mid (ap Q H x y incl p) z in
        let eq-z : trans = z := concat middle trans trans' z
          (constructor-transport-of-pullback-family Q H P-H incl x y p z)
          (ap (mid = mid) middle (ap Q H x y incl p) refl
            (\ e → transport-for-path-constructor H P-H mid mid e z) beta) in
        ap middle R z trans middle-fiber-to-right-edge-total (rev middle trans z eq-z)) in
    let cup : middle → K := \ u → (unit , u) in
    let cup-inv : K → middle := \ (_, u) → u in
    let eq-cup : is-equiv middle K cup :=
      ( (cup-inv , \ _ → refl)
      , (cup-inv , \ (s , u) → ap Unit K unit s (\ t → (t , u)) (second is-contr-Unit s))) in
    let W' : U := homotopy-pushout K L R left right' in
    let W : U := flattened-pushout Unit I I a b P-Q in
    let e0 : Equiv dependent-edge-pushout W' :=
      ( pushout-map-from-apex-map middle K L R cup left right'
      , is-equiv-pushout-map-from-apex-equiv middle K L R cup left right' funext eq-cup) in
    let e1 : Equiv W' W :=
      equiv-transport (K → R) (\ q → homotopy-pushout K L R left q) right' right same-right in
    let e2 : Equiv W (total-type Q P-Q) :=
      (flattening-comparison Unit I I a b P-Q , is-equiv-flattening-comparison Unit I I a b P-Q funext) in
    let e3 : Equiv (total-type Q P-Q) (total-type H P-H) :=
      equiv-total-pullback-is-equiv Q H incl (second (equiv-realised-edge-pushout-and-inner-horn funext)) P-H in
    let e4 : Equiv (horn-dependent-shape-total B P alpha) (total-type H P-H) :=
      equiv-dependent-shape-total-and-sum-over-realised-shape (2 × 2) Λ²₁ P-H in
    equiv-comp dependent-edge-pushout W (horn-dependent-shape-total B P alpha)
      (equiv-comp dependent-edge-pushout W' W e0 e1)
      (equiv-triple-comp W (total-type Q P-Q) (total-type H P-H) (horn-dependent-shape-total B P alpha)
        e2 e3 (inv-equiv (horn-dependent-shape-total B P alpha) (total-type H P-H) e4))

#def dependent-edge-pushout-to-triangle-total uses (B P alpha)
  ( funext : FunExt)
  : dependent-edge-pushout → triangle-dependent-shape-total B P alpha
  :=
    \ z → horn-to-triangle-dependent-shape-total B P alpha (first (equiv-dependent-edge-pushout-and-horn-total funext) z)

#def iff-flatness-and-mapping-equivalence-from-dependent-edge-pushout uses (B P alpha)
  ( funext : FunExt)
  ( S : U)
  : iff (is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha)
      (is-equiv (triangle-dependent-shape-total B P alpha → S) (dependent-edge-pushout → S)
        (\ k z → k (dependent-edge-pushout-to-triangle-total funext z)))
  :=
    let T : U := triangle-dependent-shape-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let W : U := dependent-edge-pushout in
    let e := equiv-dependent-edge-pushout-and-horn-total funext in
    let f : (T → S) → H → S := \ k z → k (horn-to-triangle-dependent-shape-total B P alpha z) in
    let g : (H → S) → W → S := \ k z → k (first e z) in
    let eq-g := is-equiv-precompose-with-equivalence funext W H S e in
    ( (\ local-f → is-equiv-comp (T → S) (H → S) (W → S) f local-f g eq-g)
    , is-equiv-right-factor (T → S) (H → S) (W → S) f g eq-g)

#end gluing-dependent-inner-horn-edges
```
