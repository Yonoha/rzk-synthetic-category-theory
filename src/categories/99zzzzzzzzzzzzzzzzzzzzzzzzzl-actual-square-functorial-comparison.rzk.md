# Functoriality of the path read from the two actual triangles of a square

```rzk
#lang rzk-1

#def path-with-compared-zig-zag
  ( V W : U)
  ( F : V → W)
  ( d a b : V)
  ( p : a = d)
  ( q : b = d)
  ( a' b' : W)
  ( l : a' = F a)
  ( r : b' = F b)
  : path-with-endpoint-comparisons W a' (F a) (F b) b' l
      (ap V W a b F (zig-zag-concat V a d b p q)) r =
    zig-zag-concat W a' (F d) b'
      (concat W a' (F a) (F d) l (ap V W a d F p))
      (concat W b' (F b) (F d) r (ap V W b d F q))
  :=
    let Goal := \ (a0 : V) (p0 : a0 = d) (b0 : V) (q0 : b0 = d)
      (a1 b1 : W) (l0 : a1 = F a0) (r0 : b1 = F b0) →
        path-with-endpoint-comparisons W a1 (F a0) (F b0) b1 l0
          (ap V W a0 b0 F (zig-zag-concat V a0 d b0 p0 q0)) r0 =
        zig-zag-concat W a1 (F d) b1
          (concat W a1 (F a0) (F d) l0 (ap V W a0 d F p0))
          (concat W b1 (F b0) (F d) r0 (ap V W b0 d F q0)) in
    ind-path-end V d
      (\ a0 p0 → (b0 : V) → (q0 : b0 = d) →
        (a1 b1 : W) → (l0 : a1 = F a0) → (r0 : b1 = F b0) →
        Goal a0 p0 b0 q0 a1 b1 l0 r0)
      (\ b0 q0 → ind-path-end V d
        (\ b1 q1 → (a1 a2 : W) → (l0 : a1 = F d) → (r0 : a2 = F b1) →
          Goal d refl b1 q1 a1 a2 l0 r0)
        (\ a1 a2 l0 r0 →
          let a' := F d in
          let q' := rev W a2 a' r0 in
          concat-eq-right W a1 a' a2 l0 (concat W a' a' a2 refl q') q'
            (left-unit-concat W a' a2 q')) b0 q0)
      a p b q a' b' l r

#def ap-hom-square-path-agrees-with-actual-square
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( F : A → B)
  ( Q : Δ¹×Δ¹ → A)
  : ap-hom-square-path A B seg-A seg-B F
      (α00 A Q) (α01 A Q) (α10 A Q) (α11 A Q)
      (\ t → α0* A Q t) (\ t → α*0 A Q t) (\ t → α*1 A Q t) (\ t → α1* A Q t)
      (comp-eq-square-is-segal A seg-A Q) =
    comp-eq-square-is-segal B seg-B (\ t → F (Q t))
  :=
    let x := α00 A Q in
    let y := α01 A Q in
    let z := α10 A Q in
    let t := α11 A Q in
    let top : hom A x y := \ s → α0* A Q s in
    let left : hom A x z := \ s → α*0 A Q s in
    let right : hom A y t := \ s → α*1 A Q s in
    let bottom : hom A z t := \ s → α1* A Q s in
    let H := hom A x t in
    let K := hom B (F x) (F t) in
    let D := ap-hom A B F x t in
    let a := comp-is-segal A seg-A x y t top right in
    let b := comp-is-segal A seg-A x z t left bottom in
    let d : H := \ s → α-diag A Q s in
    let p := uniqueness-comp-is-segal A seg-A x y t top right d (lower-triangle-square A Q) in
    let q := uniqueness-comp-is-segal A seg-A x z t left bottom d (upper-triangle-square A Q) in
    let top' := ap-hom A B F x y top in
    let left' := ap-hom A B F x z left in
    let right' := ap-hom A B F y t right in
    let bottom' := ap-hom A B F z t bottom in
    let a' := comp-is-segal B seg-B (F x) (F y) (F t) top' right' in
    let b' := comp-is-segal B seg-B (F x) (F z) (F t) left' bottom' in
    let l := ap-hom-pullback-cone-composition A B seg-A seg-B F x y t top right in
    let r := ap-hom-pullback-cone-composition A B seg-A seg-B F x z t left bottom in
    let p' := uniqueness-comp-is-segal B seg-B (F x) (F y) (F t) top' right' (D d)
      (\ s → F (lower-triangle-square A Q s)) in
    let q' := uniqueness-comp-is-segal B seg-B (F x) (F z) (F t) left' bottom' (D d)
      (\ s → F (upper-triangle-square A Q s)) in
    let lp := concat K a' (D a) (D d) l (ap H K a d D p) in
    let rq := concat K b' (D b) (D d) r (ap H K b d D q) in
    let native := ap-hom-square-path A B seg-A seg-B F x y z t top left right bottom
      (comp-eq-square-is-segal A seg-A Q) in
    triple-concat (a' = b') native (zig-zag-concat K a' (D d) b' lp rq)
      (zig-zag-concat K a' (D d) b' p' rq) (zig-zag-concat K a' (D d) b' p' q')
      (path-with-compared-zig-zag H K D d a b p q a' b' l r)
      (ap (a' = D d) (a' = b') lp p' (\ m → zig-zag-concat K a' (D d) b' m rq)
        (ap-hom-comparison-through-composite-witness A B seg-A seg-B F x y t top right d (lower-triangle-square A Q)))
      (ap (b' = D d) (a' = b') rq q' (zig-zag-concat K a' (D d) b' p')
        (ap-hom-comparison-through-composite-witness A B seg-A seg-B F x z t left bottom d (upper-triangle-square A Q)))
```
