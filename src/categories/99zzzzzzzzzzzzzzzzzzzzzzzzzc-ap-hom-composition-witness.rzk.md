# Comparison with an arbitrary witness of composition

```rzk
#lang rzk-1

#def ap-hom-comparison-through-composite-witness
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( F : A → B)
  ( x y z : A)
  ( f : hom A x y)
  ( g : hom A y z)
  ( h : hom A x z)
  ( witness : hom2 A x y z f g h)
  : let U0 := hom A x z in
    let U1 := hom B (F x) (F z) in
    let map := ap-hom A B F x z in
    let f' := ap-hom A B F x y f in
    let g' := ap-hom A B F y z g in
    let c := comp-is-segal A seg-A x y z f g in
    let d := comp-is-segal B seg-B (F x) (F y) (F z) f' g' in
    concat U1 d (map c) (map h)
      (ap-hom-pullback-cone-composition A B seg-A seg-B F x y z f g)
      (ap U0 U1 c h map (uniqueness-comp-is-segal A seg-A x y z f g h witness)) =
      uniqueness-comp-is-segal B seg-B (F x) (F y) (F z) f' g' (map h) (\ t → F (witness t))
  :=
    let U0 := hom A x z in
    let U1 := hom B (F x) (F z) in
    let map := ap-hom A B F x z in
    let f' := ap-hom A B F x y f in
    let g' := ap-hom A B F y z g in
    let T0 := Σ (k : U0) , hom2 A x y z f g k in
    let T1 := Σ (k : U1) , hom2 B (F x) (F y) (F z) f' g' k in
    let D0 := seg-A x y z f g in
    let D1 := seg-B (F x) (F y) (F z) f' g' in
    let proj0 := \ ((k , _) : T0) → k in
    let proj1 := \ ((k , _) : T1) → k in
    let mapT : T0 → T1 := \ ((k , a) : T0) → (map k , \ t → F (a t)) in
    let a0 := first D0 in
    let a1 : T0 := (h , witness) in
    let b0 := first D1 in
    let b1 := mapT a0 in
    let b2 := mapT a1 in
    let p0 := second D0 a1 in
    let p1 := second D1 b1 in
    let p2 := ap T0 T1 a0 a1 mapT p0 in
    let p3 := second D1 b2 in
    let k := all-paths-equal-is-contr T1 D1 b0 b2 (concat T1 b0 b1 b2 p1 p2) p3 in
    let u := ap T1 U1 b0 b1 proj1 p1 in
    let v := ap T1 U1 b1 b2 proj1 p2 in
    let v' := ap U0 U1 (proj0 a0) (proj0 a1) map (ap T0 U0 a0 a1 proj0 p0) in
    let con := concat U1 (proj1 b0) (proj1 b1) (proj1 b2) u in
    let w := ap T1 U1 b0 b2 proj1 (concat T1 b0 b1 b2 p1 p2) in
    let r := ap T1 U1 b0 b2 proj1 p3 in
    let vp := concat (proj1 b1 = proj1 b2) v
      (ap T0 U1 a0 a1 (\ a → proj1 (mapT a)) p0) v'
      (rev-ap-comp T0 T1 U1 a0 a1 mapT proj1 p0)
      (ap-comp T0 U0 U1 a0 a1 proj0 map p0) in
    triple-concat (proj1 b0 = proj1 b2) (con v') (con v) w r
      (ap (proj1 b1 = proj1 b2) (proj1 b0 = proj1 b2) v' v con
        (rev (proj1 b1 = proj1 b2) v v' vp))
      (rev (proj1 b0 = proj1 b2) w (con v)
        (ap-concat T1 U1 b0 b1 b2 proj1 p1 p2))
      (ap (b0 = b2) (proj1 b0 = proj1 b2)
        (concat T1 b0 b1 b2 p1 p2) p3 (ap T1 U1 b0 b2 proj1) k)

#def ap-hom-composition-comparison-at-left-unit
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( F : A → B)
  ( x y : A)
  ( g : hom A x y)
  : let U0 := hom A x y in
    let U1 := hom B (F x) (F y) in
    let map := ap-hom A B F x y in
    let g' := map g in
    let c := comp-is-segal A seg-A x x y (id-hom A x) g in
    let d := comp-is-segal B seg-B (F x) (F x) (F y) (id-hom B (F x)) g' in
    concat U1 d (map c) g'
      (ap-hom-pullback-cone-composition A B seg-A seg-B F x x y (id-hom A x) g)
      (ap U0 U1 c g map (id-comp-is-segal A seg-A x y g)) =
      id-comp-is-segal B seg-B (F x) (F y) g'
  :=
    ap-hom-comparison-through-composite-witness A B seg-A seg-B F x x y
      (id-hom A x) g g (id-comp-witness A x y g)
```
