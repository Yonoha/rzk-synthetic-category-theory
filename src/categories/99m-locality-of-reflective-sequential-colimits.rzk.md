# Locality of the reflective sequential colimit

Interleaving compares the realised colimit of the projected reflective
sequence with the colimit of a sequence in the image of the fully
faithful right adjoint.

## Comparing the two interleaved colimits

Suppose \(A_n\to C_n\to A_{n+1}\) are successive factorisations.
The two sequences use the two ways of composing consecutive
arrows. Their realised cocones are equivalent by interleaving
the compatible Hom towers. In a Rezk type this gives a path
between their colimit apices.

```rzk
#lang rzk-1

#def equiv-compatible-tower-values-from-transition-homotopy
  ( funext : FunExt)
  ( D : sequence-index → U)
  ( r r' : (n : sequence-index) → D (sequence-next n) → D n)
  ( compare : (n : sequence-index) → (x : D (sequence-next n)) → r n x = r' n x)
  : Equiv (compatible-tower-values D r) (compatible-tower-values D r')
  :=
    total-equiv-family-of-equiv ((n : sequence-index) → D n)
      (\ f → (n : sequence-index) → f n = r n (f (sequence-next n)))
      (\ f → (n : sequence-index) → f n = r' n (f (sequence-next n)))
      (\ f → equiv-function-equiv-family funext sequence-index
        (\ n → f n = r n (f (sequence-next n)))
        (\ n → f n = r' n (f (sequence-next n)))
        (\ n → equiv-postconcat (D n) (f n) (r n (f (sequence-next n)))
          (r' n (f (sequence-next n))) (compare n (f (sequence-next n)))))

#def equiv-realised-interleaved-sequence-cocones
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( X Y : sequence-index → B)
  ( i : (n : sequence-index) → hom B (X n) (Y n))
  ( j : (n : sequence-index) → hom B (Y n) (X (sequence-next n)))
  ( x : (n : sequence-index) → hom B (X n) (X (sequence-next n)))
  ( y : (n : sequence-index) → hom B (Y n) (Y (sequence-next n)))
  ( factor-x : (n : sequence-index) → x n =
    comp-is-segal B seg-B (X n) (Y n) (X (sequence-next n)) (i n) (j n))
  ( factor-y : (n : sequence-index) → y n =
    comp-is-segal B seg-B (Y n) (X (sequence-next n)) (Y (sequence-next n)) (j n) (i (sequence-next n)))
  ( b : B)
  : Equiv
      (family-cocone realised-walking-sequence B (realised-sequence-diagram B X x) b)
      (family-cocone realised-walking-sequence B (realised-sequence-diagram B Y y) b)
  :=
    let I := realised-walking-sequence in
    let U-X : sequence-index → U := \ n → hom B (X n) b in
    let U-Y : sequence-index → U := \ n → hom B (Y n) b in
    let r-X := \ (n : sequence-index) → precomp-is-segal B seg-B (X n) (X (sequence-next n)) (x n) b in
    let r-Y := \ (n : sequence-index) → precomp-is-segal B seg-B (Y n) (Y (sequence-next n)) (y n) b in
    let k := \ (n : sequence-index) → precomp-is-segal B seg-B (X n) (Y n) (i n) b in
    let l := \ (n : sequence-index) → precomp-is-segal B seg-B (Y n) (X (sequence-next n)) (j n) b in
    let a := interleaved-transition-A U-X U-Y k l in
    let c := interleaved-transition-C U-X U-Y k l in
    let adjust-X :=
      equiv-compatible-tower-values-from-transition-homotopy funext U-X r-X a
        (\ n q →
          let m := sequence-next n in
          let ij := comp-is-segal B seg-B (X n) (Y n) (X m) (i n) (j n) in
          let post := postcomp-is-segal B seg-B (X m) b q (X n) in
          concat (U-X n) (r-X n q) (post ij) (a n q)
            (ap (hom B (X n) (X m)) (U-X n) (x n) ij post (factor-x n))
            (associative-is-segal extext B seg-B (X n) (Y n) (X m) b (i n) (j n) q)) in
    let adjust-Y :=
      equiv-compatible-tower-values-from-transition-homotopy funext U-Y r-Y c
        (\ n q →
          let m := sequence-next n in
          let ji := comp-is-segal B seg-B (Y n) (X m) (Y m) (j n) (i m) in
          let post := postcomp-is-segal B seg-B (Y m) b q (Y n) in
          concat (U-Y n) (r-Y n q) (post ji) (c n q)
            (ap (hom B (Y n) (Y m)) (U-Y n) (y n) ji post (factor-y n))
            (associative-is-segal extext B seg-B (Y n) (X m) (Y m) b (j n) (i m) q)) in
    let S := family-cocone I B (realised-sequence-diagram B X x) b in
    let T := family-cocone I B (realised-sequence-diagram B Y y) b in
    let X-data := compatible-tower-values U-X a in
    let Y-data := compatible-tower-values U-Y c in
    let e-X := equiv-comp S (compatible-tower-values U-X r-X) X-data
      (equiv-realised-sequence-cocone-and-hom-tower funext extext B seg-B X x b) adjust-X in
    let e-Y := equiv-comp T (compatible-tower-values U-Y r-Y) Y-data
      (equiv-realised-sequence-cocone-and-hom-tower funext extext B seg-B Y y b) adjust-Y in
    equiv-triple-comp S X-data Y-data T e-X
      (equiv-compatible-values-of-interleaved-towers U-X U-Y k l funext)
      (inv-equiv T Y-data e-Y)

#def realised-interleaved-sequential-colimits-have-equal-apices
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( rezk-B : is-rezk B)
  ( X Y : sequence-index → B)
  ( i : (n : sequence-index) → hom B (X n) (Y n))
  ( j : (n : sequence-index) → hom B (Y n) (X (sequence-next n)))
  ( x : (n : sequence-index) → hom B (X n) (X (sequence-next n)))
  ( y : (n : sequence-index) → hom B (Y n) (Y (sequence-next n)))
  ( factor-x : (n : sequence-index) → x n =
    comp-is-segal B (first rezk-B) (X n) (Y n) (X (sequence-next n)) (i n) (j n))
  ( factor-y : (n : sequence-index) → y n =
    comp-is-segal B (first rezk-B) (Y n) (X (sequence-next n)) (Y (sequence-next n)) (j n) (i (sequence-next n)))
  ( c-X : colimit realised-walking-sequence B (realised-sequence-diagram B X x))
  ( c-Y : colimit realised-walking-sequence B (realised-sequence-diagram B Y y))
  : first (first c-X) = first (first c-Y)
  :=
    let I := realised-walking-sequence in
    let X-diag := realised-sequence-diagram B X x in
    let Y-diag := realised-sequence-diagram B Y y in
    let seg-B := first rezk-B in
    let q := first (first c-Y) in
    let rep-Y := second (representing-element-family-cocone-colimit funext I B seg-B Y-diag c-Y) in
    let compare := equiv-realised-interleaved-sequence-cocones funext extext B seg-B X Y i j x y factor-x factor-y in
    let rep-X : representing-element-family-cocone I B X-diag :=
      (q , \ b → equiv-comp (hom B q b) (family-cocone I B Y-diag b) (family-cocone I B X-diag b)
        (rep-Y b) (inv-equiv (family-cocone I B X-diag b) (family-cocone I B Y-diag b) (compare b))) in
    let c := colimit-representing-element-family-cocone extext I B seg-B X-diag rep-X in
    let C := cocone I B X-diag in
    let seg-C := is-segal-cocone-is-segal funext extext I B seg-B X-diag in
    let iso := iso-colimit-is-segal funext extext I B seg-B X-diag c-X c in
    let v := ap-hom C B (\ k → first k) (first c-X) (first c) (first iso) in
    eq-iso-is-rezk B rezk-B (first (first c-X)) q
      (v , ap-hom-is-iso-arrow C B seg-C seg-B (\ k → first k) (first c-X) (first c) (first iso) (second iso))
```


## Mapping a realised sequence

Applying a map to a realised sequence agrees with realising
the pointwise image sequence. The comparison uses the
computation on both attaching paths, so it also transports
the colimit together with its apex.

```rzk
#def realised-sequence-diagram-glue-images
  ( C : U)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( n : sequence-index)
  : let J := realised-walking-sequence in
    let D := realised-sequence-diagram C S u in
    product
      (ap J C (realised-sequence-stage n) (realised-sequence-interval n 0₂) D
        (sequence-endpoint-path (n , sequence-edge-start)) =_{S n = S n} refl)
      (ap J C (realised-sequence-stage (sequence-next n)) (realised-sequence-interval n 1₂) D
        (sequence-endpoint-path (n , sequence-edge-end)) =_{S (sequence-next n) = S (sequence-next n)} refl)
  :=
    let E := sequence-edge-endpoints in
    let eval := rec-dependent-shape-total 2 Δ¹ (\ _ → sequence-index) C (\ t k → u k t) in
    let agree : (e : E) → S (sequence-endpoint-stage e) = eval (sequence-endpoint-on-interval e) :=
      \ (k , e) → ind-sequence-endpoint
        (\ d → S (sequence-endpoint-stage (k , d)) = eval (sequence-endpoint-on-interval (k , d))) refl refl e in
    let beta := compute-rec-homotopy-pushout-pushout-glue E sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval C S eval agree in
    (beta (n , sequence-edge-start) , beta (n , sequence-edge-end))

#def realised-sequence-diagram-commutes-with-map
  ( funext : FunExt)
  ( X Y : U)
  ( f : X → Y)
  ( S : sequence-index → X)
  ( u : (n : sequence-index) → hom X (S n) (S (sequence-next n)))
  : (\ z → f (realised-sequence-diagram X S u z)) =_{realised-walking-sequence → Y}
    realised-sequence-diagram Y (\ n → f (S n)) (\ n t → f (u n t))
  :=
    let J := realised-walking-sequence in
    let E := sequence-edge-endpoints in
    let R := sequence-intervals in
    let Diagram := realised-sequence-diagram X S u in
    let T : sequence-index → Y := \ n → f (S n) in
    let v : (n : sequence-index) → hom Y (T n) (T (sequence-next n)) := \ n t → f (u n t) in
    let U' := realised-sequence-diagram Y T v in
    let left-map : J → Y := \ z → f (Diagram z) in
    let P : J → U := \ z → left-map z = U' z in
    let right := pushout-right E sequence-index R sequence-endpoint-stage sequence-endpoint-on-interval in
    let right-compare : (r : R) → P (right r) :=
      ind-dependent-shape-total 2 Δ¹ (\ _ → sequence-index) (\ r → P (right r)) (\ _ _ → refl) in
    let at-start : (n : sequence-index) →
      transport-for-path-constructor J P (realised-sequence-stage n) (realised-sequence-interval n 0₂)
        (sequence-endpoint-path (n , sequence-edge-start)) refl = refl :=
      \ n →
        let z := realised-sequence-stage n in
        let w := realised-sequence-interval n 0₂ in
        let p := sequence-endpoint-path (n , sequence-edge-start) in
        let b := f (S n) in
        let K := b = b in
        let wp := ap J Y z w left-map p in
        let vp := ap J Y z w U' p in
        let fp := ap J X z w Diagram p in
        let source-beta := first (realised-sequence-diagram-glue-images X S u n) in
        let target-beta := first (realised-sequence-diagram-glue-images Y T v n) in
        let from-ap := concat K wp (ap X Y (S n) (S n) f fp) refl
          (ap-comp J X Y z w Diagram f p)
          (ap (S n = S n) K fp refl (\ e → ap X Y (S n) (S n) f e) source-beta) in
        pathover-of-pointwise-equality J Y left-map U' z w p refl refl
          (zig-zag-concat K (concat Y b b b wp refl) refl (concat Y b b b refl vp)
            (ap K K wp refl (\ e → concat Y b b b e refl) from-ap)
            (ap K K vp refl (\ e → concat Y b b b refl e) target-beta)) in
    let at-end : (n : sequence-index) →
      transport-for-path-constructor J P (realised-sequence-stage (sequence-next n)) (realised-sequence-interval n 1₂)
        (sequence-endpoint-path (n , sequence-edge-end)) refl = refl :=
      \ n →
        let z := realised-sequence-stage (sequence-next n) in
        let w := realised-sequence-interval n 1₂ in
        let p := sequence-endpoint-path (n , sequence-edge-end) in
        let b := f (S (sequence-next n)) in
        let K := b = b in
        let wp := ap J Y z w left-map p in
        let vp := ap J Y z w U' p in
        let fp := ap J X z w Diagram p in
        let source-beta := second (realised-sequence-diagram-glue-images X S u n) in
        let target-beta := second (realised-sequence-diagram-glue-images Y T v n) in
        let from-ap := concat K wp (ap X Y (S (sequence-next n)) (S (sequence-next n)) f fp) refl
          (ap-comp J X Y z w Diagram f p)
          (ap (S (sequence-next n) = S (sequence-next n)) K fp refl (\ e → ap X Y (S (sequence-next n)) (S (sequence-next n)) f e) source-beta) in
        pathover-of-pointwise-equality J Y left-map U' z w p refl refl
          (zig-zag-concat K (concat Y b b b wp refl) refl (concat Y b b b refl vp)
            (ap K K wp refl (\ e → concat Y b b b e refl) from-ap)
            (ap K K vp refl (\ e → concat Y b b b refl e) target-beta)) in
    let agree : (e : E) →
      transport-for-path-constructor J P (realised-sequence-stage (sequence-endpoint-stage e))
        (right (sequence-endpoint-on-interval e)) (sequence-endpoint-path e) refl =
      right-compare (sequence-endpoint-on-interval e) :=
      \ (n , e) → ind-sequence-endpoint
        (\ t → transport-for-path-constructor J P (realised-sequence-stage (sequence-endpoint-stage (n , t)))
          (right (sequence-endpoint-on-interval (n , t))) (sequence-endpoint-path (n , t)) refl =
          right-compare (sequence-endpoint-on-interval (n , t))) (at-start n) (at-end n) e in
    eq-htpy funext J (\ _ → Y) left-map U'
      (ind-homotopy-pushout E sequence-index R sequence-endpoint-stage sequence-endpoint-on-interval P
        (\ _ → refl) right-compare agree)

#def transfer-colimit-along-diagram-path
  ( I C : U)
  ( F H : I → C)
  ( p : F = H)
  ( c : colimit I C F)
  : Σ (d : colimit I C H) , first (first d) = first (first c)
  :=
    ind-path (I → C) F (\ K _ → Σ (d : colimit I C K) , first (first d) = first (first c))
      (c , refl) H p

#def map-realised-sequence-colimit
  ( funext : FunExt)
  ( X Y : U)
  ( f : X → Y)
  ( preserves : preserves-colimits-of-shape realised-walking-sequence X Y f)
  ( S : sequence-index → X)
  ( u : (n : sequence-index) → hom X (S n) (S (sequence-next n)))
  ( c : colimit realised-walking-sequence X (realised-sequence-diagram X S u))
  : Σ (d : colimit realised-walking-sequence Y (realised-sequence-diagram Y (\ n → f (S n)) (\ n t → f (u n t)))),
    first (first d) = f (first (first c))
  :=
    let I := realised-walking-sequence in
    let D := realised-sequence-diagram X S u in
    transfer-colimit-along-diagram-path I Y (\ z → f (D z))
      (realised-sequence-diagram Y (\ n → f (S n)) (\ n t → f (u n t)))
      (realised-sequence-diagram-commutes-with-map funext X Y f S u)
      (postcompose-colimit-with-preserving-map I X Y f preserves D c)
```


## Locality of the colimit apex

The image under \(R\) of the reflected sequence interleaves
with the image under \(V\) of a sequence in the reflective
category. Full faithfulness gives the arrows of that sequence.
When \(R\) and \(V\) preserve these sequential colimits, the
interleaving identifies their apices. This proves locality of
the colimit apex in
[Sattler–Wärn, Corollary 3.5](https://arxiv.org/pdf/2603.28688#page=11).

```rzk
#def realised-reflective-sequential-colimit-apex-is-local
  ( funext : FunExt)
  ( extext : ExtExt)
  ( D X Y : U)
  ( rezk-D : is-rezk D)
  ( seg-X : is-segal X)
  ( F : D → X)
  ( R : X → D)
  ( G : D → Y)
  ( V : Y → D)
  ( adj-F : is-transposing-adj D X F R)
  ( adj-G : is-transposing-adj D Y G V)
  ( colims-Y : (S : realised-walking-sequence → Y) → colimit realised-walking-sequence Y S)
  ( preserves-R : preserves-colimits-of-shape realised-walking-sequence X D R)
  ( preserves-V : preserves-colimits-of-shape realised-walking-sequence Y D V)
  ( full : (a b : Y) → is-equiv (hom Y a b) (hom D (V a) (V b)) (ap-hom Y D V a b))
  ( choose-step : (x : X) → colimit realised-reflective-span X
    (reflective-step-span D X Y F R G V adj-F adj-G x))
  ( initial : X)
  ( c : colimit realised-walking-sequence X (realised-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial))
  : Σ (y : Y) , R (first (first c)) = V y
  :=
    let I := realised-walking-sequence in
    let seg-D := first rezk-D in
    let S := cartesian-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial in
    let s := cartesian-reflective-sequence-arrow D X Y F R G V adj-F adj-G choose-step initial in
    let A : sequence-index → D := \ n → R (S n) in
    let T : sequence-index → Y := \ n → G (A n) in
    let B : sequence-index → D := \ n → V (T n) in
    let a : (n : sequence-index) → hom D (A n) (A (sequence-next n)) := \ n t → R (s n t) in
    let i : (n : sequence-index) → hom D (A n) (B n) := \ n → transposing-unit-component D Y G V adj-G (A n) in
    let j : (n : sequence-index) → hom D (B n) (A (sequence-next n)) :=
      \ n → realised-reflective-step-right-adjoint-factor D X Y F R G V adj-F adj-G (S n) (choose-step (S n)) in
    let a-factor : (n : sequence-index) → a n =
      comp-is-segal D seg-D (A n) (B n) (A (sequence-next n)) (i n) (j n) :=
      \ n → rev (hom D (A n) (A (sequence-next n)))
        (comp-is-segal D seg-D (A n) (B n) (A (sequence-next n)) (i n) (j n)) (a n)
        (realised-reflective-step-factors-after-right-adjoint D X Y funext seg-D seg-X
          F R G V adj-F adj-G (S n) (choose-step (S n))) in
    let b : (n : sequence-index) → hom D (B n) (B (sequence-next n)) :=
      \ n → comp-is-segal D seg-D (B n) (A (sequence-next n)) (B (sequence-next n)) (j n) (i (sequence-next n)) in
    let edge-equiv : (n : sequence-index) → Equiv (hom Y (T n) (T (sequence-next n))) (hom D (B n) (B (sequence-next n))) :=
      \ n → (ap-hom Y D V (T n) (T (sequence-next n)) , full (T n) (T (sequence-next n))) in
    let t : (n : sequence-index) → hom Y (T n) (T (sequence-next n)) :=
      \ n → first (inv-equiv (hom Y (T n) (T (sequence-next n))) (hom D (B n) (B (sequence-next n))) (edge-equiv n)) (b n) in
    let v : (n : sequence-index) → hom D (B n) (B (sequence-next n)) := \ n r → V (t n r) in
    let v-path : v = b :=
      eq-htpy funext sequence-index (\ n → hom D (B n) (B (sequence-next n))) v b
        (\ n → inv-equiv-cancel' (hom Y (T n) (T (sequence-next n))) (hom D (B n) (B (sequence-next n)))
          (edge-equiv n) (b n)) in
    let c-T := colims-Y (realised-sequence-diagram Y T t) in
    let (c-R , at-R) := map-realised-sequence-colimit funext X D R preserves-R S s c in
    let (c-V , at-V) := map-realised-sequence-colimit funext Y D V preserves-V T t c-T in
    let edge-path := ap ((n : sequence-index) → hom D (B n) (B (sequence-next n))) (I → D)
      v b (realised-sequence-diagram D B) v-path in
    let (c-B , at-B) := transfer-colimit-along-diagram-path I D
      (realised-sequence-diagram D B v) (realised-sequence-diagram D B b) edge-path c-V in
    let equal-apices := realised-interleaved-sequential-colimits-have-equal-apices
      funext extext D rezk-D A B i j a b a-factor (\ _ → refl) c-R c-B in
    let q := first (first c-T) in
    (q , triple-concat D (R (first (first c))) (first (first c-R)) (first (first c-B)) (V q)
      (rev D (first (first c-R)) (R (first (first c))) at-R)
      equal-apices
      (concat D (first (first c-B)) (first (first c-V)) (V q) at-B at-V))
```

```rzk
#def realised-reflective-sequential-colimit-has-reflection-property
  ( funext : FunExt)
  ( extext : ExtExt)
  ( D X Y : U)
  ( rezk-D : is-rezk D)
  ( seg-X : is-segal X)
  ( seg-Y : is-segal Y)
  ( F : D → X)
  ( R : X → D)
  ( G : D → Y)
  ( V : Y → D)
  ( adj-F : is-transposing-adj D X F R)
  ( adj-G : is-transposing-adj D Y G V)
  ( colims-Y : (S : realised-walking-sequence → Y) → colimit realised-walking-sequence Y S)
  ( preserves-R : preserves-colimits-of-shape realised-walking-sequence X D R)
  ( preserves-V : preserves-colimits-of-shape realised-walking-sequence Y D V)
  ( full : (a b : Y) → is-equiv (hom Y a b) (hom D (V a) (V b)) (ap-hom Y D V a b))
  ( choose-step : (x : X) → colimit realised-reflective-span X
    (reflective-step-span D X Y F R G V adj-F adj-G x))
  ( initial : X)
  ( c : colimit realised-walking-sequence X (realised-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial))
  : let q := first (first c) in
    product (Σ (y : Y) , R q = V y)
      ((b : X) → (y : Y) → (R b = V y) →
        is-equiv (hom X q b) (hom X initial b)
          (precomp-is-segal X seg-X initial q
            (\ t → second (first c) t (realised-sequence-stage sequence-zero)) b))
  :=
    (realised-reflective-sequential-colimit-apex-is-local funext extext D X Y rezk-D seg-X
      F R G V adj-F adj-G colims-Y preserves-R preserves-V full choose-step initial c ,
      \ b y local-b → realised-reflective-sequential-colimit-local-universal D X Y funext extext
        (first rezk-D) seg-X seg-Y F R G V adj-F adj-G choose-step initial c b y local-b (\ a → full (G a) y))
```
