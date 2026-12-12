# Pushouts of endpoint joins

[HTT Remark 1.2.8.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=58)
(April 9, 2017, printed p. 40) uses colimit preservation under either
fixed factor to determine the ordered simplicial join. The underlying
functors preserve connected colimits, including pushouts.
[Shared Lean](https://github.com/higher-category-formalization/lean-formalizations/blob/e67de3eba2cdf5ba3017f5a602ab071ed4d8adde/LeanFormalizations/Quasicategories/SimplicialJoinDetermination.lean)
proves the determination statement using those connected presentations.

Here we test one connected shape for the [endpoint model](81c-segal-endpoint-join.rzk.md).
For either fixed factor and each span, the canonical comparison on
homotopy pushouts is an equivalence exactly when the comparisons on
the endpoint data at every interval point are equivalences. We use
function extensionality.

## Pushouts indexed by a type

For a family of spans, the indexing coordinate does not change on
either leg. Separate that coordinate before taking the pushout. This
differs from [flattening](66-flattening-homotopy-pushouts.rzk.md),
which starts with a family over a pushout.

```rzk
#lang rzk-1

#section indexed-pushouts

#variable I : U
#variables A L R : I → U
#variable left : (i : I) → A i → L i
#variable right : (i : I) → A i → R i

#def pushout-at-index uses (I A L R left right)
  ( i : I)
  : U
  := homotopy-pushout (A i) (L i) (R i) (left i) (right i)

#def pushout-of-total-spaces uses (I A L R left right)
  : U
  := homotopy-pushout (total-type I A) (total-type I L) (total-type I R)
      (total-map I A L left) (total-map I A R right)

#def include-indexed-left uses (I A L R left right)
  ( (i , l) : total-type I L)
  : total-type I pushout-at-index
  := (i , pushout-left (A i) (L i) (R i) (left i) (right i) l)

#def include-indexed-right uses (I A L R left right)
  ( (i , r) : total-type I R)
  : total-type I pushout-at-index
  := (i , pushout-right (A i) (L i) (R i) (left i) (right i) r)

#def include-indexed-glue uses (I A L R left right)
  ( (i , a) : total-type I A)
  : include-indexed-left (i , left i a) = include-indexed-right (i , right i a)
  :=
    ap (pushout-at-index i) (total-type I pushout-at-index)
      (pushout-left (A i) (L i) (R i) (left i) (right i) (left i a))
      (pushout-right (A i) (L i) (R i) (left i) (right i) (right i a))
      (\ w → (i , w)) (pushout-glue (A i) (L i) (R i) (left i) (right i) a)

#def separate-pushout-index uses (I A L R left right)
  : pushout-of-total-spaces → total-type I pushout-at-index
  :=
    rec-homotopy-pushout (total-type I A) (total-type I L) (total-type I R)
      (total-map I A L left) (total-map I A R right) (total-type I pushout-at-index)
      include-indexed-left include-indexed-right include-indexed-glue

#def separate-pushout-index-path uses (I A L R left right)
  ( S : U)
  ( k : total-type I pushout-at-index → S)
  ( (i , a) : total-type I A)
  : let X := total-type I A in
    let Y := total-type I L in
    let Z := total-type I R in
    let f := total-map I A L left in
    let g := total-map I A R right in
    ap pushout-of-total-spaces S
      (pushout-left X Y Z f g (f (i , a))) (pushout-right X Y Z f g (g (i , a)))
      (\ w → k (separate-pushout-index w)) (pushout-glue X Y Z f g (i , a))
    =
    ap (pushout-at-index i) S
      (pushout-left (A i) (L i) (R i) (left i) (right i) (left i a))
      (pushout-right (A i) (L i) (R i) (left i) (right i) (right i a))
      (\ w → k (i , w)) (pushout-glue (A i) (L i) (R i) (left i) (right i) a)
  :=
    let X := total-type I A in
    let Y := total-type I L in
    let Z := total-type I R in
    let f := total-map I A L left in
    let g := total-map I A R right in
    let U' := pushout-of-total-spaces in
    let V := total-type I pushout-at-index in
    let m := separate-pushout-index in
    let x := pushout-left X Y Z f g (f (i , a)) in
    let y := pushout-right X Y Z f g (g (i , a)) in
    let p := pushout-glue X Y Z f g (i , a) in
    let u := pushout-left (A i) (L i) (R i) (left i) (right i) (left i a) in
    let v := pushout-right (A i) (L i) (R i) (left i) (right i) (right i a) in
    let q := pushout-glue (A i) (L i) (R i) (left i) (right i) a in
    let j : pushout-at-index i → V := \ w → (i , w) in
    let beta := compute-rec-homotopy-pushout-pushout-glue X Y Z f g V
      include-indexed-left include-indexed-right include-indexed-glue (i , a) in
    let Path : U := k (m x) = k (m y) in
    let a1 := ap U' S x y (\ w → k (m w)) p in
    let a2 := ap V S (m x) (m y) k (ap U' V x y m p) in
    let b1 := ap (pushout-at-index i) S u v (\ w → k (j w)) q in
    let b2 := ap V S (m x) (m y) k (include-indexed-glue (i , a)) in
    concat Path a1 b2 b1
      (concat Path a1 a2 b2 (ap-comp U' V S x y m k p)
        (ap-eq V S (m x) (m y) k (ap U' V x y m p) (include-indexed-glue (i , a)) beta))
      (rev Path b1 b2 (ap-comp (pushout-at-index i) V S u v j k q))

#def equiv-cocones-on-indexed-spans uses (I A L R left right)
  ( S : U)
  : Equiv
      ((i : I) → homotopy-pushout-cocones (A i) (L i) (R i) (left i) (right i) S)
      (homotopy-pushout-cocones (total-type I A) (total-type I L) (total-type I R)
        (total-map I A L left) (total-map I A R right) S)
  :=
    let C : I → U := \ i → homotopy-pushout-cocones (A i) (L i) (R i) (left i) (right i) S in
    let D : U := homotopy-pushout-cocones (total-type I A) (total-type I L) (total-type I R)
      (total-map I A L left) (total-map I A R right) S in
    let gather : ((i : I) → C i) → D := \ c →
      (\ (i , r) → first (c i) r , (\ (i , l) → first (second (c i)) l ,
        \ (i , a) → second (second (c i)) a)) in
    let split : D → (i : I) → C i := \ (g , (f , h)) i →
      (\ r → g (i , r) , (\ l → f (i , l) , \ a → h (i , a))) in
    (gather , ((split , \ _ → refl) , (split , \ _ → refl)))

```

Maps out of the total of the pushouts are indexed families of maps.
Apply [the pushout mapping property](65-pushout-comparison-for-covariant-triangles.rzk.md)
to each one, and gather the resulting cocones. The path calculation
above identifies this equivalence with restriction after precomposition
by the actual separation map.

```rzk
#def is-equiv-separate-pushout-index uses (I A L R left right)
  ( funext : FunExt)
  : is-equiv pushout-of-total-spaces (total-type I pushout-at-index) separate-pushout-index
  :=
    let X := total-type I A in
    let Y := total-type I L in
    let Z := total-type I R in
    let f := total-map I A L left in
    let g := total-map I A R right in
    let U' := pushout-of-total-spaces in
    let V := total-type I pushout-at-index in
    let m := separate-pushout-index in
    is-equiv-from-precomposition-tests U' V m (\ S →
      let C : I → U := \ i → homotopy-pushout-cocones (A i) (L i) (R i) (left i) (right i) S in
      let D := homotopy-pushout-cocones X Y Z f g S in
      let restrict := equiv-restrict-to-pushout-cocone funext X Y Z f g S in
      let families : Equiv (V → S) D :=
        equiv-triple-comp (V → S) ((i : I) → pushout-at-index i → S) ((i : I) → C i) D
          (equiv-dependent-curry I pushout-at-index (\ _ _ → S))
          (equiv-function-equiv-family funext I (\ i → pushout-at-index i → S) C
            (\ i → equiv-restrict-to-pushout-cocone funext (A i) (L i) (R i) (left i) (right i) S))
          (equiv-cocones-on-indexed-spans S) in
      let pre : (V → S) → U' → S := \ k w → k (m w) in
      let agrees : (k : V → S) → first restrict (pre k) = first families k := \ k →
        let Paths : X → U := \ a → k (include-indexed-left (f a)) = k (include-indexed-right (g a)) in
        let p : (a : X) → Paths a := second (second (first restrict (pre k))) in
        let q : (a : X) → Paths a := second (second (first families k)) in
        ap ((a : X) → Paths a) D p q
          (\ h → (\ r → k (include-indexed-right r) , (\ l → k (include-indexed-left l) , h)))
          (eq-htpy funext X Paths p q (separate-pushout-index-path S k)) in
      is-equiv-right-factor (V → S) (U' → S) D pre (first restrict) (second restrict)
        (is-equiv-homotopy (V → S) D (\ k → first restrict (pre k)) (first families)
          agrees (second families)))

```

## Comparing a family of cocones

The map from the pushout of the total spaces to the total apex uses
the image of each given gluing path under fiber inclusion. We prove
that this recursor is equal to the composite of separation and the
total map of the individual recursors.

```rzk
#variable T : I → U
#variable l : (i : I) → L i → T i
#variable r : (i : I) → R i → T i
#variable h : (i : I) → (a : A i) → l i (left i a) = r i (right i a)

#def indexed-pushout-comparison uses (I A L R left right T l r h)
  ( i : I)
  : pushout-at-index i → T i
  := rec-homotopy-pushout (A i) (L i) (R i) (left i) (right i) (T i) (l i) (r i) (h i)

#def indexed-pushout-glue uses (I A L R left right T l r h)
  ( (i , a) : total-type I A)
  : (i , l i (left i a)) =_{total-type I T} (i , r i (right i a))
  := ap (T i) (total-type I T) (l i (left i a)) (r i (right i a)) (\ t → (i , t)) (h i a)

#def total-pushout-comparison uses (I A L R left right T l r h)
  : pushout-of-total-spaces → total-type I T
  :=
    rec-homotopy-pushout (total-type I A) (total-type I L) (total-type I R)
      (total-map I A L left) (total-map I A R right) (total-type I T)
      (total-map I L T l) (total-map I R T r) indexed-pushout-glue

#def total-pushout-comparison-factors uses (I A L R left right T l r h)
  ( funext : FunExt)
  : (\ (w : pushout-of-total-spaces) →
        total-map I pushout-at-index T indexed-pushout-comparison (separate-pushout-index w))
    = total-pushout-comparison
  :=
    let X := total-type I A in
    let Y := total-type I L in
    let Z := total-type I R in
    let f := total-map I A L left in
    let g := total-map I A R right in
    let U' := pushout-of-total-spaces in
    let W := total-type I T in
    let k := total-map I pushout-at-index T indexed-pushout-comparison in
    let m : U' → W := \ w → k (separate-pushout-index w) in
    let b := total-pushout-comparison in
    let ll := total-map I L T l in
    let rr := total-map I R T r in
    let D := homotopy-pushout-cocones X Y Z f g W in
    let e := equiv-restrict-to-pushout-cocone funext X Y Z f g W in
    let Paths : X → U := \ x → ll (f x) = rr (g x) in
    let p : (x : X) → Paths x := second (second (first e m)) in
    let q : (x : X) → Paths x := second (second (first e b)) in
    let same : (x : X) → p x = q x := \ (i , a) →
      let z : X := (i , a) in
      let u := pushout-left (A i) (L i) (R i) (left i) (right i) (left i a) in
      let v := pushout-right (A i) (L i) (R i) (left i) (right i) (right i a) in
      let d := pushout-glue (A i) (L i) (R i) (left i) (right i) a in
      let c := indexed-pushout-comparison i in
      let j : T i → W := \ t → (i , t) in
      let t1 := ap (pushout-at-index i) W u v (\ w → j (c w)) d in
      let t2 := ap (T i) W (c u) (c v) j (ap (pushout-at-index i) (T i) u v c d) in
      let t3 := indexed-pushout-glue z in
      let beta := compute-rec-homotopy-pushout-pushout-glue
        (A i) (L i) (R i) (left i) (right i) (T i) (l i) (r i) (h i) a in
      let beta-total := compute-rec-homotopy-pushout-pushout-glue X Y Z f g W
        ll rr indexed-pushout-glue z in
      concat (Paths z) (p z) t2 (q z)
        (concat (Paths z) (p z) t1 t2
          (separate-pushout-index-path W k z) (ap-comp (pushout-at-index i) (T i) W u v c j d))
        (concat (Paths z) t2 t3 (q z)
          (ap-eq (T i) W (c u) (c v) j (ap (pushout-at-index i) (T i) u v c d) (h i a) beta)
          (rev (Paths z) (q z) t3 beta-total)) in
    let restricted : first e m = first e b :=
      ap ((x : X) → Paths x) D p q (\ paths → (rr , (ll , paths)))
        (eq-htpy funext X Paths p q same) in
    first (first (second (equiv-ap-is-equiv (U' → W) D (first e) (second e) m b))) restricted

#def iff-total-pushout-comparison uses (I A L R left right T l r h)
  ( funext : FunExt)
  : iff (is-equiv pushout-of-total-spaces (total-type I T) total-pushout-comparison)
      ((i : I) → is-equiv (pushout-at-index i) (T i) (indexed-pushout-comparison i))
  :=
    let X := pushout-of-total-spaces in
    let Y := total-type I pushout-at-index in
    let Z := total-type I T in
    let f := separate-pushout-index in
    let g := total-map I pushout-at-index T indexed-pushout-comparison in
    let e := is-equiv-separate-pushout-index funext in
    let c := total-pushout-comparison in
    let m := comp X Y Z g f in
    let p : m = c := total-pushout-comparison-factors funext in
    let fiberwise := is-equiv-total-iff-is-equiv-fiberwise I pushout-at-index T
      indexed-pushout-comparison in
    ( \ hc → second fiberwise (is-equiv-left-factor X Y Z f e g
        (is-equiv-homotopy X Z m c (htpy-eq X (\ _ → Z) m c p) hc))
    , \ hi → is-equiv-homotopy X Z c m
        (htpy-eq X (\ _ → Z) c m (rev (X → Z) m c p))
        (is-equiv-comp X Y Z f e g (first fiberwise hi)))

#end indexed-pushouts

```

## Postcomposition on the two endpoint powers

Take the maps from [module 81d](81d-endpoint-join-units.rzk.md) on a
fixed interval fiber. Apply the original pushout glue pointwise to
the varying function, use function extensionality, and keep the other
coordinate fixed.

```rzk
#def endpoint-join-map-at
  ( X Y X' Y' : U)
  ( f : X → X')
  ( g : Y → Y')
  ( t : realised-interval)
  ( z : endpoint-join-family X Y t)
  : endpoint-join-family X' Y' t
  := second (endpoint-join-map X Y X' Y' f g (t , z))

#section endpoint-join-pushouts

#variable funext : FunExt
#variables A L R : U
#variable left : A → L
#variable right : A → R

#def pushout-glue-on-functions uses (funext A L R left right)
  ( D : U)
  ( u : D → A)
  : (\ (d : D) → pushout-left A L R left right (left (u d)))
    = (\ (d : D) → pushout-right A L R left right (right (u d)))
  :=
    eq-htpy funext D (\ _ → homotopy-pushout A L R left right)
      (\ d → pushout-left A L R left right (left (u d)))
      (\ d → pushout-right A L R left right (right (u d)))
      (\ d → pushout-glue A L R left right (u d))

#variable K : U

#def fixed-left-join-glue-at uses (funext A L R left right K)
  ( t : realised-interval)
  ( (u , v) : endpoint-join-family K A t)
  : let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    endpoint-join-map-at K L K P (identity K) l t (endpoint-join-map-at K A K L (identity K) left t (u , v))
    =
    endpoint-join-map-at K R K P (identity K) r t (endpoint-join-map-at K A K R (identity K) right t (u , v))
  :=
    let D := endpoint-join-right-paths t in
    let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    ap (D → P) (endpoint-join-family K P t)
      (\ d → l (left (v d))) (\ d → r (right (v d))) (\ w → (u , w))
      (pushout-glue-on-functions D v)

#def fixed-left-join-pushout-comparison uses (funext A L R left right K)
  : homotopy-pushout (endpoint-join K A) (endpoint-join K L) (endpoint-join K R)
      (endpoint-join-map K A K L (identity K) left) (endpoint-join-map K A K R (identity K) right)
    → endpoint-join K (homotopy-pushout A L R left right)
  :=
    let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    total-pushout-comparison realised-interval
      (endpoint-join-family K A) (endpoint-join-family K L) (endpoint-join-family K R)
      (endpoint-join-map-at K A K L (identity K) left) (endpoint-join-map-at K A K R (identity K) right)
      (endpoint-join-family K P)
      (endpoint-join-map-at K L K P (identity K) l) (endpoint-join-map-at K R K P (identity K) r)
      fixed-left-join-glue-at

#def iff-fixed-left-join-preserves-pushout uses (funext A L R left right K)
  : let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    let F : U → realised-interval → U := \ X → endpoint-join-family K X in
    let f := endpoint-join-map-at K A K L (identity K) left in
    let g := endpoint-join-map-at K A K R (identity K) right in
    iff
      (is-equiv (homotopy-pushout (endpoint-join K A) (endpoint-join K L) (endpoint-join K R)
        (endpoint-join-map K A K L (identity K) left) (endpoint-join-map K A K R (identity K) right))
        (endpoint-join K P) fixed-left-join-pushout-comparison)
      ((t : realised-interval) →
        is-equiv (homotopy-pushout (F A t) (F L t) (F R t) (f t) (g t)) (F P t)
          (rec-homotopy-pushout (F A t) (F L t) (F R t) (f t) (g t) (F P t)
            (endpoint-join-map-at K L K P (identity K) l t) (endpoint-join-map-at K R K P (identity K) r t)
            (fixed-left-join-glue-at t)))
  :=
    let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    iff-total-pushout-comparison realised-interval
      (endpoint-join-family K A) (endpoint-join-family K L) (endpoint-join-family K R)
      (endpoint-join-map-at K A K L (identity K) left) (endpoint-join-map-at K A K R (identity K) right)
      (endpoint-join-family K P)
      (endpoint-join-map-at K L K P (identity K) l) (endpoint-join-map-at K R K P (identity K) r)
      fixed-left-join-glue-at funext

```

With the right factor fixed the first power varies. We keep the
ordered coordinates throughout.

```rzk
#def fixed-right-join-glue-at uses (funext A L R left right K)
  ( t : realised-interval)
  ( (u , v) : endpoint-join-family A K t)
  : let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    endpoint-join-map-at L K P K l (identity K) t (endpoint-join-map-at A K L K left (identity K) t (u , v))
    =
    endpoint-join-map-at R K P K r (identity K) t (endpoint-join-map-at A K R K right (identity K) t (u , v))
  :=
    let D := endpoint-join-left-paths t in
    let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    ap (D → P) (endpoint-join-family P K t)
      (\ d → l (left (u d))) (\ d → r (right (u d))) (\ w → (w , v))
      (pushout-glue-on-functions D u)

#def fixed-right-join-pushout-comparison uses (funext A L R left right K)
  : homotopy-pushout (endpoint-join A K) (endpoint-join L K) (endpoint-join R K)
      (endpoint-join-map A K L K left (identity K)) (endpoint-join-map A K R K right (identity K))
    → endpoint-join (homotopy-pushout A L R left right) K
  :=
    let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    total-pushout-comparison realised-interval
      (endpoint-join-family A K) (endpoint-join-family L K) (endpoint-join-family R K)
      (endpoint-join-map-at A K L K left (identity K)) (endpoint-join-map-at A K R K right (identity K))
      (endpoint-join-family P K)
      (endpoint-join-map-at L K P K l (identity K)) (endpoint-join-map-at R K P K r (identity K))
      fixed-right-join-glue-at

#def iff-fixed-right-join-preserves-pushout uses (funext A L R left right K)
  : let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    let F : U → realised-interval → U := \ X → endpoint-join-family X K in
    let f := endpoint-join-map-at A K L K left (identity K) in
    let g := endpoint-join-map-at A K R K right (identity K) in
    iff
      (is-equiv (homotopy-pushout (endpoint-join A K) (endpoint-join L K) (endpoint-join R K)
        (endpoint-join-map A K L K left (identity K)) (endpoint-join-map A K R K right (identity K)))
        (endpoint-join P K) fixed-right-join-pushout-comparison)
      ((t : realised-interval) →
        is-equiv (homotopy-pushout (F A t) (F L t) (F R t) (f t) (g t)) (F P t)
          (rec-homotopy-pushout (F A t) (F L t) (F R t) (f t) (g t) (F P t)
            (endpoint-join-map-at L K P K l (identity K) t) (endpoint-join-map-at R K P K r (identity K) t)
            (fixed-right-join-glue-at t)))
  :=
    let P := homotopy-pushout A L R left right in
    let l := pushout-left A L R left right in
    let r := pushout-right A L R left right in
    iff-total-pushout-comparison realised-interval
      (endpoint-join-family A K) (endpoint-join-family L K) (endpoint-join-family R K)
      (endpoint-join-map-at A K L K left (identity K)) (endpoint-join-map-at A K R K right (identity K))
      (endpoint-join-family P K)
      (endpoint-join-map-at L K P K l (identity K)) (endpoint-join-map-at R K P K r (identity K))
      fixed-right-join-glue-at funext

#end endpoint-join-pushouts
```

These equivalences reduce preservation to tests on the endpoint
powers paired with the other coordinate. Proving those tests for
all spans remains open. This does not establish preservation of
arbitrary colimits in an undercategory, determination by augmented
standard simplices, or transport to the simplicial model under
[HCF #31](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/31).
