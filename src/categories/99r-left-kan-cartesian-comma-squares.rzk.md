# Cartesian comma squares for pointwise left Kan extension

A pullback of families over a map of indices gives a pullback on
total types. Keeping the actual gap map makes this applicable to
comma types for left Kan extensions. For the square of comma types
in Artin gluing, its bottom right corner is discrete when the lower
index category is discrete and its coefficient family is a right
family. The discrete reflections of the comma types then preserve
the pullback, as in
[Sattler–Wärn, Lemma 5.3(1)](https://arxiv.org/pdf/2603.28688#page=18).

```rzk
#lang rzk-1

#section pullback-of-family-maps-on-totals

#variables I J : U
#variable v : I → J
#variables D M : J → U
#variables K H : I → U
#variable q : (j : J) → M j → D j
#variable r : (i : I) → K i → D (v i)
#variable b : (i : I) → H i → M (v i)
#variable k : (i : I) → H i → K i
#variable square : (i : I) → (h : H i) → q (v i) (b i h) = r i (k i h)

#def total-map-along-family-reindexing
  uses (I J v)
  ( S : I → U)
  ( T : J → U)
  ( f : (i : I) → S i → T (v i))
  : total-type I S → total-type J T
  := \ (i , s) → (v i , f i s)

#def pullback-of-families-total-square
  uses (I J v D M K H q r b k square)
  ( (i , h) : total-type I H)
  : (v i , q (v i) (b i h)) =_{total-type J D} (v i , r i (k i h))
  :=
    ap (D (v i)) (total-type J D) (q (v i) (b i h)) (r i (k i h)) (\ d → (v i , d)) (square i h)

#def is-equiv-gap-of-total-square-from-pointwise-pullbacks
  uses (I J v D M K H q r b k square)
  ( pointwise : (i : I) → is-equiv (H i)
      (relative-product (D (v i)) (M (v i)) (q (v i)) (K i) (r i))
      (gap-map-comm-square (D (v i)) (M (v i)) (q (v i)) (K i) (r i) (H i) (b i) (k i) (square i)))
  :
    let D0 := total-type J D in
    let M0 := total-type J M in
    let K0 := total-type I K in
    let H0 := total-type I H in
    let q0 := total-map J M D q in
    let r0 := total-map-along-family-reindexing K D r in
    is-equiv H0 (relative-product D0 M0 q0 K0 r0)
      (gap-map-comm-square D0 M0 q0 K0 r0 H0 (total-map-along-family-reindexing H M b)
        (total-map I H K k) pullback-of-families-total-square)
  :=
    let D0 := total-type J D in
    let M0 := total-type J M in
    let K0 := total-type I K in
    let H0 := total-type I H in
    let q0 := total-map J M D q in
    let r0 := total-map-along-family-reindexing K D r in
    let b0 := total-map-along-family-reindexing H M b in
    let k0 := total-map I H K k in
    let Q := relative-product D0 M0 q0 K0 r0 in
    let F : D0 → U := \ (j , d) → fib (M j) (D j) (q j) d in
    let V := total-type D0 F in
    let middle := total-type J (\ j → Σ (m : M j) , Σ (d : D j) , q j m = d) in
    let insert : M0 → middle := \ (j , m) → (j , (m , (q j m , refl))) in
    let insert-is-equiv : is-equiv M0 middle insert :=
      is-equiv-total-is-equiv-fiberwise J M (\ j → Σ (m : M j) , Σ (d : D j) , q j m = d)
        (\ j m → (m , (q j m , refl)))
        (\ j → second (inv-equiv (Σ (m : M j) , Σ (d : D j) , q j m = d) (M j)
          (equiv-total-type-is-contr-fiber (M j) (\ m → Σ (d : D j) , q j m = d)
            (\ m → is-contr-based-paths (D j) (q j m))))) in
    let reorder : middle → V := \ (j , (m , (d , p))) → ((j , d) , (m , p)) in
    let reorder-back : V → middle := \ ((j , d) , (m , p)) → (j , (m , (d , p))) in
    let e-M : Equiv M0 V := equiv-comp M0 middle V (insert , insert-is-equiv)
      (reorder , ((reorder-back , \ _ → refl) , (reorder-back , \ _ → refl))) in
    let N := total-type K0 (\ s → F (r0 s)) in
    let take-m : N → M0 := \ ((i , _) , (m , _)) → (v i , m) in
    let compatible : (s : N) → first e-M (take-m s) = (r0 (first s) , second s) :=
      \ ((i , y) , (m , p)) →
        ind-path (D (v i)) (q (v i) m)
          (\ d h → first e-M (v i , m) =_{V} ((v i , d) , (m , h)))
          refl (r i y) p in
    let s-N := gap-map-comm-square D0 M0 q0 K0 r0 N take-m (\ s → first s)
      (\ s → ap V D0 (first e-M (take-m s)) (r0 (first s) , second s) (\ h → first h) (compatible s)) in
    let is-equiv-s-N := is-equiv-gap-from-pullback-family-and-equivalent-total D0 K0 M0 F r0 e-M take-m compatible in
    let P : I → U := \ i → relative-product (D (v i)) (M (v i)) (q (v i)) (K i) (r i) in
    let S := total-type I P in
    let to-S : H0 → S := \ (i , h) →
      (i , gap-map-comm-square (D (v i)) (M (v i)) (q (v i)) (K i) (r i) (H i) (b i) (k i) (square i) h) in
    let to-S-is-equiv := is-equiv-total-is-equiv-fiberwise I H P
      (\ i → gap-map-comm-square (D (v i)) (M (v i)) (q (v i)) (K i) (r i) (H i) (b i) (k i) (square i))
      pointwise in
    let s : S → N := \ (i , ((m , y) , p)) → ((i , y) , (m , p)) in
    let s-inv : N → S := \ ((i , y) , (m , p)) → (i , ((m , y) , p)) in
    let s-is-equiv : is-equiv S N s := ((s-inv , \ _ → refl) , (s-inv , \ _ → refl)) in
    let gap := gap-map-comm-square D0 M0 q0 K0 r0 H0 b0 k0 pullback-of-families-total-square in
    let agree : (z : H0) → gap z = s-N (s (to-S z)) :=
      \ (i , h) →
        let m := b i h in
        let y := k i h in
        let path := square i h in
        let path-agreement := ind-path (D (v i)) (q (v i) m)
          (\ d p →
            ap (D (v i)) D0 (q (v i) m) d (\ t → (v i , t)) p =
            ap V D0 (first e-M (v i , m)) ((v i , d) , (m , p)) (\ z → first z)
              (ind-path (D (v i)) (q (v i) m)
                (\ d' h' → first e-M (v i , m) =_{V} ((v i , d') , (m , h')))
                refl d p))
          refl (r i y) path in
        ap ((v i , q (v i) m) =_{D0} (v i , r i y)) Q
            (pullback-of-families-total-square (i , h))
            (second (s-N (s (to-S (i , h)))))
            (\ p → (((v i , m) , (i , y)) , p)) path-agreement in
    is-equiv-homotopy H0 Q gap (\ h → s-N (s (to-S h))) agree
      (is-equiv-triple-comp H0 S N Q to-S to-S-is-equiv s s-is-equiv s-N is-equiv-s-N)

#end pullback-of-family-maps-on-totals
```

## Chosen pointwise reflections and their comparison

The lower and right maps on the reflected diagram may be any
extensions of the original maps to the discrete lower right corner.
The comparison with the pullback commutes with the units using
these specified homotopies.

```rzk
#def equiv-between-cospans-at-reflection-units
  ( D M K M' K' : U)
  ( q : M → D)
  ( r : K → D)
  ( mu : M → M')
  ( nu : K → K')
  ( q' : M' → D)
  ( r' : K' → D)
  ( agree-q : (m : M) → q' (mu m) = q m)
  ( agree-r : (k : K) → r k = r' (nu k))
  : Equiv (relative-product D M q K r) (relative-product D M (\ m → q' (mu m)) K (\ k → r' (nu k)))
  :=
    equiv-relative-product-of-equivalent-cospans D M K D M K q r (\ m → q' (mu m)) (\ k → r' (nu k))
      (equiv-identity D) (equiv-identity M) (equiv-identity K) agree-q agree-r

#def equiv-reflected-pullback-with-specified-extensions
  ( funext : FunExt)
  ( extext : ExtExt)
  ( D M K H M' K' H' : U)
  ( disc-D : is-discrete D)
  ( q : M → D)
  ( r : K → D)
  ( mu : M → M')
  ( nu : K → K')
  ( eta : H → H')
  ( reflect-M : is-discrete-reflection M M' mu)
  ( reflect-K : is-discrete-reflection K K' nu)
  ( reflect-H : is-discrete-reflection H H' eta)
  ( q' : M' → D)
  ( r' : K' → D)
  ( agree-q : (m : M) → q' (mu m) = q m)
  ( agree-r : (k : K) → r k = r' (nu k))
  ( gap : Equiv H (relative-product D M q K r))
  :
    let e := equiv-between-cospans-at-reflection-units D M K M' K' q r mu nu q' r' agree-q agree-r in
    Σ (compare : Equiv H' (relative-product D M' q' K' r')) ,
      (h : H) →
        let ((m , k) , p) := first e (first gap h) in
        first compare (eta h) = ((mu m , nu k) , p)
  :=
    let X := relative-product D M q K r in
    let X' := relative-product D M (\ m → q' (mu m)) K (\ k → r' (nu k)) in
    let e := equiv-between-cospans-at-reflection-units D M K M' K' q r mu nu q' r' agree-q agree-r in
    equiv-canonical-reflection-of-pullback-over-discrete-base funext extext M K M' K' D H H' disc-D
      mu nu eta reflect-M reflect-K reflect-H q' r' (equiv-comp H X X' gap e)
```

## Comma types of right families

For a coefficient family on the source of a functor, the usual
comma type on its total type is the total of the coefficients over
the unweighted comma type. This presentation puts the action on
coefficients inside the fibers and the action on mapping types
into the map between the unweighted comma types.

```rzk
#def equiv-comma-under-total-and-comma-of-family
  ( C B : U)
  ( k : C → B)
  ( a : B)
  ( F : C → U)
  : Equiv
      (comma-under (total-type C F) B (\ (c , _) → k c) a)
      (total-type (comma-under C B k a) (\ (c , _) → F c))
  :=
    ( (\ ((c , x) , h) → ((c , h) , x))
    , (((\ ((c , h) , x) → ((c , x) , h)) , \ _ → refl)
      , ((\ ((c , h) , x) → ((c , x) , h)) , \ _ → refl)))

#section pointwise-left-kan-pullback

#variable funext : FunExt
#variable extext : ExtExt
#variables B C : U
#variable P : B → U
#variable seg-B : is-segal B
#variable j : C → B
#variable a : B
#variable x : P a

#def pointwise-kan-lower-index uses (B C j a)
  : U
  := comma-under C B j a

#def pointwise-kan-upper-index uses (B C P j a x)
  : U
  :=
    comma-under (total-type C (\ c → P (j c))) (total-type B P)
      (\ (c , y) → (j c , y)) (a , x)

#def pointwise-kan-index-map uses (B C P j a x)
  : pointwise-kan-upper-index → pointwise-kan-lower-index
  := \ ((c , _) , f) → (c , \ t → first (f t))

#variables D M : C → U
#variables K H : total-type C (\ c → P (j c)) → U
#variable q : (c : C) → M c → D c
#variable r : (u : total-type C (\ c → P (j c))) → K u → D (first u)
#variable b : (u : total-type C (\ c → P (j c))) → H u → M (first u)
#variable k : (u : total-type C (\ c → P (j c))) → H u → K u
#variable sq : (u : total-type C (\ c → P (j c))) → (h : H u) → q (first u) (b u h) = r u (k u h)

#def pointwise-left-kan-lower-comma
  uses (B C j a)
  ( F : C → U)
  : U
  := total-type pointwise-kan-lower-index (\ (c , _) → F c)

#def pointwise-left-kan-upper-comma
  uses (B C P j a x)
  ( F : total-type C (\ c → P (j c)) → U)
  : U
  := total-type pointwise-kan-upper-index (\ (u , _) → F u)

#def pointwise-left-kan-comma-gap
  uses (B C P j a x D M K H q r b k sq)
  : pointwise-left-kan-upper-comma H →
    relative-product (pointwise-left-kan-lower-comma D) (pointwise-left-kan-lower-comma M)
      (\ ((c , f) , m) → ((c , f) , q c m))
      (pointwise-left-kan-upper-comma K) (\ ((u , f) , y) → (pointwise-kan-index-map (u , f) , r u y))
  :=
    let I := pointwise-kan-upper-index in
    let J := pointwise-kan-lower-index in
    let v := pointwise-kan-index-map in
    let D0 := pointwise-left-kan-lower-comma D in
    let M0 := pointwise-left-kan-lower-comma M in
    let K0 := pointwise-left-kan-upper-comma K in
    let H0 := pointwise-left-kan-upper-comma H in
    gap-map-comm-square D0 M0 (\ ((c , f) , m) → ((c , f) , q c m))
      K0 (\ ((u , f) , y) → (v (u , f) , r u y)) H0
      (\ ((u , f) , h) → (v (u , f) , b u h)) (\ ((u , f) , h) → ((u , f) , k u h))
      (pullback-of-families-total-square I J v (\ (c , _) → D c) (\ (c , _) → M c)
        (\ (u , _) → K u) (\ (u , _) → H u) (\ (c , _) → q c) (\ (u , _) → r u)
        (\ (u , _) → b u) (\ (u , _) → k u) (\ (u , _) → sq u))

#def equiv-pointwise-left-kan-comma-gap
  uses (B C P j a x D M K H q r b k sq)
  ( pullback : (u : total-type C (\ c → P (j c))) →
      is-equiv (H u) (relative-product (D (first u)) (M (first u)) (q (first u)) (K u) (r u))
        (gap-map-comm-square (D (first u)) (M (first u)) (q (first u)) (K u) (r u) (H u) (b u) (k u) (sq u)))
  : Equiv (pointwise-left-kan-upper-comma H)
      (relative-product (pointwise-left-kan-lower-comma D) (pointwise-left-kan-lower-comma M)
        (\ ((c , f) , m) → ((c , f) , q c m))
        (pointwise-left-kan-upper-comma K) (\ ((u , f) , y) → (pointwise-kan-index-map (u , f) , r u y)))
  :=
    ( pointwise-left-kan-comma-gap
    , is-equiv-gap-of-total-square-from-pointwise-pullbacks pointwise-kan-upper-index pointwise-kan-lower-index
        pointwise-kan-index-map (\ (c , _) → D c) (\ (c , _) → M c)
        (\ (u , _) → K u) (\ (u , _) → H u) (\ (c , _) → q c) (\ (u , _) → r u)
        (\ (u , _) → b u) (\ (u , _) → k u) (\ (u , _) → sq u) (\ (u , _) → pullback u))

#def is-discrete-pointwise-left-kan-lower-right-comma
  uses (B C seg-B j a D)
  ( disc-C : is-discrete C)
  ( right-D : is-contravariant C D)
  : is-discrete (pointwise-left-kan-lower-comma D)
  :=
    let I := pointwise-kan-lower-index in
    let disc-I := is-discrete-total-type C (\ c → hom B a (j c)) disc-C
      (\ c → is-discrete-hom-is-segal B seg-B a (j c)) in
    is-discrete-total-type I (\ (c , _) → D c) disc-I (\ (c , _) → is-discrete-fiber-is-contravariant C D right-D c)

#def equiv-pointwise-left-kan-reflected-comma-pullback
  uses (funext extext B C P seg-B j a x D M K H q r b k sq)
  ( disc-C : is-discrete C)
  ( right-D : is-contravariant C D)
  ( pullback : (u : total-type C (\ c → P (j c))) →
      is-equiv (H u) (relative-product (D (first u)) (M (first u)) (q (first u)) (K u) (r u))
        (gap-map-comm-square (D (first u)) (M (first u)) (q (first u)) (K u) (r u) (H u) (b u) (k u) (sq u)))
  ( M' K' H' : U)
  ( mu : pointwise-left-kan-lower-comma M → M')
  ( nu : pointwise-left-kan-upper-comma K → K')
  ( eta : pointwise-left-kan-upper-comma H → H')
  ( reflect-M : is-discrete-reflection (pointwise-left-kan-lower-comma M) M' mu)
  ( reflect-K : is-discrete-reflection (pointwise-left-kan-upper-comma K) K' nu)
  ( reflect-H : is-discrete-reflection (pointwise-left-kan-upper-comma H) H' eta)
  ( q' : M' → pointwise-left-kan-lower-comma D)
  ( r' : K' → pointwise-left-kan-lower-comma D)
  ( agree-q : (m : pointwise-left-kan-lower-comma M) →
      q' (mu m) = (first m , q (first (first m)) (second m)))
  ( agree-r : (t : pointwise-left-kan-upper-comma K) →
      (pointwise-kan-index-map (first t) , r (first (first t)) (second t)) =_{pointwise-left-kan-lower-comma D}
        r' (nu t))
  :
    let D0 := pointwise-left-kan-lower-comma D in
    let M0 := pointwise-left-kan-lower-comma M in
    let K0 := pointwise-left-kan-upper-comma K in
    let q0 : M0 → D0 := \ ((c , f) , m) → ((c , f) , q c m) in
    let r0 : K0 → D0 := \ ((u , f) , y) → (pointwise-kan-index-map (u , f) , r u y) in
    let e := equiv-between-cospans-at-reflection-units D0 M0 K0 M' K' q0 r0 mu nu q' r' agree-q agree-r in
    Σ (compare : Equiv H' (relative-product D0 M' q' K' r')) ,
      (h : pointwise-left-kan-upper-comma H) →
        let ((m , y) , p) := first e (pointwise-left-kan-comma-gap h) in
        first compare (eta h) = ((mu m , nu y) , p)
  :=
    let D0 := pointwise-left-kan-lower-comma D in
    let M0 := pointwise-left-kan-lower-comma M in
    let K0 := pointwise-left-kan-upper-comma K in
    let H0 := pointwise-left-kan-upper-comma H in
    let q0 : M0 → D0 := \ ((c , f) , m) → ((c , f) , q c m) in
    let r0 : K0 → D0 := \ ((u , f) , y) → (pointwise-kan-index-map (u , f) , r u y) in
    equiv-reflected-pullback-with-specified-extensions funext extext D0 M0 K0 H0 M' K' H'
      (is-discrete-pointwise-left-kan-lower-right-comma disc-C right-D) q0 r0 mu nu eta
      reflect-M reflect-K reflect-H q' r' agree-q agree-r (equiv-pointwise-left-kan-comma-gap pullback)

#end pointwise-left-kan-pullback
```
