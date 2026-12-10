# The restriction counit on pointwise left Kan extensions

The representable calculation also applies with a family of targets
in the total category. The indexing map of targets lies over the base
and the lower target index type is discrete. On each upper target
fiber the representable counit supplies the comparison to a pullback.
Taking the total of these comparisons preserves their universal
property for maps into discrete types. Reflecting the resulting
pullback gives the weighted mapping-type calculation of
[Sattler–Wärn, Lemma 5.3(3)](https://arxiv.org/pdf/2603.28688#page=18).

```rzk
#lang rzk-1

#def equiv-swap-relative-product
  ( D M K : U)
  ( q : M → D)
  ( r : K → D)
  : Equiv (relative-product D M q K r) (relative-product D K r M q)
  :=
    let A := relative-product D M q K r in
    let B := relative-product D K r M q in
    let swap : A → B := \ ((m , k) , p) → ((k , m) , rev D (q m) (r k) p) in
    let swap-back : B → A := \ ((k , m) , p) → ((m , k) , rev D (r k) (q m) p) in
    (swap ,
      ((swap-back , \ ((m , k) , p) →
          ap (q m = r k) A (rev D (r k) (q m) (rev D (q m) (r k) p)) p
            (\ h → ((m , k) , h)) (rev-rev D (q m) (r k) p))
      , (swap-back , \ ((k , m) , p) →
          ap (r k = q m) B (rev D (q m) (r k) (rev D (r k) (q m) p)) p
            (\ h → ((k , m) , h)) (rev-rev D (r k) (q m) p))))

#section weighted-counit

#variable funext : FunExt
#variable extext : ExtExt
#variables B C : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable j : C → B
#variable a : B
#variable x : P a
#variables I J : U
#variable v : I → J
#variable z : J → B
#variable y : (i : I) → P (z (v i))

#def weighted-counit-lower-homs uses (B a J z)
  : J → U
  := \ l → hom B a (z l)

#def weighted-counit-lower-comma uses (B C j a J z)
  : J → U
  := \ l → restriction-counit-base-indices B C j a (z l)

#def weighted-counit-upper-homs uses (B P a x I J v z y)
  : I → U
  := \ i → hom (total-type B P) (a , x) (z (v i) , y i)

#def weighted-counit-upper-comma uses (B C P j a x I J v z y)
  : I → U
  := \ i → restriction-counit-upper-indices B C P j a (z (v i)) x (y i)

#def weighted-counit-base-compose uses (B C P inner-P j a J z)
  : (l : J) → weighted-counit-lower-comma l → weighted-counit-lower-homs l
  := \ l → restriction-counit-base-composite B C P inner-P j a (z l)

#def weighted-counit-project-hom uses (B P a x I J v z y)
  : (i : I) → weighted-counit-upper-homs i → weighted-counit-lower-homs (v i)
  := \ i → restriction-counit-projection B P a (z (v i)) x (y i)

#def weighted-counit-fiber-pullback uses (B C P inner-P j a x I J v z y)
  : I → U
  :=
    \ i → relative-product (weighted-counit-lower-homs (v i))
      (weighted-counit-lower-comma (v i)) (weighted-counit-base-compose (v i))
      (weighted-counit-upper-homs i) (weighted-counit-project-hom i)

#def weighted-counit-fiber-comparison uses (B C P inner-P j a x I J v z y)
  : (i : I) → weighted-counit-upper-comma i → weighted-counit-fiber-pullback i
  :=
    \ i h →
      let D := weighted-counit-lower-homs (v i) in
      let K := weighted-counit-upper-homs i in
      let M := weighted-counit-lower-comma (v i) in
      first (equiv-swap-relative-product D K M (weighted-counit-project-hom i) (weighted-counit-base-compose (v i)))
        (restriction-counit-composition-gap B C P inner-P j a (z (v i)) x (y i) h)

#variable disc-C : is-discrete C
#variable lifts : has-cocartesian-lifts B P

#def is-discrete-reflection-weighted-counit-fiber-comparison
  uses (funext extext B C P inner-P j a x I J v z y disc-C lifts)
  ( i : I)
  : is-discrete-reflection (weighted-counit-upper-comma i) (weighted-counit-fiber-pullback i)
      (weighted-counit-fiber-comparison i)
  :=
    let D := weighted-counit-lower-homs (v i) in
    let K := weighted-counit-upper-homs i in
    let M := weighted-counit-lower-comma (v i) in
    let Q := restriction-counit-hom-pullback B C P inner-P j a (z (v i)) x (y i) in
    is-discrete-reflection-postcompose-equiv funext extext (weighted-counit-upper-comma i) Q
      (weighted-counit-fiber-pullback i)
      (restriction-counit-composition-gap B C P inner-P j a (z (v i)) x (y i))
      (is-discrete-reflection-representable-restriction-counit funext extext B C P inner-P j a (z (v i))
        x (y i) disc-C lifts)
      (equiv-swap-relative-product D K M (weighted-counit-project-hom i) (weighted-counit-base-compose (v i)))

#def weighted-counit-total-pullback uses (B C P inner-P j a x I J v z y)
  : U
  :=
    relative-product (total-type J weighted-counit-lower-homs) (total-type J weighted-counit-lower-comma)
      (total-map J weighted-counit-lower-comma weighted-counit-lower-homs weighted-counit-base-compose)
      (total-type I weighted-counit-upper-homs)
      (total-map-along-family-reindexing I J v weighted-counit-upper-homs weighted-counit-lower-homs
        weighted-counit-project-hom)

#def equiv-weighted-counit-pullback-on-totals uses (B C P inner-P j a x I J v z y)
  : Equiv (total-type I weighted-counit-fiber-pullback) weighted-counit-total-pullback
  :=
    let D := weighted-counit-lower-homs in
    let M := weighted-counit-lower-comma in
    let K := weighted-counit-upper-homs in
    let H := weighted-counit-fiber-pullback in
    let q := weighted-counit-base-compose in
    let r := weighted-counit-project-hom in
    let b : (i : I) → H i → M (v i) := \ _ ((m , _) , _) → m in
    let k : (i : I) → H i → K i := \ _ (( _ , h) , _) → h in
    let sq : (i : I) → (h : H i) → q (v i) (b i h) = r i (k i h) := \ _ (_, p) → p in
    let D0 := total-type J D in
    let M0 := total-type J M in
    let K0 := total-type I K in
    let H0 := total-type I H in
    let gap := gap-map-comm-square D0 M0 (total-map J M D q)
      K0 (total-map-along-family-reindexing I J v K D r) H0
      (total-map-along-family-reindexing I J v H M b) (total-map I H K k)
      (pullback-of-families-total-square I J v D M K H q r b k sq) in
    (gap , is-equiv-gap-of-total-square-from-pointwise-pullbacks I J v D M K H q r b k sq
      (\ i → is-equiv-identity (H i)))

#def weighted-counit-comparison-before-reflection uses (B C P inner-P j a x I J v z y)
  : total-type I weighted-counit-upper-comma → weighted-counit-total-pullback
  :=
    \ (i , h) → first equiv-weighted-counit-pullback-on-totals (i , weighted-counit-fiber-comparison i h)

#def is-equiv-precompose-with-weighted-counit-before-reflection
  uses (funext extext B C P inner-P j a x I J v z y disc-C lifts)
  ( S : U)
  ( disc-S : is-discrete S)
  : is-equiv (weighted-counit-total-pullback → S) (total-type I weighted-counit-upper-comma → S)
      (\ f h → f (weighted-counit-comparison-before-reflection h))
  :=
    let A := total-type I weighted-counit-upper-comma in
    let N := total-type I weighted-counit-fiber-pullback in
    let e := equiv-weighted-counit-pullback-on-totals in
    is-equiv-comp (weighted-counit-total-pullback → S) (N → S) (A → S)
      (\ f n → f (first e n))
      (is-equiv-precompose-with-equivalence funext N weighted-counit-total-pullback S e)
      (\ f (i , h) → f (i , weighted-counit-fiber-comparison i h))
      (is-equiv-precomposition-with-total-map-if-fiberwise funext I S
        weighted-counit-upper-comma weighted-counit-fiber-pullback weighted-counit-fiber-comparison
        (\ i → second (is-discrete-reflection-weighted-counit-fiber-comparison i) S disc-S))


#def equiv-weighted-restriction-counit-of-reflected-values
  uses (funext extext B C P inner-P j a x I J v z y disc-C lifts)
  ( disc-J : is-discrete J)
  ( M' K' H' : U)
  ( mu : total-type J weighted-counit-lower-comma → M')
  ( nu : total-type I weighted-counit-upper-homs → K')
  ( eta : total-type I weighted-counit-upper-comma → H')
  ( reflect-M : is-discrete-reflection (total-type J weighted-counit-lower-comma) M' mu)
  ( reflect-K : is-discrete-reflection (total-type I weighted-counit-upper-homs) K' nu)
  ( reflect-H : is-discrete-reflection (total-type I weighted-counit-upper-comma) H' eta)
  ( q' : M' → total-type J weighted-counit-lower-homs)
  ( r' : K' → total-type J weighted-counit-lower-homs)
  ( agree-q : ((l , m) : total-type J weighted-counit-lower-comma) →
      q' (mu (l , m)) = (l , weighted-counit-base-compose l m))
  ( agree-r : ((i , h) : total-type I weighted-counit-upper-homs) →
      (v i , weighted-counit-project-hom i h) =_{total-type J weighted-counit-lower-homs} r' (nu (i , h)))
  :
    let D := total-type J weighted-counit-lower-homs in
    let M := total-type J weighted-counit-lower-comma in
    let K := total-type I weighted-counit-upper-homs in
    let q : M → D := \ (l , m) → (l , weighted-counit-base-compose l m) in
    let r : K → D := \ (i , h) → (v i , weighted-counit-project-hom i h) in
    let change := equiv-between-cospans-at-reflection-units D M K M' K' q r mu nu q' r' agree-q agree-r in
    Σ (compare : Equiv H' (relative-product D M' q' K' r')) ,
      (h : total-type I weighted-counit-upper-comma) →
        let ((m , k) , p) := first change (weighted-counit-comparison-before-reflection h) in
        first compare (eta h) = ((mu m , nu k) , p)
  :=
    let D := total-type J weighted-counit-lower-homs in
    let M := total-type J weighted-counit-lower-comma in
    let K := total-type I weighted-counit-upper-homs in
    let H := total-type I weighted-counit-upper-comma in
    let q : M → D := \ (l , m) → (l , weighted-counit-base-compose l m) in
    let r : K → D := \ (i , h) → (v i , weighted-counit-project-hom i h) in
    let Q := weighted-counit-total-pullback in
    let Q' := relative-product D M (\ m → q' (mu m)) K (\ k → r' (nu k)) in
    let Out := relative-product D M' q' K' r' in
    let disc-D := is-discrete-total-type J weighted-counit-lower-homs disc-J
      (\ l → is-discrete-hom-is-segal B (is-segal-base-is-inner B P inner-P) a (z l)) in
    let change := equiv-between-cospans-at-reflection-units D M K M' K' q r mu nu q' r' agree-q agree-r in
    let lift-pair : Q' → Out := \ ((m , k) , p) → ((mu m , nu k) , p) in
    let reflect-pair := is-discrete-reflection-pullback-over-discrete-base
      funext extext M K M' K' D disc-D mu nu reflect-M reflect-K q' r' in
    let c : H → Out := \ h → lift-pair (first change (weighted-counit-comparison-before-reflection h)) in
    let reflection : is-discrete-reflection H Out c :=
      ( first reflect-pair
      , \ S disc-S →
        is-equiv-triple-comp (Out → S) (Q' → S) (Q → S) (H → S)
          (\ f u → f (lift-pair u)) (second reflect-pair S disc-S)
          (\ f u → f (first change u)) (is-equiv-precompose-with-equivalence funext Q Q' S change)
          (\ f u → f (weighted-counit-comparison-before-reflection u))
          (is-equiv-precompose-with-weighted-counit-before-reflection S disc-S)) in
    equiv-between-discrete-reflections funext H H' Out eta c reflect-H reflection

#end weighted-counit
```
