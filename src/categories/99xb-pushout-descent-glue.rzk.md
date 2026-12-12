# The glue between the common-apex comparisons

For descent along a pushout of types, the two pullbacks at the common
apex are compared by the specified base glue. This is a coherence step
in the setting of HTT §6.1.3, Theorem 6.1.3.9(1). We make no assertion
about universal colimits in arbitrary presentable categories.

## Changing the second map

The comparison keeps the two projections and postcomposes the witness
by the given path. In particular, when the endpoints coincide we still
act by the supplied loop.

```rzk
#lang rzk-1

#def equiv-relative-product-from-homotopy-of-second-map
  ( B E A : U)
  ( q : E → B)
  ( f h : A → B)
  ( g : (a : A) → f a = h a)
  : Equiv (relative-product B E q A f) (relative-product B E q A h)
  :=
    total-equiv-family-of-equiv (product E A)
      (\ (e , a) → q e = f a) (\ (e , a) → q e = h a)
      (\ (e , a) → equiv-postconcat B (q e) (f a) (h a) (g a))

#def compute-relative-product-from-homotopy-of-second-map
  ( B E A : U)
  ( q : E → B)
  ( f h : A → B)
  ( g : (a : A) → f a = h a)
  ( e : E)
  ( a : A)
  ( p : q e = f a)
  : first (equiv-relative-product-from-homotopy-of-second-map B E A q f h g)
      ((e , a) , p)
    =_{relative-product B E q A h} ((e , a) , concat B (q e) (f a) (h a) p (g a))
  := refl
```

## Moving the total-space coordinate

Transport over the path from $(s,a)$ to $(t,a)$ induced by $G:s=t$
removes the initial factor $\mathrm{ap}_q(G)$ from the witness. Path
induction reduces this to the left unit law.

```rzk
#def transport-relative-product-along-total-path
  ( B E A : U)
  ( q : E → B)
  ( h : A → B)
  ( a : A)
  ( s t : E)
  ( G : s = t)
  ( p : q t = h a)
  : transport (product E A) (\ (e , x) → q e = h x) (s , a) (t , a)
      (ap E (product E A) s t (\ e → (e , a)) G)
      (concat B (q s) (q t) (h a) (ap E B s t q G) p) = p
  :=
    ind-path E s
      (\ u H → (r : q u = h a) →
        transport (product E A) (\ (e , x) → q e = h x) (s , a) (u , a)
          (ap E (product E A) s u (\ e → (e , a)) H)
          (concat B (q s) (q u) (h a) (ap E B s u q H) r) = r)
      (left-unit-concat B (q s) (h a)) t G p
```

## The triangle of equivalences

Use the two gap equivalences of [the common-apex calculation](99x-pushout-descent-apex.rzk.md).
They use the fiber equivalences, the path of families, its transport law
and function extensionality. The pointwise triangle itself uses the
propositional computation of the pushout recursor on the total glue.
In the right pullback the witness starts at reflexivity followed by the
base glue. The left unit law and the inverse of the computation path
identify this with the image of the total glue. Transport then gives
reflexivity, the witness in the right gap.

```rzk
#def triangle-of-canonical-pushout-descent-apex
  ( A L R : U)
  ( left : A → L)
  ( right : A → R)
  ( P : A → U)
  ( C-L : L → U)
  ( C-R : R → U)
  ( e-left : (a : A) → Equiv (P a) (C-L (left a)))
  ( e-right : (a : A) → Equiv (P a) (C-R (right a)))
  ( along : (a : A) → C-L (left a) =_{U} C-R (right a))
  ( action : (a : A) → (v : P a) →
    transport U (\ X → X) (C-L (left a)) (C-R (right a)) (along a) (first (e-left a) v) =
      first (e-right a) v)
  ( funext : FunExt)
  : let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f : A → B := \ a → pushout-left A L R left right (left a) in
    let h : A → B := \ a → pushout-right A L R left right (right a) in
    let g := pushout-glue A L R left right in
    let t-L : A' → E := \ z → pushout-left A' L' R' l r (l z) in
    let t-R : A' → E := \ z → pushout-right A' L' R' l r (r z) in
    let k-L := gap-map-comm-square B E q A f A' t-L (\ z → first z) (\ _ → refl) in
    let k-R := gap-map-comm-square B E q A h A' t-R (\ z → first z) (\ _ → refl) in
    let T := equiv-relative-product-from-homotopy-of-second-map B E A q f h g in
    product (is-equiv A' (relative-product B E q A f) k-L)
      (product (is-equiv A' (relative-product B E q A h) k-R)
        ((z : A') → first T (k-L z) = k-R z))
  :=
    let B := homotopy-pushout A L R left right in
    let E := pushout-of-descent-totals A L R left right P C-L C-R e-left e-right in
    let A' := total-type A P in
    let L' := total-type L C-L in
    let R' := total-type R C-R in
    let l := pushout-descent-left-leg A L left P C-L e-left in
    let r := pushout-descent-right-leg A R right P C-R e-right in
    let q := pushout-cocone-of-stage-projections A L R left right P C-L C-R e-left e-right in
    let f : A → B := \ a → pushout-left A L R left right (left a) in
    let h : A → B := \ a → pushout-right A L R left right (right a) in
    let g := pushout-glue A L R left right in
    let t-L : A' → E := \ z → pushout-left A' L' R' l r (l z) in
    let t-R : A' → E := \ z → pushout-right A' L' R' l r (r z) in
    let k-L := gap-map-comm-square B E q A f A' t-L (\ z → first z) (\ _ → refl) in
    let k-R := gap-map-comm-square B E q A h A' t-R (\ z → first z) (\ _ → refl) in
    let T := equiv-relative-product-from-homotopy-of-second-map B E A q f h g in
    ( is-equiv-gap-of-canonical-pushout-descent-apex-left
        A L R left right P C-L C-R e-left e-right along action funext
    , ( is-equiv-gap-of-canonical-pushout-descent-apex-right
          A L R left right P C-L C-R e-left e-right along action funext
      , \ z →
          let a := first z in
          let s := t-L z in
          let t := t-R z in
          let G := pushout-glue A' L' R' l r z in
          let beta := compute-rec-homotopy-pushout-pushout-glue A' L' R' l r B
            (\ w → pushout-left A L R left right (first w))
            (\ w → pushout-right A L R left right (first w))
            (\ w → g (first w)) z in
          let H := q s = h a in
          let p := concat B (q s) (f a) (h a) refl (g a) in
          let image := ap E B s t q G in
          let identify := concat H p (g a) image
            (left-unit-concat B (f a) (h a) (g a)) (rev H image (g a) beta) in
          let F : product E A → U := \ (e , x) → q e = h x in
          let u := ap E (product E A) s t (\ e → (e , a)) G in
          let move := transport (product E A) F (s , a) (t , a) u in
          eq-pair (product E A) F (first T (k-L z)) (k-R z)
            ( u
            , concat (q t = h a) (move p) (move image) refl
                (ap H (q t = h a) p image move identify)
                (transport-relative-product-along-total-path B E A q h a s t G refl))))
```
