# Covariance of transport fibers

A map over a common base between two covariant families induces a
left fibration on their total types. In particular, the homotopy
fibers of this map form a covariant family on the target total type.
These statements require no Segal or Rezk condition on the base.

```rzk
#lang rzk-1

#def is-left-fibration-total-map-between-covariant-families
  ( A : U)
  ( P Q : A → U)
  ( cov-P : is-covariant A P)
  ( cov-Q : is-covariant A Q)
  ( map : (a : A) → P a → Q a)
  : is-left-fibration (total-type A P) (total-type A Q) (total-map A P Q map)
  :=
    let E := total-type A P in
    let F := total-type A Q in
    is-right-orthogonal-right-cancel-to-shape 2 Δ¹ (\ t → t ≡ 0₂)
      E F A (total-map A P Q map) (\ (a , _) → a)
      (is-left-fibration-is-naive-left-fibration F A (\ (a , _) → a)
        (is-naive-left-fibration-is-covariant A Q cov-Q))
      (is-left-fibration-is-naive-left-fibration E A (\ (a , _) → a)
        (is-naive-left-fibration-is-covariant A P cov-P))

#def is-covariant-fibers-of-left-fibration
  ( funext : FunExt)
  ( extext : ExtExt)
  ( E B : U)
  ( p : E → B)
  ( left-p : is-left-fibration E B p)
  : is-covariant B (fib E B p)
  :=
    let F := total-type B (fib E B p) in
    let q : F → B := \ (b , _) → b in
    let graph := equiv-sum-of-fibers-domain E B p in
    let square : Equiv-of-maps E B p F B q :=
      (((first graph , identity B) , \ _ → refl) , (second graph , is-equiv-identity B)) in
    let left-q := is-right-orthogonal-equiv-to-shape' extext funext
      2 Δ¹ (\ t → t ≡ 0₂) E B p F B q square left-p in
    is-covariant-is-naive-left-fibration B (fib E B p)
      (is-naive-left-fibration-is-left-fibration F B q left-q)

#def is-covariant-fiberwise-fibers-over-total-type
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( P Q : A → U)
  ( cov-P : is-covariant A P)
  ( cov-Q : is-covariant A Q)
  ( map : (a : A) → P a → Q a)
  : is-covariant (total-type A Q) (\ (a , y) → fib (P a) (Q a) (map a) y)
  :=
    let E := total-type A P in
    let F := total-type A Q in
    let f := total-map A P Q map in
    let C : F → U := fib E F f in
    let D : F → U := \ (a , y) → fib (P a) (Q a) (map a) y in
    let e : (z : F) → Equiv (D z) (C z) := equiv-fib-total-map-fib-fiberwise A P Q map in
    let cov-C := is-covariant-fibers-of-left-fibration funext extext E F f
      (is-left-fibration-total-map-between-covariant-families A P Q cov-P cov-Q map) in
    is-covariant-has-unique-fixed-domain-lifts F D
      (\ x y v d →
        let S := (t : Δ¹) → D (v t) [t ≡ 0₂ ↦ d] in
        let T := (t : Δ¹) → C (v t) [t ≡ 0₂ ↦ first (e x) d] in
        is-contr-equiv-is-contr' S T
          (equiv-extensions-equiv extext 2 Δ¹ (\ t → t ≡ 0₂)
            (\ t → D (v t)) (\ t → C (v t)) (\ t → e (v t)) (\ _ → d))
          (has-unique-fixed-domain-lifts-is-covariant F C cov-C x y v (first (e x) d)))
```

## Maps between realized totals

The shape total of a pullback family is equivalent to the
ordinary total type over the realized shape. Thus a map of
covariant families over a realized shape induces a left
fibration on the shape totals.

```rzk
#def is-left-fibration-dependent-shape-total-map-between-covariant-families
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( P Q : realised-shape I phi → U)
  ( cov-P : is-covariant (realised-shape I phi) P)
  ( cov-Q : is-covariant (realised-shape I phi) Q)
  ( map : (a : realised-shape I phi) → P a → Q a)
  : let point := realised-shape-point I phi in
    let E := dependent-shape-total I phi (\ t → P (point t)) in
    let F := dependent-shape-total I phi (\ t → Q (point t)) in
    is-left-fibration E F
      (rec-dependent-shape-total I phi (\ t → P (point t)) F
        (\ t x → shape-total-point I phi (\ u → Q (point u)) t (map (point t) x)))
  :=
    let A := realised-shape I phi in
    let point := realised-shape-point I phi in
    let E := dependent-shape-total I phi (\ t → P (point t)) in
    let F := dependent-shape-total I phi (\ t → Q (point t)) in
    let f := rec-dependent-shape-total I phi (\ t → P (point t)) F
      (\ t x → shape-total-point I phi (\ u → Q (point u)) t (map (point t) x)) in
    let E' := total-type A P in
    let F' := total-type A Q in
    let f' := total-map A P Q map in
    let split-P := equiv-dependent-shape-total-and-sum-over-realised-shape I phi P in
    let split-Q := equiv-dependent-shape-total-and-sum-over-realised-shape I phi Q in
    let commutes := ind-dependent-shape-total I phi (\ t → P (point t))
      (\ x → f' (first split-P x) = first split-Q (f x)) (\ _ _ → refl) in
    let square : Equiv-of-maps E F f E' F' f' :=
      (((first split-P , first split-Q) , commutes) , (second split-P , second split-Q)) in
    is-right-orthogonal-equiv-to-shape extext funext
      2 Δ¹ (\ t → t ≡ 0₂) E F f E' F' f' square
      (is-left-fibration-total-map-between-covariant-families A P Q cov-P cov-Q map)
```

## Application to the constant-coefficient leg

The comparison from the constant-coefficient triangle to the
dependent triangle is a left fibration. Its covariant family of
fibers has, at a point of the dependent triangle, the pointwise
description from §68. For a covariant representable the fiber is
the postcomposition fiber identified in §98.

```rzk
#def is-left-fibration-comparison-from-constant-triangle
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  : is-left-fibration
      (constant-triangle-total B P base) (triangle-dependent-shape-total B P base)
      (comparison-from-constant-triangle extext B P cov-P base)
  :=
    let A := realised-triangle in
    let b := rec-realised-shape (2 × 2) Δ² B base in
    let initial := base (0₂ , 0₂) in
    let C : A → U := \ _ → P initial in
    let D : A → U := \ a → P (b a) in
    let map : (a : A) → C a → D a :=
      ind-realised-shape (2 × 2) Δ² (\ a → C a → D a)
        (\ t u → chosen-section-of-covariant-triangle extext B P cov-P base u t) in
    is-left-fibration-dependent-shape-total-map-between-covariant-families funext extext
      (2 × 2) Δ² C D
      (is-covariant-constant-is-discrete A (P initial) (is-discrete-is-covariant B P cov-P initial))
      (is-covariant-substitution-is-covariant B A P cov-P b)
      map

#def is-covariant-constant-leg-fibers
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  : is-covariant (triangle-dependent-shape-total B P base)
      (fib (constant-triangle-total B P base) (triangle-dependent-shape-total B P base)
        (comparison-from-constant-triangle extext B P cov-P base))
  :=
    is-covariant-fibers-of-left-fibration funext extext
      (constant-triangle-total B P base) (triangle-dependent-shape-total B P base)
      (comparison-from-constant-triangle extext B P cov-P base)
      (is-left-fibration-comparison-from-constant-triangle funext extext B P cov-P base)
```

## Horizontal maps on the pushout comparison fibers

Moving horizontally preserves membership in the inner horn.
The constant-coefficient leg has covariant transport along
any arrow of the dependent triangle. Combining these maps
by the join description of §67 gives a map on the fibers of
the pushout comparison along a lifted horizontal segment.

```rzk
#def map-homotopy-join
  ( L R L' R' : U)
  ( f : L → L')
  ( g : R → R')
  : homotopy-join L R → homotopy-join L' R'
  :=
    rec-homotopy-pushout (product L R) L R (\ z → first z) (\ z → second z) (homotopy-join L' R')
      (\ l → pushout-left (product L' R') L' R' (\ z → first z) (\ z → second z) (f l))
      (\ r → pushout-right (product L' R') L' R' (\ z → first z) (\ z → second z) (g r))
      (\ (l , r) → pushout-glue (product L' R') L' R' (\ z → first z) (\ z → second z) (f l , g r))

#def horizontal-map-realised-inner-horn-membership
  ( (t , s) : Δ²)
  ( r : Δ¹)
  : realised-inner-horn-membership (t , s) → realised-inner-horn-membership (sup t r , s)
  :=
    let I : CUBE := 2 × 2 in
    let H := realised-inner-horn in
    let T := realised-triangle in
    let incl := realised-inner-horn-inclusion in
    let point := realised-shape-point I Δ² in
    let shift-T := rec-realised-shape I Δ² T (\ (u , v) → point (sup u r , v)) in
    let shift-H := rec-realised-shape I Λ²₁ H
      (\ (u , v) → recOR
        ( v ≡ 0₂ ↦ realised-shape-point I Λ²₁ (sup u r , v)
        , u ≡ 1₂ ↦ realised-shape-point I Λ²₁ (sup u r , v))) in
    let commutes : (h : H) → incl (shift-H h) = shift-T (incl h) :=
      ind-realised-shape I Λ²₁ (\ h → incl (shift-H h) = shift-T (incl h))
        (\ (u , v) → recOR (v ≡ 0₂ ↦ refl , u ≡ 1₂ ↦ refl)) in
    let p := point (t , s) in
    let q := point (sup t r , s) in
    let M := realised-inner-horn-membership (t , s) in
    let m := equiv-realised-inner-horn-membership-and-fiber (t , s) in
    let n := equiv-realised-inner-horn-membership-and-fiber (sup t r , s) in
    \ a →
      let (h , path) := first (inv-equiv (fib H T incl p) M m) a in
      first n (shift-H h , concat T (incl (shift-H h)) (shift-T (incl h)) q
        (commutes h) (ap T T (incl h) p shift-T path))

#section horizontal-maps-on-triangle-comparison-fibers

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable base : Δ² → B

#def horizontal-map-covariant-triangle-comparison-fibers uses (funext extext B P cov-P base)
  ( (t , s) : Δ²)
  ( r : Δ¹)
  ( x : (k : Δ¹) → P (base (sup t (inf k r) , s)))
  : let T := triangle-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let f := compare-covariant-triangle-pushout extext B P cov-P base in
    let point := point-of-dependent-triangle B P base in
    fib Q T f (point (t , s) (x 0₂)) → fib Q T f (point (sup t r , s) (x 1₂))
  :=
    let T := triangle-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let f := compare-covariant-triangle-pushout extext B P cov-P base in
    let point := point-of-dependent-triangle B P base in
    let z := point (t , s) (x 0₂) in
    let w := point (sup t r , s) (x 1₂) in
    let arrow : hom T z w := \ k → point (sup t (inf k r) , s) (x k) in
    let L := fib (constant-triangle-total B P base) T (comparison-from-constant-triangle extext B P cov-P base) in
    let R := fib (horn-dependent-shape-total B P base) T (horn-to-triangle-dependent-shape-total B P base) in
    let left-map : L z → L w :=
      covariant-transport T z w arrow L (is-covariant-constant-leg-fibers funext extext B P cov-P base) in
    let M := realised-inner-horn-membership (t , s) in
    let N := realised-inner-horn-membership (sup t r , s) in
    let to-M := equiv-horn-leg-fiber-and-realised-membership-at-a-point B P base (t , s) (x 0₂) in
    let to-N := equiv-horn-leg-fiber-and-realised-membership-at-a-point B P base (sup t r , s) (x 1₂) in
    let right-map : R z → R w :=
      \ b → first (inv-equiv (R w) N to-N)
        (horizontal-map-realised-inner-horn-membership (t , s) r (first to-M b)) in
    let source-equiv := equiv-fiber-of-covariant-triangle-comparison-and-join extext B P cov-P base funext z in
    let target-equiv := equiv-fiber-of-covariant-triangle-comparison-and-join extext B P cov-P base funext w in
    \ a → first (inv-equiv (fib Q T f w) (homotopy-join (L w) (R w)) target-equiv)
      (map-homotopy-join (L z) (R z) (L w) (R w) left-map right-map (first source-equiv a))

#end horizontal-maps-on-triangle-comparison-fibers
```
