# Arrows at the two inclusions of the endpoint join

[HTT §1.2.8, p. 41](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=59)
identifies the ordinary nerve of a join with the join of the nerves.
Here we compute just the four arrow types between included points in
the endpoint model of 81c. In that model the internal and forward
calculations below assume the realised interval is Segal, and the
backward obstruction assumes it is Rezk. These are hypotheses on the
interval. The two input types need no such assumptions.

## The two inclusions

These are the inverses to evaluation from 81c followed by inclusion
into the total type. Their specializations at the empty type of 81d
are its two unit maps.

```rzk
#lang rzk-1

#def endpoint-join-inl
  ( X Y : U)
  ( x : X)
  : endpoint-join X Y
  :=
    let a := realised-interval-point 0₂ in
    let b := realised-interval-point 1₂ in
    (a , ((\ _ → x) , \ p → endpoint-join-cross-path-elim Y (rev realised-interval b a p)))

#def endpoint-join-inr
  ( X Y : U)
  ( y : Y)
  : endpoint-join X Y
  :=
    (realised-interval-point 1₂ , (endpoint-join-cross-path-elim X , \ _ → y))

```

## Lifts over the canonical arrow

A section over the directed interval determines a pair of values by
evaluating the two component functions at reflexivity. To recover
each component at an arbitrary shape point, extend the section to
the realised interval and apply path induction from the relevant
endpoint. This does not require a Segal interval.

```rzk
#def equiv-endpoint-join-shape-sections
  ( funext : FunExt)
  ( extext : ExtExt)
  ( X Y : U)
  : Equiv ((t : Δ¹) → endpoint-join-family X Y (realised-interval-point t)) (product X Y)
  :=
    let I := realised-interval in
    let i := realised-interval-point in
    let P := endpoint-join-family X Y in
    let Q : Δ¹ → U := \ t → P (i t) in
    let S : U := (t : Δ¹) → Q t in
    let read : S → product X Y := \ h → (first (h 0₂) refl , second (h 1₂) refl) in
    let write : product X Y → S := \ (x , y) _ → ((\ _ → x) , \ _ → y) in
    let recover : (h : S) → write (read h) = h := \ h →
      let H : (z : I) → P z := ind-realised-shape 2 Δ¹ P h in
      let x := first (h 0₂) refl in
      let y := second (h 1₂) refl in
      let left : (z : I) → (p : i 0₂ = z) → x = first (H z) p :=
        ind-path I (i 0₂) (\ z p → x = first (H z) p) refl in
      let right : (z : I) → (p : i 1₂ = z) → y = second (H z) p :=
        ind-path I (i 1₂) (\ z p → y = second (H z) p) refl in
      naiveextext-extext extext 2 Δ¹ (\ _ → BOT) Q (\ _ → recBOT)
        (write (read h)) h (\ t →
          let A := endpoint-join-left-paths (i t) in
          let B := endpoint-join-right-paths (i t) in
          path-product (A → X) (B → Y) (\ _ → x) (first (h t)) (\ _ → y) (second (h t))
            (eq-htpy funext A (\ _ → X) (\ _ → x) (first (h t)) (left (i t)))
            (eq-htpy funext B (\ _ → Y) (\ _ → y) (second (h t)) (right (i t)))) in
    (read , ((write , recover) , (write , \ _ → refl)))

#def is-contr-dhom-endpoint-join
  ( funext : FunExt)
  ( extext : ExtExt)
  ( X Y : U)
  ( z : endpoint-join-family X Y (realised-interval-point 0₂))
  ( w : endpoint-join-family X Y (realised-interval-point 1₂))
  : is-contr (dhom realised-interval (realised-interval-point 0₂)
      (realised-interval-point 1₂) realised-interval-point (endpoint-join-family X Y) z w)
  :=
    let i := realised-interval-point in
    let P := endpoint-join-family X Y in
    let Q : Δ¹ → U := \ t → P (i t) in
    let S : U := (t : Δ¹) → Q t in
    let T := product (Q 0₂) (Q 1₂) in
    let evaluate : S → T := \ h → (h 0₂ , h 1₂) in
    let e := equiv-product-equivs
      (Q 0₂) X (equiv-endpoint-join-family-start funext X Y)
      (Q 1₂) Y (equiv-endpoint-join-family-end funext X Y) in
    let ok : is-equiv S T evaluate :=
      is-equiv-right-factor S T (product X Y) evaluate (first e) (second e)
        (second (equiv-endpoint-join-shape-sections funext extext X Y)) in
    is-contr-equiv-is-contr'
      (dhom realised-interval (i 0₂) (i 1₂) i P z w) (fib S T evaluate (z , w))
      (equiv-fixed-endpoint-sections-and-fiber-of-endpoint-evaluation extext Q z w)
      (is-contr-map-is-equiv S T evaluate ok (z , w))

```

In particular there is a forward arrow even without assuming the
interval is Segal. Its projection is the interval constructor by
computation.

```rzk
#def endpoint-join-forward-arrow
  ( funext : FunExt)
  ( extext : ExtExt)
  ( X Y : U)
  ( x : X)
  ( y : Y)
  : hom (endpoint-join X Y) (endpoint-join-inl X Y x) (endpoint-join-inr X Y y)
  :=
    let i := realised-interval-point in
    let l := second (endpoint-join-inl X Y x) in
    let r := second (endpoint-join-inr X Y y) in
    let u := first (is-contr-dhom-endpoint-join funext extext X Y l r) in
    \ t → (i t , u t)

```

## Endpoint arrows in a Segal interval

By 81b the endpoint functors are initial and final. The converse
direction of Quillen A gives weakly contractible comma types. For a
point inclusion these are products of Unit with a Hom type, so in a
Segal base they are discrete. Testing weak contractibility against
the comma type itself suffices.

```rzk
#def is-contr-discrete-hom-from-point-comma
  ( extext : ExtExt)
  ( H : U)
  ( disc-H : is-discrete H)
  ( weak : is-weakly-contractible (product Unit H))
  : is-contr H
  :=
    let C := product Unit H in
    let disc : is-discrete C :=
      is-discrete-total-type Unit (\ _ → H) (is-discrete-Unit extext) (\ _ → disc-H) in
    is-contr-equiv-is-contr C H
      (equiv-center-fiber-total-type-is-contr-base Unit is-contr-Unit (\ _ → H))
      (is-contr-is-equiv-constant-into-self C (weak C disc))

#def is-initial-realised-interval-start
  ( funext : FunExt)
  ( extext : ExtExt)
  ( seg-I : is-segal realised-interval)
  : is-initial realised-interval (realised-interval-point 0₂)
  :=
    \ z →
      let I := realised-interval in
      let a := realised-interval-point 0₂ in
      is-contr-discrete-hom-from-point-comma extext (hom I a z)
        (is-discrete-hom-is-segal I seg-I a z)
        (is-weakly-contractible-comma-over-is-initial-functor funext extext Unit I seg-I
          realised-interval-start (is-initial-functor-realised-interval-start funext) z)

#def is-final-realised-interval-end
  ( funext : FunExt)
  ( extext : ExtExt)
  ( seg-I : is-segal realised-interval)
  : is-final realised-interval (realised-interval-point 1₂)
  :=
    \ z →
      let I := realised-interval in
      let b := realised-interval-point 1₂ in
      is-contr-discrete-hom-from-point-comma extext (hom I z b)
        (is-discrete-hom-is-segal I seg-I z b)
        (is-weakly-contractible-comma-under-is-final-functor funext extext Unit I seg-I
          realised-interval-end (is-final-functor-realised-interval-end funext) z)

```

## Forward arrows

The arrow type in a total space is a sum over base arrows. The base
here is contractible, so we may take the fiber at the specified
interval constructor.

```rzk
#def is-contr-hom-endpoint-join-forward
  ( funext : FunExt)
  ( extext : ExtExt)
  ( seg-I : is-segal realised-interval)
  ( X Y : U)
  ( x : X)
  ( y : Y)
  : is-contr (hom (endpoint-join X Y) (endpoint-join-inl X Y x) (endpoint-join-inr X Y y))
  :=
    let I := realised-interval in
    let i := realised-interval-point in
    let a := i 0₂ in
    let b := i 1₂ in
    let P := endpoint-join-family X Y in
    let l := endpoint-join-inl X Y x in
    let r := endpoint-join-inr X Y y in
    let H := hom I a b in
    let D : H → U := \ u → dhom I a b u P (second l) (second r) in
    let e := equiv-hom-total-and-dependent-arrows I P a b (second l) (second r) in
    let d := transport-equiv-center-fiber-total-type-is-contr-base H
      (is-initial-realised-interval-start funext extext seg-I b) D i in
    let T := hom (endpoint-join X Y) l r in
    is-contr-equiv-is-contr' T (D i)
      (equiv-comp T (total-type H D) (D i) e d)
      (is-contr-dhom-endpoint-join funext extext X Y (second l) (second r))

```

## Internal arrows

We use the identity as the center of the base endomorphism type.
Inserting its fiber and assembling the resulting dependent pair
then computes to the action on arrows of the fiber inclusion.

```rzk
#def is-fully-faithful-fiber-at-contr-endomorphisms
  ( B : U)
  ( P : B → U)
  ( b : B)
  ( loops : is-contr (hom B b b))
  ( x y : P b)
  : is-equiv (hom (P b) x y)
      (hom (total-type B P) (b , x) (b , y))
      (ap-hom (P b) (total-type B P) (\ z → (b , z)) x y)
  :=
    let H := hom B b b in
    let D : H → U := \ u → dhom B b b u P x y in
    let c : is-contr H := (id-hom B b , all-elements-equal-is-contr H loops (id-hom B b)) in
    let S := hom (P b) x y in
    let T := total-type H D in
    let W := hom (total-type B P) (b , x) (b , y) in
    let e := equiv-center-fiber-total-type-is-contr-base H c D in
    let split := equiv-hom-total-and-dependent-arrows B P b b x y in
    second (equiv-comp S T W (inv-equiv T S e) (inv-equiv W T split))

#def is-fully-faithful-endpoint-join-inl
  ( funext : FunExt)
  ( extext : ExtExt)
  ( seg-I : is-segal realised-interval)
  ( X Y : U)
  ( x x' : X)
  : is-equiv (hom X x x')
      (hom (endpoint-join X Y) (endpoint-join-inl X Y x) (endpoint-join-inl X Y x'))
      (ap-hom X (endpoint-join X Y) (endpoint-join-inl X Y) x x')
  :=
    let I := realised-interval in
    let a := realised-interval-point 0₂ in
    let P := endpoint-join-family X Y in
    let e := inv-equiv (P a) X (equiv-endpoint-join-family-start funext X Y) in
    let l := first e in
    let J := endpoint-join X Y in
    is-equiv-comp (hom X x x') (hom (P a) (l x) (l x')) (hom J (a , l x) (a , l x'))
      (ap-hom X (P a) l x x') (is-equiv-ap-hom-is-equiv extext X (P a) l (second e) x x')
      (ap-hom (P a) J (\ z → (a , z)) (l x) (l x'))
      (is-fully-faithful-fiber-at-contr-endomorphisms I P a
        (is-initial-realised-interval-start funext extext seg-I a) (l x) (l x'))

#def is-fully-faithful-endpoint-join-inr
  ( funext : FunExt)
  ( extext : ExtExt)
  ( seg-I : is-segal realised-interval)
  ( X Y : U)
  ( y y' : Y)
  : is-equiv (hom Y y y')
      (hom (endpoint-join X Y) (endpoint-join-inr X Y y) (endpoint-join-inr X Y y'))
      (ap-hom Y (endpoint-join X Y) (endpoint-join-inr X Y) y y')
  :=
    let I := realised-interval in
    let b := realised-interval-point 1₂ in
    let P := endpoint-join-family X Y in
    let e := inv-equiv (P b) Y (equiv-endpoint-join-family-end funext X Y) in
    let r := first e in
    let J := endpoint-join X Y in
    is-equiv-comp (hom Y y y') (hom (P b) (r y) (r y')) (hom J (b , r y) (b , r y'))
      (ap-hom Y (P b) r y y') (is-equiv-ap-hom-is-equiv extext Y (P b) r (second e) y y')
      (ap-hom (P b) J (\ z → (b , z)) (r y) (r y'))
      (is-fully-faithful-fiber-at-contr-endomorphisms I P b
        (is-final-realised-interval-end funext extext seg-I b) (r y) (r y'))

```

## Backward arrows

Disjoint endpoints rule out a path between them. A backward arrow
would be an inverse to the interval constructor, by contractibility
of the two endomorphism types. Rezk completeness converts this
isomorphism to the forbidden path.

```rzk
#def realised-interval-backward-arrow-elim
  ( funext : FunExt)
  ( extext : ExtExt)
  ( rezk-I : is-rezk realised-interval)
  ( Z : U)
  ( g : hom realised-interval (realised-interval-point 1₂) (realised-interval-point 0₂))
  : Z
  :=
    let I := realised-interval in
    let seg-I := first rezk-I in
    let i := realised-interval-point in
    let a := i 0₂ in
    let b := i 1₂ in
    let p : has-retraction-arrow I seg-I a b i g :=
      all-elements-equal-is-contr (hom I a a) (is-initial-realised-interval-start funext extext seg-I a)
        (comp-is-segal I seg-I a b a i g) (id-hom I a) in
    let q : has-section-arrow I seg-I a b i g :=
      all-elements-equal-is-contr (hom I b b) (is-final-realised-interval-end funext extext seg-I b)
        (comp-is-segal I seg-I b a b g i) (id-hom I b) in
    let e : Iso I seg-I a b := (i , ((g , p) , (g , q))) in
    endpoint-join-cross-path-elim Z (eq-iso-is-rezk I rezk-I a b e)

#def endpoint-join-backward-arrow-elim
  ( funext : FunExt)
  ( extext : ExtExt)
  ( rezk-I : is-rezk realised-interval)
  ( X Y : U)
  ( x : X)
  ( y : Y)
  ( Z : U)
  ( f : hom (endpoint-join X Y) (endpoint-join-inr X Y y) (endpoint-join-inl X Y x))
  : Z
  :=
    realised-interval-backward-arrow-elim funext extext rezk-I Z (\ t → first (f t))
```

These calculations use function and extension extensionality and
the existing realised-shape rules. They do not prove the Segal or
Rezk property of the realised interval, compare the whole endpoint
model with a categorical nerve, or identify arbitrary higher simplices.
