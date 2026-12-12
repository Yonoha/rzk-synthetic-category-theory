# Empty unit laws for endpoint joins

[HTT Definition 1.2.8.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=58)
(April 9, 2017, printed p. 40) takes the empty simplicial set as the
unit of the ordered join. The
[shared Lean proof](https://github.com/higher-category-formalization/lean-formalizations/blob/0be242f108e1fb55ffc5cb7a604601bec57d6ea2/LeanFormalizations/Quasicategories/SimplicialJoinMonoidal.lean)
uses the two inclusions as the inverses of the unitors for all simplicial
sets, including the empty set.

Here we characterize these two laws for the total type of
[endpoint data](81c-segal-endpoint-join.rzk.md). The path type from
the start of the realised interval to its end serves as the empty type
E. Module 81c proves its elimination into any type. The inclusion at
either endpoint assigns the given value to every loop and uses empty
elimination for the opposite coordinate.

```rzk
#lang rzk-1

#def endpoint-join-empty : U :=
  realised-interval-point 0₂ = realised-interval-point 1₂

#def endpoint-join-inl-empty
  ( X : U)
  ( x : X)
  : endpoint-join X endpoint-join-empty
  :=
    let a := realised-interval-point 0₂ in
    let b := realised-interval-point 1₂ in
    ( a , ( (\ _ → x)
          , \ p → endpoint-join-cross-path-elim endpoint-join-empty
              (rev realised-interval b a p)))

#def endpoint-join-inr-empty
  ( Y : U)
  ( y : Y)
  : endpoint-join endpoint-join-empty Y
  :=
    ( realised-interval-point 1₂
    , ( endpoint-join-cross-path-elim endpoint-join-empty , \ _ → y))
```

## Naturality of the inclusions

Postcomposition on the two families leaves the interval coordinate
unchanged. When the map on E is the identity, both inclusion squares
commute by computation.

```rzk
#def endpoint-join-map
  ( X Y X' Y' : U)
  ( f : X → X')
  ( g : Y → Y')
  ( z : endpoint-join X Y)
  : endpoint-join X' Y'
  :=
    ( first z
    , ( (\ p → f (first (second z) p))
      , \ p → g (second (second z) p)))

#def endpoint-join-inl-empty-naturality
  ( X X' : U)
  ( f : X → X')
  ( x : X)
  : endpoint-join-map X endpoint-join-empty X' endpoint-join-empty
      f (identity endpoint-join-empty) (endpoint-join-inl-empty X x)
      = endpoint-join-inl-empty X' (f x)
  := refl

#def endpoint-join-inr-empty-naturality
  ( Y Y' : U)
  ( g : Y → Y')
  ( y : Y)
  : endpoint-join-map endpoint-join-empty Y endpoint-join-empty Y'
      (identity endpoint-join-empty) g (endpoint-join-inr-empty Y y)
      = endpoint-join-inr-empty Y' (g y)
  := refl
```

## Recognizing the support of each family

Write L(t) and R(t) for paths to t from the start and end, respectively.
An element of the join with E on the right supplies a function R(t) → E.
For the inclusion at the start to be an equivalence for every X, this
must force L(t). The dual implication uses the empty left factor. Mere
disjointness of the endpoints supplies neither implication.

```rzk
#def endpoint-join-start-condition : U :=
  (t : realised-interval) →
    (endpoint-join-right-paths t → endpoint-join-empty) → endpoint-join-left-paths t

#def endpoint-join-end-condition : U :=
  (t : realised-interval) →
    (endpoint-join-left-paths t → endpoint-join-empty) → endpoint-join-right-paths t

#def endpoint-join-start-from-section
  ( s : has-section Unit (endpoint-join Unit endpoint-join-empty)
          (endpoint-join-inl-empty Unit))
  : endpoint-join-start-condition
  :=
    \ t g →
      let J := endpoint-join Unit endpoint-join-empty in
      let z : J := (t , ((\ _ → unit) , g)) in
      ap J realised-interval (endpoint-join-inl-empty Unit (first s z)) z
        (\ w → first w) (second s z)

#def endpoint-join-end-from-section
  ( s : has-section Unit (endpoint-join endpoint-join-empty Unit)
          (endpoint-join-inr-empty Unit))
  : endpoint-join-end-condition
  :=
    \ t f →
      let J := endpoint-join endpoint-join-empty Unit in
      let z : J := (t , (f , \ _ → unit)) in
      ap J realised-interval (endpoint-join-inr-empty Unit (first s z)) z
        (\ w → first w) (second s z)
```

## Recovering a point in the total type

For any family P over I, suppose that evaluation along a path from a
to t takes P(t) into X. If inserting after evaluation at reflexivity
recovers the original element of P(a), path induction recovers the
entire pair in the total type along every such path.

```rzk
#def recover-total-point-from-path-evaluation
  ( I : U)
  ( a : I)
  ( P : I → U)
  ( X : U)
  ( insert : X → P a)
  ( evaluate : (t : I) → (a = t) → P t → X)
  ( recover : (z : P a) → insert (evaluate a refl z) = z)
  ( b : I)
  ( q : a = b)
  ( w : P b)
  : let lifted : total-type I P := (a , insert (evaluate b q w)) in lifted = (b , w)
  :=
    let T := total-type I P in
    let include : (t : I) → P t → T := \ t z → (t , z) in
    ind-path I a
      (\ t p → (z : P t) → include a (insert (evaluate t p z)) = include t z)
      (\ z → ap (P a) T (insert (evaluate a refl z)) z (include a) (recover z))
      b q w
```

## The two unit criteria

For sufficiency we choose the required path using the coordinate with
empty target, then evaluate the other coordinate on that path. On an
inserted point this returns the given value by computation. For the
other composite we apply the preceding lemma with the endpoint
equivalences of module 81c. Only this step uses function extensionality.

```rzk
#def is-equiv-endpoint-join-inl-empty
  ( funext : FunExt)
  ( start : endpoint-join-start-condition)
  ( X : U)
  : is-equiv X (endpoint-join X endpoint-join-empty) (endpoint-join-inl-empty X)
  :=
    let a := realised-interval-point 0₂ in
    let E := endpoint-join-empty in
    let J := endpoint-join X E in
    let P := endpoint-join-family X E in
    let evaluate : (t : realised-interval) → (a = t) → P t → X := \ t p z → first z p in
    let inverse : J → X := \ (t , z) → evaluate t (start t (second z)) z in
    let at-start := equiv-endpoint-join-family-start funext X E in
    let insert : X → P a := \ x → second (endpoint-join-inl-empty X x) in
    ( (inverse , \ _ → refl)
    , (inverse , \ (t , z) →
        recover-total-point-from-path-evaluation realised-interval a P X insert evaluate
          (second (first (second at-start))) t (start t (second z)) z))

#def is-equiv-endpoint-join-inr-empty
  ( funext : FunExt)
  ( end : endpoint-join-end-condition)
  ( Y : U)
  : is-equiv Y (endpoint-join endpoint-join-empty Y) (endpoint-join-inr-empty Y)
  :=
    let b := realised-interval-point 1₂ in
    let E := endpoint-join-empty in
    let J := endpoint-join E Y in
    let P := endpoint-join-family E Y in
    let evaluate : (t : realised-interval) → (b = t) → P t → Y := \ t p z → second z p in
    let inverse : J → Y := \ (t , z) → evaluate t (end t (first z)) z in
    let at-end := equiv-endpoint-join-family-end funext E Y in
    let insert : Y → P b := \ y → second (endpoint-join-inr-empty Y y) in
    ( (inverse , \ _ → refl)
    , (inverse , \ (t , z) →
        recover-total-point-from-path-evaluation realised-interval b P Y insert evaluate
          (second (first (second at-end))) t (end t (first z)) z))

#def iff-endpoint-join-right-unit
  ( funext : FunExt)
  : iff
      ((X : U) → is-equiv X (endpoint-join X endpoint-join-empty) (endpoint-join-inl-empty X))
      endpoint-join-start-condition
  :=
    ( \ units → endpoint-join-start-from-section (second (units Unit))
    , \ start X → is-equiv-endpoint-join-inl-empty funext start X)

#def iff-endpoint-join-left-unit
  ( funext : FunExt)
  : iff
      ((Y : U) → is-equiv Y (endpoint-join endpoint-join-empty Y) (endpoint-join-inr-empty Y))
      endpoint-join-end-condition
  :=
    ( \ units → endpoint-join-end-from-section (second (units Unit))
    , \ end Y → is-equiv-endpoint-join-inr-empty funext end Y)
```

Both endpoint implications for the realised interval remain open.
The criteria concern the actual inclusions into the total type.
Coherent reassociation and comparison with the ordered simplicial
join in a sound model also remain open. The homotopy pushout in
module 67 has a different construction.
