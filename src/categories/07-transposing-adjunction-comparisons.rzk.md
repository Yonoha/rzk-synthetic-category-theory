# Comparing transposing adjunctions

Composing transposition equivalences gives the transposing adjunction
for a composite. We compare two right adjoints to a fixed left adjoint
by evaluating the induced map of representable families at the identity.

```rzk
#lang rzk-1

#def is-transposing-adj-identity
  ( A : U)
  : is-transposing-adj A A (identity A) (identity A)
  := \ a b → equiv-identity (hom A a b)

#def is-transposing-adj-composite
  ( A B C : U)
  ( L : A → B)
  ( R : B → A)
  ( M : B → C)
  ( S : C → B)
  ( L-adjoint : is-transposing-adj A B L R)
  ( M-adjoint : is-transposing-adj B C M S)
  : is-transposing-adj A C (\ a → M (L a)) (\ c → R (S c))
  :=
    \ a c → equiv-comp (hom C (M (L a)) c) (hom B (L a) (S c)) (hom A a (R (S c)))
      (M-adjoint (L a) c) (L-adjoint a (S c))

#section compare-right-adjoints

#variables A B : U
#variable L : A → B
#variable is-segal-A : is-segal A
#variables R R' : B → A
#variable adj : is-transposing-adj A B L R
#variable adj' : is-transposing-adj A B L R'

#def equiv-hom-right-adjoint-comparison uses (L adj adj')
  ( a : A)
  ( b : B)
  : Equiv (hom A a (R b)) (hom A a (R' b))
  :=
    equiv-comp (hom A a (R b)) (hom B (L a) b) (hom A a (R' b))
      (inv-equiv (hom B (L a) b) (hom A a (R b)) (adj a b))
      (adj' a b)

#def right-adjoint-comparison-component uses (L adj adj')
  ( b : B)
  : hom A (R b) (R' b)
  := first (equiv-hom-right-adjoint-comparison (R b) b) (id-hom A (R b))

#def right-adjoint-comparison uses (L adj adj')
  : hom (B → A) R R'
  := \ t b → right-adjoint-comparison-component b t

#def right-adjoint-comparison-postcompose uses (L is-segal-A adj adj')
  ( a : A)
  ( b : B)
  ( h : hom A a (R b))
  : comp-is-segal A is-segal-A a (R b) (R' b) h (right-adjoint-comparison-component b)
    = first (equiv-hom-right-adjoint-comparison a b) h
  :=
    contra-yon-evid-twice-pointwise A is-segal-A (R b) (\ x → hom A x (R' b))
      (is-contravariant-representable-is-segal A is-segal-A (R' b))
      (\ x → first (equiv-hom-right-adjoint-comparison x b)) a h

#end compare-right-adjoints

#def eq-natural-transformations-from-components
  ( funext : FunExt)
  ( X Y : U)
  ( f g : X → Y)
  ( α β : hom (X → Y) f g)
  ( equal-components : (x : X) →
    ev-components-nat-trans X (\ _ → Y) f g α x
    = ev-components-nat-trans X (\ _ → Y) f g β x)
  : α = β
  :=
    let transformations : U := hom (X → Y) f g in
    let components : U := (x : X) → hom Y (f x) (g x) in
    let evaluate : Equiv transformations components := equiv-components-nat-trans X (\ _ → Y) f g in
    let assemble : components → transformations :=
      first (inv-equiv transformations components evaluate) in
    concat transformations α (assemble (first evaluate α)) β
      (rev transformations (assemble (first evaluate α)) α
        (inv-equiv-cancel transformations components evaluate α))
      (concat transformations (assemble (first evaluate α)) (assemble (first evaluate β)) β
        (ap components transformations (first evaluate α) (first evaluate β) assemble
          (eq-htpy funext X (\ x → hom Y (f x) (g x))
            (first evaluate α) (first evaluate β) equal-components))
        (inv-equiv-cancel transformations components evaluate β))
```


## Identities and composition of right-adjoint comparisons

The comparison of a transposition with itself is the identity. For
three transpositions the middle equivalence cancels, so composing the
two comparisons gives the direct comparison.

```rzk
#def right-adjoint-comparison-component-identity
  ( A B : U)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( b : B)
  : right-adjoint-comparison-component A B L R R adj adj b = id-hom A (R b)
  :=
    inv-equiv-cancel' (hom B (L (R b)) b) (hom A (R b) (R b))
      (adj (R b) b) (id-hom A (R b))

#def right-adjoint-comparison-identity
  ( funext : FunExt)
  ( A B : U)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  : right-adjoint-comparison A B L R R adj adj = id-hom (B → A) R
  :=
    eq-natural-transformations-from-components funext B A R R
      (right-adjoint-comparison A B L R R adj adj) (id-hom (B → A) R)
      (right-adjoint-comparison-component-identity A B L R adj)

#def right-adjoint-comparison-component-composite
  ( A B : U)
  ( L : A → B)
  ( is-segal-A : is-segal A)
  ( R₀ R₁ R₂ : B → A)
  ( adj₀ : is-transposing-adj A B L R₀)
  ( adj₁ : is-transposing-adj A B L R₁)
  ( adj₂ : is-transposing-adj A B L R₂)
  ( b : B)
  : comp-is-segal A is-segal-A (R₀ b) (R₁ b) (R₂ b)
      (right-adjoint-comparison-component A B L R₀ R₁ adj₀ adj₁ b)
      (right-adjoint-comparison-component A B L R₁ R₂ adj₁ adj₂ b)
    = right-adjoint-comparison-component A B L R₀ R₂ adj₀ adj₂ b
  :=
    let from-first : hom B (L (R₀ b)) b :=
      first (inv-equiv (hom B (L (R₀ b)) b) (hom A (R₀ b) (R₀ b)) (adj₀ (R₀ b) b))
        (id-hom A (R₀ b)) in
    let to-second : hom A (R₀ b) (R₁ b) := first (adj₁ (R₀ b) b) from-first in
    let to-third : hom A (R₁ b) (R₂ b) :=
      right-adjoint-comparison-component A B L R₁ R₂ adj₁ adj₂ b in
    let from-second : hom B (L (R₀ b)) b :=
      first (inv-equiv (hom B (L (R₀ b)) b) (hom A (R₀ b) (R₁ b)) (adj₁ (R₀ b) b))
        to-second in
    concat (hom A (R₀ b) (R₂ b))
      (comp-is-segal A is-segal-A (R₀ b) (R₁ b) (R₂ b) to-second to-third)
      (first (adj₂ (R₀ b) b) from-second)
      (first (adj₂ (R₀ b) b) from-first)
      (right-adjoint-comparison-postcompose A B L is-segal-A R₁ R₂ adj₁ adj₂ (R₀ b) b to-second)
      ( ap (hom B (L (R₀ b)) b) (hom A (R₀ b) (R₂ b))
        from-second from-first (first (adj₂ (R₀ b) b))
        ( inv-equiv-cancel (hom B (L (R₀ b)) b) (hom A (R₀ b) (R₁ b))
          (adj₁ (R₀ b) b) from-first))

#def right-adjoint-comparison-composite
  ( funext : FunExt)
  ( A B : U)
  ( L : A → B)
  ( is-segal-A : is-segal A)
  ( R₀ R₁ R₂ : B → A)
  ( adj₀ : is-transposing-adj A B L R₀)
  ( adj₁ : is-transposing-adj A B L R₁)
  ( adj₂ : is-transposing-adj A B L R₂)
  : vertical-comp-nat-trans B (\ _ → A) (\ _ → is-segal-A) R₀ R₁ R₂
      (right-adjoint-comparison A B L R₀ R₁ adj₀ adj₁)
      (right-adjoint-comparison A B L R₁ R₂ adj₁ adj₂)
    = right-adjoint-comparison A B L R₀ R₂ adj₀ adj₂
  :=
    let first-comparison : hom (B → A) R₀ R₁ := right-adjoint-comparison A B L R₀ R₁ adj₀ adj₁ in
    let second-comparison : hom (B → A) R₁ R₂ := right-adjoint-comparison A B L R₁ R₂ adj₁ adj₂ in
    eq-natural-transformations-from-components funext B A R₀ R₂
      (vertical-comp-nat-trans B (\ _ → A) (\ _ → is-segal-A) R₀ R₁ R₂
        first-comparison second-comparison)
      (right-adjoint-comparison A B L R₀ R₂ adj₀ adj₂)
      (right-adjoint-comparison-component-composite A B L is-segal-A R₀ R₁ R₂ adj₀ adj₁ adj₂)
```


## Left-adjoint comparisons

For left adjoints the induced map goes in the opposite direction on hom
types with fixed target. Covariant Yoneda recovers its precomposition
arrow, which has the same identity and composition laws.

```rzk
#section compare-left-adjoints

#variables A B : U
#variable R : B → A
#variable is-segal-B : is-segal B
#variables L L' : A → B
#variable adj : is-transposing-adj A B L R
#variable adj' : is-transposing-adj A B L' R

#def equiv-hom-left-adjoint-comparison uses (R adj adj')
  ( a : A)
  ( b : B)
  : Equiv (hom B (L' a) b) (hom B (L a) b)
  :=
    equiv-comp (hom B (L' a) b) (hom A a (R b)) (hom B (L a) b)
      (adj' a b)
      (inv-equiv (hom B (L a) b) (hom A a (R b)) (adj a b))

#def left-adjoint-comparison-component uses (R adj adj')
  ( a : A)
  : hom B (L a) (L' a)
  := first (equiv-hom-left-adjoint-comparison a (L' a)) (id-hom B (L' a))

#def left-adjoint-comparison uses (R adj adj')
  : hom (A → B) L L'
  := \ t a → left-adjoint-comparison-component a t

#def left-adjoint-comparison-precompose uses (R is-segal-B adj adj')
  ( a : A)
  ( b : B)
  ( h : hom B (L' a) b)
  : comp-is-segal B is-segal-B (L a) (L' a) b (left-adjoint-comparison-component a) h
    = first (equiv-hom-left-adjoint-comparison a b) h
  :=
    yon-evid-twice-pointwise B is-segal-B (L' a) (hom B (L a))
      (is-covariant-representable-is-segal B is-segal-B (L a))
      (\ x → first (equiv-hom-left-adjoint-comparison a x)) b h

#end compare-left-adjoints

#def left-adjoint-comparison-component-identity
  ( A B : U)
  ( R : B → A)
  ( L : A → B)
  ( adj : is-transposing-adj A B L R)
  ( a : A)
  : left-adjoint-comparison-component A B R L L adj adj a = id-hom B (L a)
  :=
    inv-equiv-cancel (hom B (L a) (L a)) (hom A a (R (L a)))
      (adj a (L a)) (id-hom B (L a))

#def left-adjoint-comparison-identity
  ( funext : FunExt)
  ( A B : U)
  ( R : B → A)
  ( L : A → B)
  ( adj : is-transposing-adj A B L R)
  : left-adjoint-comparison A B R L L adj adj = id-hom (A → B) L
  :=
    eq-natural-transformations-from-components funext A B L L
      (left-adjoint-comparison A B R L L adj adj) (id-hom (A → B) L)
      (left-adjoint-comparison-component-identity A B R L adj)

#def left-adjoint-comparison-component-composite
  ( A B : U)
  ( R : B → A)
  ( is-segal-B : is-segal B)
  ( L₀ L₁ L₂ : A → B)
  ( adj₀ : is-transposing-adj A B L₀ R)
  ( adj₁ : is-transposing-adj A B L₁ R)
  ( adj₂ : is-transposing-adj A B L₂ R)
  ( a : A)
  : comp-is-segal B is-segal-B (L₀ a) (L₁ a) (L₂ a)
      (left-adjoint-comparison-component A B R L₀ L₁ adj₀ adj₁ a)
      (left-adjoint-comparison-component A B R L₁ L₂ adj₁ adj₂ a)
    = left-adjoint-comparison-component A B R L₀ L₂ adj₀ adj₂ a
  :=
    let transposed-identity : hom A a (R (L₂ a)) :=
      first (adj₂ a (L₂ a)) (id-hom B (L₂ a)) in
    let from-second : hom B (L₁ a) (L₂ a) :=
      left-adjoint-comparison-component A B R L₁ L₂ adj₁ adj₂ a in
    let from-first : hom B (L₀ a) (L₁ a) :=
      left-adjoint-comparison-component A B R L₀ L₁ adj₀ adj₁ a in
    let untranspose : hom A a (R (L₂ a)) → hom B (L₀ a) (L₂ a) :=
      first (inv-equiv (hom B (L₀ a) (L₂ a)) (hom A a (R (L₂ a))) (adj₀ a (L₂ a))) in
    concat (hom B (L₀ a) (L₂ a))
      (comp-is-segal B is-segal-B (L₀ a) (L₁ a) (L₂ a) from-first from-second)
      (untranspose (first (adj₁ a (L₂ a)) from-second))
      (untranspose transposed-identity)
      (left-adjoint-comparison-precompose A B R is-segal-B L₀ L₁ adj₀ adj₁ a (L₂ a) from-second)
      ( ap (hom A a (R (L₂ a))) (hom B (L₀ a) (L₂ a))
        (first (adj₁ a (L₂ a)) from-second) transposed-identity untranspose
        ( inv-equiv-cancel' (hom B (L₁ a) (L₂ a)) (hom A a (R (L₂ a)))
          (adj₁ a (L₂ a)) transposed-identity))

#def left-adjoint-comparison-composite
  ( funext : FunExt)
  ( A B : U)
  ( R : B → A)
  ( is-segal-B : is-segal B)
  ( L₀ L₁ L₂ : A → B)
  ( adj₀ : is-transposing-adj A B L₀ R)
  ( adj₁ : is-transposing-adj A B L₁ R)
  ( adj₂ : is-transposing-adj A B L₂ R)
  : vertical-comp-nat-trans A (\ _ → B) (\ _ → is-segal-B) L₀ L₁ L₂
      (left-adjoint-comparison A B R L₀ L₁ adj₀ adj₁)
      (left-adjoint-comparison A B R L₁ L₂ adj₁ adj₂)
    = left-adjoint-comparison A B R L₀ L₂ adj₀ adj₂
  :=
    let first-comparison : hom (A → B) L₀ L₁ := left-adjoint-comparison A B R L₀ L₁ adj₀ adj₁ in
    let second-comparison : hom (A → B) L₁ L₂ := left-adjoint-comparison A B R L₁ L₂ adj₁ adj₂ in
    eq-natural-transformations-from-components funext A B L₀ L₂
      (vertical-comp-nat-trans A (\ _ → B) (\ _ → is-segal-B) L₀ L₁ L₂
        first-comparison second-comparison)
      (left-adjoint-comparison A B R L₀ L₂ adj₀ adj₂)
      (left-adjoint-comparison-component-composite A B R is-segal-B L₀ L₁ L₂ adj₀ adj₁ adj₂)
```


## The comparisons are natural isomorphisms

Every component has the reverse comparison as an inverse, by the
identity and composition laws. The pointwise criterion for natural
isomorphisms applies in both directions.

```rzk
#def is-iso-right-adjoint-comparison
  ( funext : FunExt)
  ( A B : U)
  ( L : A → B)
  ( is-segal-A : is-segal A)
  ( R R' : B → A)
  ( adj : is-transposing-adj A B L R)
  ( adj' : is-transposing-adj A B L R')
  : is-iso-arrow (B → A) (is-segal-function-type funext B (\ _ → A) (\ _ → is-segal-A))
      R R' (right-adjoint-comparison A B L R R' adj adj')
  :=
    second (iff-is-iso-pointwise-is-iso funext B (\ _ → A) (\ _ → is-segal-A)
      R R' (right-adjoint-comparison A B L R R' adj adj'))
      ( \ b →
        let forward : hom A (R b) (R' b) := right-adjoint-comparison-component A B L R R' adj adj' b in
        let backward : hom A (R' b) (R b) := right-adjoint-comparison-component A B L R' R adj' adj b in
        ( ( backward
          , concat (hom A (R b) (R b))
              (comp-is-segal A is-segal-A (R b) (R' b) (R b) forward backward)
              (right-adjoint-comparison-component A B L R R adj adj b) (id-hom A (R b))
              (right-adjoint-comparison-component-composite A B L is-segal-A R R' R adj adj' adj b)
              (right-adjoint-comparison-component-identity A B L R adj b))
        , ( backward
          , concat (hom A (R' b) (R' b))
              (comp-is-segal A is-segal-A (R' b) (R b) (R' b) backward forward)
              (right-adjoint-comparison-component A B L R' R' adj' adj' b) (id-hom A (R' b))
              (right-adjoint-comparison-component-composite A B L is-segal-A R' R R' adj' adj adj' b)
              (right-adjoint-comparison-component-identity A B L R' adj' b))))

#def is-iso-left-adjoint-comparison
  ( funext : FunExt)
  ( A B : U)
  ( R : B → A)
  ( is-segal-B : is-segal B)
  ( L L' : A → B)
  ( adj : is-transposing-adj A B L R)
  ( adj' : is-transposing-adj A B L' R)
  : is-iso-arrow (A → B) (is-segal-function-type funext A (\ _ → B) (\ _ → is-segal-B))
      L L' (left-adjoint-comparison A B R L L' adj adj')
  :=
    second (iff-is-iso-pointwise-is-iso funext A (\ _ → B) (\ _ → is-segal-B)
      L L' (left-adjoint-comparison A B R L L' adj adj'))
      ( \ a →
        let forward : hom B (L a) (L' a) := left-adjoint-comparison-component A B R L L' adj adj' a in
        let backward : hom B (L' a) (L a) := left-adjoint-comparison-component A B R L' L adj' adj a in
        ( ( backward
          , concat (hom B (L a) (L a))
              (comp-is-segal B is-segal-B (L a) (L' a) (L a) forward backward)
              (left-adjoint-comparison-component A B R L L adj adj a) (id-hom B (L a))
              (left-adjoint-comparison-component-composite A B R is-segal-B L L' L adj adj' adj a)
              (left-adjoint-comparison-component-identity A B R L adj a))
        , ( backward
          , concat (hom B (L' a) (L' a))
              (comp-is-segal B is-segal-B (L' a) (L a) (L' a) backward forward)
              (left-adjoint-comparison-component A B R L' L' adj' adj' a) (id-hom B (L' a))
              (left-adjoint-comparison-component-composite A B R is-segal-B L' L L' adj' adj adj' a)
              (left-adjoint-comparison-component-identity A B R L' adj' a))))
```


## Compatibility with units and counits

The right-adjoint comparison intertwines the counits, and the
left-adjoint comparison intertwines the units. The two equalities
characterize the directions of the comparisons.

```rzk
#def transposing-counit-component
  ( A B : U)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( b : B)
  : hom B (L (R b)) b
  :=
    first (inv-equiv (hom B (L (R b)) b) (hom A (R b) (R b)) (adj (R b) b))
      (id-hom A (R b))

#def right-adjoint-comparison-preserves-counit
  ( A B : U)
  ( L : A → B)
  ( is-segal-A : is-segal A)
  ( is-segal-B : is-segal B)
  ( R R' : B → A)
  ( adj : is-transposing-adj A B L R)
  ( adj' : is-transposing-adj A B L R')
  ( b : B)
  : comp-is-segal B is-segal-B (L (R b)) (L (R' b)) b
      (ap-hom A B L (R b) (R' b) (right-adjoint-comparison-component A B L R R' adj adj' b))
      (transposing-counit-component A B L R' adj' b)
    = transposing-counit-component A B L R adj b
  :=
    let counit : hom B (L (R b)) b := transposing-counit-component A B L R adj b in
    let counit' : hom B (L (R' b)) b := transposing-counit-component A B L R' adj' b in
    let cmp : hom A (R b) (R' b) := right-adjoint-comparison-component A B L R R' adj adj' b in
    let untranspose : (a : A) → hom A a (R' b) → hom B (L a) b :=
      \ a → first (inv-equiv (hom B (L a) b) (hom A a (R' b)) (adj' a b)) in
    concat (hom B (L (R b)) b)
      (comp-is-segal B is-segal-B (L (R b)) (L (R' b)) b
        (ap-hom A B L (R b) (R' b) cmp) counit')
      (untranspose (R b) cmp) counit
      ( contra-yon-evid-twice-pointwise A is-segal-A (R' b) (\ a → hom B (L a) b)
        ( is-contravariant-substitution-is-contravariant B A (\ y → hom B y b)
          (is-contravariant-representable-is-segal B is-segal-B b) L)
        untranspose (R b) cmp)
      (inv-equiv-cancel (hom B (L (R b)) b) (hom A (R b) (R' b)) (adj' (R b) b) counit)

#def transposing-unit-component
  ( A B : U)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a : A)
  : hom A a (R (L a))
  := first (adj a (L a)) (id-hom B (L a))

#def left-adjoint-comparison-preserves-unit
  ( A B : U)
  ( R : B → A)
  ( is-segal-A : is-segal A)
  ( is-segal-B : is-segal B)
  ( L L' : A → B)
  ( adj : is-transposing-adj A B L R)
  ( adj' : is-transposing-adj A B L' R)
  ( a : A)
  : comp-is-segal A is-segal-A a (R (L a)) (R (L' a))
      (transposing-unit-component A B L R adj a)
      (ap-hom B A R (L a) (L' a) (left-adjoint-comparison-component A B R L L' adj adj' a))
    = transposing-unit-component A B L' R adj' a
  :=
    let eta : hom A a (R (L a)) := transposing-unit-component A B L R adj a in
    let eta' : hom A a (R (L' a)) := transposing-unit-component A B L' R adj' a in
    let cmp : hom B (L a) (L' a) := left-adjoint-comparison-component A B R L L' adj adj' a in
    concat (hom A a (R (L' a)))
      (comp-is-segal A is-segal-A a (R (L a)) (R (L' a)) eta
        (ap-hom B A R (L a) (L' a) cmp))
      (first (adj a (L' a)) cmp) eta'
      ( yon-evid-twice-pointwise B is-segal-B (L a) (\ b → hom A a (R b))
        ( is-covariant-substitution-is-covariant A B (hom A a)
          (is-covariant-representable-is-segal A is-segal-A a) R)
        (\ b → first (adj a b)) (L' a) cmp)
      (inv-equiv-cancel' (hom B (L a) (L' a)) (hom A a (R (L' a))) (adj a (L' a)) eta')
```
