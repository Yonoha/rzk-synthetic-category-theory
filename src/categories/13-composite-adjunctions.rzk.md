# Units and counits of composite transposing adjunctions

Transposition is composition with the unit followed by the right
functor on arrows. Inverse transposition is the left functor on arrows
followed by the counit. Applying these identities to a composite of
transposition equivalences computes the unit and counit of the
composite adjunction.

```rzk
#lang rzk-1

#def transposition-by-unit
  ( A B : U)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a : A)
  ( b : B)
  ( h : hom B (L a) b)
  : comp-is-segal A segal-A a (R (L a)) (R b)
      (transposing-unit-component A B L R adj a) (ap-hom B A R (L a) b h)
    = first (adj a b) h
  :=
    yon-evid-twice-pointwise B segal-B (L a) (\ k → hom A a (R k))
      (is-covariant-substitution-is-covariant A B (hom A a)
        (is-covariant-representable-is-segal A segal-A a) R)
      (\ k → first (adj a k)) b h

#def inverse-transposition-by-counit
  ( A B : U)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a : A)
  ( b : B)
  ( h : hom A a (R b))
  : comp-is-segal B segal-B (L a) (L (R b)) b
      (ap-hom A B L a (R b) h) (transposing-counit-component A B L R adj b)
    = first (inv-equiv (hom B (L a) b) (hom A a (R b)) (adj a b)) h
  :=
    contra-yon-evid-twice-pointwise A segal-A (R b) (\ k → hom B (L k) b)
      (is-contravariant-substitution-is-contravariant B A (\ k → hom B k b)
        (is-contravariant-representable-is-segal B segal-B b) L)
      (\ k → first (inv-equiv (hom B (L k) b) (hom A k (R b)) (adj k b))) a h

#def inverse-equiv-composite-at
  ( X Y Z : U)
  ( e : Equiv X Y)
  ( f : Equiv Y Z)
  ( z : Z)
  : first (inv-equiv X Z (equiv-comp X Y Z e f)) z
    = first (inv-equiv X Y e) (first (inv-equiv Y Z f) z)
  :=
    let ef : Equiv X Z := equiv-comp X Y Z e f in
    let y : Y := first (inv-equiv Y Z f) z in
    let x : X := first (inv-equiv X Z ef) z in
    let x' : X := first (inv-equiv X Y e) y in
    eq-from-equivalence-image X Z ef x x'
      (zig-zag-concat Z (first ef x) z (first ef x')
        (inv-equiv-cancel' X Z ef z)
        (concat Z (first ef x') (first f y) z
          (ap Y Z (first e x') y (first f) (inv-equiv-cancel' X Y e y))
          (inv-equiv-cancel' Y Z f z)))

#def transposing-counit-of-composite
  ( A B C : U)
  ( segal-B : is-segal B)
  ( segal-C : is-segal C)
  ( L : A → B)
  ( R : B → A)
  ( M : B → C)
  ( S : C → B)
  ( adj-L : is-transposing-adj A B L R)
  ( adj-M : is-transposing-adj B C M S)
  ( c : C)
  : comp-is-segal C segal-C (M (L (R (S c)))) (M (S c)) c
      (ap-hom B C M (L (R (S c))) (S c) (transposing-counit-component A B L R adj-L (S c)))
      (transposing-counit-component B C M S adj-M c)
    = transposing-counit-component A C (\ a → M (L a)) (\ c' → R (S c'))
      (is-transposing-adj-composite A B C L R M S adj-L adj-M) c
  :=
    let X : U := hom C (M (L (R (S c)))) c in
    let Y : U := hom B (L (R (S c))) (S c) in
    let Z : U := hom A (R (S c)) (R (S c)) in
    let eps-L : Y := transposing-counit-component A B L R adj-L (S c) in
    let eps-M : hom C (M (S c)) c := transposing-counit-component B C M S adj-M c in
    let e : Equiv X Y := adj-M (L (R (S c))) c in
    let f : Equiv Y Z := adj-L (R (S c)) (S c) in
    let id : Z := id-hom A (R (S c)) in
    let comp-eps : X := comp-is-segal C segal-C (M (L (R (S c)))) (M (S c)) c
      (ap-hom B C M (L (R (S c))) (S c) eps-L) eps-M in
    zig-zag-concat X comp-eps (first (inv-equiv X Y e) eps-L) (first (inv-equiv X Z (equiv-comp X Y Z e f)) id)
      (inverse-transposition-by-counit B C segal-B segal-C M S adj-M (L (R (S c))) c eps-L)
      (inverse-equiv-composite-at X Y Z e f id)

#def transposing-unit-of-composite
  ( A B C : U)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( M : B → C)
  ( S : C → B)
  ( adj-L : is-transposing-adj A B L R)
  ( adj-M : is-transposing-adj B C M S)
  ( a : A)
  : comp-is-segal A segal-A a (R (L a)) (R (S (M (L a))))
      (transposing-unit-component A B L R adj-L a)
      (ap-hom B A R (L a) (S (M (L a))) (transposing-unit-component B C M S adj-M (L a)))
    = transposing-unit-component A C (\ x → M (L x)) (\ c → R (S c))
      (is-transposing-adj-composite A B C L R M S adj-L adj-M) a
  :=
    transposition-by-unit A B segal-A segal-B L R adj-L a (S (M (L a)))
      (transposing-unit-component B C M S adj-M (L a))
```

## Uniqueness of comparisons

For two right adjoints to a fixed functor, an arrow is the comparison
exactly when it preserves the counit. The dual test uses the unit for
two left adjoints. The proofs use injectivity of transposition.

```rzk
#def right-adjoint-comparison-unique-by-counit
  ( A B : U)
  ( L : A → B)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( R R' : B → A)
  ( adj : is-transposing-adj A B L R)
  ( adj' : is-transposing-adj A B L R')
  ( b : B)
  ( comparison : hom A (R b) (R' b))
  ( compatible :
    comp-is-segal B segal-B (L (R b)) (L (R' b)) b (ap-hom A B L (R b) (R' b) comparison)
      (transposing-counit-component A B L R' adj' b)
    = transposing-counit-component A B L R adj b)
  : comparison = right-adjoint-comparison-component A B L R R' adj adj' b
  :=
    let X : U := hom A (R b) (R' b) in
    let Y : U := hom B (L (R b)) b in
    let transpose : Equiv X Y := inv-equiv Y X (adj' (R b) b) in
    let canonical : X := right-adjoint-comparison-component A B L R R' adj adj' b in
    let eps : Y := transposing-counit-component A B L R adj b in
    let eps' : hom B (L (R' b)) b := transposing-counit-component A B L R' adj' b in
    let compose : X → Y := \ k → comp-is-segal B segal-B (L (R b)) (L (R' b)) b
      (ap-hom A B L (R b) (R' b) k) eps' in
    eq-from-equivalence-image X Y transpose comparison canonical
      (quadruple-concat Y (first transpose comparison) (compose comparison) eps
        (compose canonical) (first transpose canonical)
        (rev Y (compose comparison) (first transpose comparison)
          (inverse-transposition-by-counit A B segal-A segal-B L R' adj' (R b) b comparison))
        compatible
        (rev Y (compose canonical) eps
          (right-adjoint-comparison-preserves-counit A B L segal-A segal-B R R' adj adj' b))
        (inverse-transposition-by-counit A B segal-A segal-B L R' adj' (R b) b canonical))

#def left-adjoint-comparison-unique-by-unit
  ( A B : U)
  ( R : B → A)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( L L' : A → B)
  ( adj : is-transposing-adj A B L R)
  ( adj' : is-transposing-adj A B L' R)
  ( a : A)
  ( comparison : hom B (L a) (L' a))
  ( compatible :
    comp-is-segal A segal-A a (R (L a)) (R (L' a)) (transposing-unit-component A B L R adj a)
      (ap-hom B A R (L a) (L' a) comparison)
    = transposing-unit-component A B L' R adj' a)
  : comparison = left-adjoint-comparison-component A B R L L' adj adj' a
  :=
    let X : U := hom B (L a) (L' a) in
    let Y : U := hom A a (R (L' a)) in
    let transpose : Equiv X Y := adj a (L' a) in
    let canonical : X := left-adjoint-comparison-component A B R L L' adj adj' a in
    let eta' : Y := transposing-unit-component A B L' R adj' a in
    let eta : hom A a (R (L a)) := transposing-unit-component A B L R adj a in
    let compose : X → Y := \ k → comp-is-segal A segal-A a (R (L a)) (R (L' a)) eta
      (ap-hom B A R (L a) (L' a) k) in
    eq-from-equivalence-image X Y transpose comparison canonical
      (quadruple-concat Y (first transpose comparison) (compose comparison) eta'
        (compose canonical) (first transpose canonical)
        (rev Y (compose comparison) (first transpose comparison)
          (transposition-by-unit A B segal-A segal-B L R adj a (L' a) comparison))
        compatible
        (rev Y (compose canonical) eta'
          (left-adjoint-comparison-preserves-unit A B R segal-A segal-B L L' adj adj' a))
        (transposition-by-unit A B segal-A segal-B L R adj a (L' a) canonical))
```

## Whiskering right adjoint comparisons

The naturality of transposition in its target identifies the effect of
applying a right adjoint to a comparison. Whiskering on the other side
uses cancellation of the unchanged equivalence in the composite.

```rzk
#def transposing-adj-postcompose
  ( A B : U)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a : A)
  ( b b' : B)
  ( h : hom B (L a) b)
  ( k : hom B b b')
  : comp-is-segal A segal-A a (R b) (R b') (first (adj a b) h) (ap-hom B A R b b' k)
    = first (adj a b') (comp-is-segal B segal-B (L a) b b' h k)
  :=
    let P : B → U := \ x → hom A a (R x) in
    let mapped : (x : B) → hom B b x → P x :=
      \ x j → first (adj a x) (comp-is-segal B segal-B (L a) b x h j) in
    let compose : P b → P b' := \ z → comp-is-segal A segal-A a (R b) (R b') z (ap-hom B A R b b' k) in
    let identity-image : mapped b (id-hom B b) = first (adj a b) h :=
      ap (hom B (L a) b) (P b) (comp-is-segal B segal-B (L a) b b h (id-hom B b)) h
        (first (adj a b)) (comp-id-is-segal B segal-B (L a) b h) in
    concat (P b') (compose (first (adj a b) h)) (compose (mapped b (id-hom B b))) (mapped b' k)
      (ap (P b) (P b') (first (adj a b) h) (mapped b (id-hom B b)) compose
        (rev (P b) (mapped b (id-hom B b)) (first (adj a b) h) identity-image))
      (yon-evid-twice-pointwise B segal-B b P
        (is-covariant-substitution-is-covariant A B (hom A a)
          (is-covariant-representable-is-segal A segal-A a) R)
        mapped b' k)

#def inverse-transposing-adj-precompose
  ( A B : U)
  ( segal-A : is-segal A)
  ( segal-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a a' : A)
  ( b : B)
  ( k : hom A a' a)
  ( h : hom A a (R b))
  : comp-is-segal B segal-B (L a') (L a) b (ap-hom A B L a' a k)
      (first (inv-equiv (hom B (L a) b) (hom A a (R b)) (adj a b)) h)
    = first (inv-equiv (hom B (L a') b) (hom A a' (R b)) (adj a' b))
        (comp-is-segal A segal-A a' a (R b) k h)
  :=
    let P : A → U := \ x → hom B (L x) b in
    let untranspose : (x : A) → hom A x (R b) → P x :=
      \ x → first (inv-equiv (P x) (hom A x (R b)) (adj x b)) in
    let mapped : (x : A) → hom A x a → P x :=
      \ x j → untranspose x (comp-is-segal A segal-A x a (R b) j h) in
    let compose : P a → P a' := comp-is-segal B segal-B (L a') (L a) b (ap-hom A B L a' a k) in
    let identity-image : mapped a (id-hom A a) = untranspose a h :=
      ap (hom A a (R b)) (P a) (comp-is-segal A segal-A a a (R b) (id-hom A a) h) h
        (untranspose a) (id-comp-is-segal A segal-A a (R b) h) in
    concat (P a') (compose (untranspose a h)) (compose (mapped a (id-hom A a))) (mapped a' k)
      (ap (P a) (P a') (untranspose a h) (mapped a (id-hom A a)) compose
        (rev (P a) (mapped a (id-hom A a)) (untranspose a h) identity-image))
      (contra-yon-evid-twice-pointwise A segal-A a P
        (is-contravariant-substitution-is-contravariant B A (\ x → hom B x b)
          (is-contravariant-representable-is-segal B segal-B b) L)
        mapped a' k)

#section right-composite-whiskering

#variables A B C : U
#variable segal-A : is-segal A
#variable segal-B : is-segal B
#variable L : A → B
#variable M : B → C
#variables R R' : B → A
#variables S S' : C → B
#variable adj-R : is-transposing-adj A B L R
#variable adj-R' : is-transposing-adj A B L R'
#variable adj-S : is-transposing-adj B C M S
#variable adj-S' : is-transposing-adj B C M S'

#def right-composite-comparison-whisker-input
  uses (B L M R R' S adj-R adj-R' adj-S)
  ( c : C)
  : right-adjoint-comparison-component A C (\ a → M (L a)) (\ x → R (S x)) (\ x → R' (S x))
      (is-transposing-adj-composite A B C L R M S adj-R adj-S)
      (is-transposing-adj-composite A B C L R' M S adj-R' adj-S) c
    = right-adjoint-comparison-component A B L R R' adj-R adj-R' (S c)
  :=
    let X : U := hom C (M (L (R (S c)))) c in
    let Y : U := hom B (L (R (S c))) (S c) in
    let Z : U := hom A (R (S c)) (R (S c)) in
    let W : U := hom A (R (S c)) (R' (S c)) in
    let e : Equiv X Y := adj-S (L (R (S c))) c in
    let d : Equiv Y Z := adj-R (R (S c)) (S c) in
    let t : Equiv Y W := adj-R' (R (S c)) (S c) in
    let q : Z := id-hom A (R (S c)) in
    let eps : Y := first (inv-equiv Y Z d) q in
    let inv-comp : X := first (inv-equiv X Z (equiv-comp X Y Z e d)) q in
    let iterated : X := first (inv-equiv X Y e) eps in
    concat W (first t (first e inv-comp)) (first t (first e iterated)) (first t eps)
      (ap X W inv-comp iterated (\ x → first t (first e x)) (inverse-equiv-composite-at X Y Z e d q))
      (ap Y W (first e iterated) eps (first t) (inv-equiv-cancel' X Y e eps))

#def right-composite-comparison-whisker-output
  uses (B L M R S S' adj-R adj-S adj-S' segal-A segal-B)
  ( c : C)
  : right-adjoint-comparison-component A C (\ a → M (L a)) (\ x → R (S x)) (\ x → R (S' x))
      (is-transposing-adj-composite A B C L R M S adj-R adj-S)
      (is-transposing-adj-composite A B C L R M S' adj-R adj-S') c
    = ap-hom B A R (S c) (S' c) (right-adjoint-comparison-component B C M S S' adj-S adj-S' c)
  :=
    let a : A := R (S c) in
    let X : U := hom C (M (L a)) c in
    let Y : U := hom B (L a) (S c) in
    let Y' : U := hom B (L a) (S' c) in
    let Z : U := hom A a a in
    let W : U := hom A a (R (S' c)) in
    let e : Equiv X Y := adj-S (L a) c in
    let d : Equiv Y Z := adj-R a (S c) in
    let e' : Equiv X Y' := adj-S' (L a) c in
    let t : Equiv Y' W := adj-R a (S' c) in
    let q : Z := id-hom A a in
    let eps : Y := first (inv-equiv Y Z d) q in
    let inv-comp : X := first (inv-equiv X Z (equiv-comp X Y Z e d)) q in
    let iterated : X := first (inv-equiv X Y e) eps in
    let s : hom B (S c) (S' c) := right-adjoint-comparison-component B C M S S' adj-S adj-S' c in
    let Rs : hom A a (R (S' c)) := ap-hom B A R (S c) (S' c) s in
    let post : Y' := comp-is-segal B segal-B (L a) (S c) (S' c) eps s in
    let pre : W := comp-is-segal A segal-A a a (R (S' c)) (first d eps) Rs in
    quadruple-concat W (first t (first e' inv-comp)) (first t (first e' iterated)) (first t post) pre Rs
      (ap X W inv-comp iterated (\ x → first t (first e' x)) (inverse-equiv-composite-at X Y Z e d q))
      (ap Y' W (first e' iterated) post (first t)
        (rev Y' post (first e' iterated)
          (right-adjoint-comparison-postcompose B C M segal-B S S' adj-S adj-S' (L a) c eps)))
      (rev W pre (first t post) (transposing-adj-postcompose A B segal-A segal-B L R adj-R a (S c) (S' c) eps s))
      (concat W pre (comp-is-segal A segal-A a a (R (S' c)) q Rs) Rs
        (ap Z W (first d eps) q (\ j → comp-is-segal A segal-A a a (R (S' c)) j Rs)
          (inv-equiv-cancel' Y Z d q))
        (id-comp-is-segal A segal-A a (R (S' c)) Rs))

#end right-composite-whiskering
```

## Whiskering left adjoint comparisons

For left adjoints the unchanged transposition cancels on the opposite
side. Naturality of inverse transposition gives the comparison after
applying a left adjoint to the arrow.

```rzk
#section left-composite-whiskering

#variables A B C : U
#variable segal-B : is-segal B
#variable segal-C : is-segal C
#variables L L' : A → B
#variables M M' : B → C
#variable R : B → A
#variable S : C → B
#variable adj-L : is-transposing-adj A B L R
#variable adj-L' : is-transposing-adj A B L' R
#variable adj-M : is-transposing-adj B C M S
#variable adj-M' : is-transposing-adj B C M' S

#def left-composite-comparison-whisker-input
  uses (B L M M' R S adj-L adj-M adj-M')
  ( a : A)
  : left-adjoint-comparison-component A C (\ c → R (S c)) (\ x → M (L x)) (\ x → M' (L x))
      (is-transposing-adj-composite A B C L R M S adj-L adj-M)
      (is-transposing-adj-composite A B C L R M' S adj-L adj-M') a
    = left-adjoint-comparison-component B C S M M' adj-M adj-M' (L a)
  :=
    let c : C := M' (L a) in
    let X : U := hom C (M (L a)) c in
    let Y : U := hom B (L a) (S c) in
    let Z : U := hom A a (R (S c)) in
    let W : U := hom C c c in
    let e : Equiv X Y := adj-M (L a) c in
    let d : Equiv Y Z := adj-L a (S c) in
    let t : Equiv W Y := adj-M' (L a) c in
    let q : W := id-hom C c in
    let eta : Y := first t q in
    let z : Z := first d eta in
    let inv-comp : X := first (inv-equiv X Z (equiv-comp X Y Z e d)) z in
    let iterated : X := first (inv-equiv X Y e) (first (inv-equiv Y Z d) z) in
    concat X inv-comp iterated (first (inv-equiv X Y e) eta)
      (inverse-equiv-composite-at X Y Z e d z)
      (ap Y X (first (inv-equiv Y Z d) z) eta (first (inv-equiv X Y e)) (inv-equiv-cancel Y Z d eta))

#def left-composite-comparison-whisker-output
  uses (B L L' M R S adj-L adj-L' adj-M segal-B segal-C)
  ( a : A)
  : left-adjoint-comparison-component A C (\ c → R (S c)) (\ x → M (L x)) (\ x → M (L' x))
      (is-transposing-adj-composite A B C L R M S adj-L adj-M)
      (is-transposing-adj-composite A B C L' R M S adj-L' adj-M) a
    = ap-hom B C M (L a) (L' a) (left-adjoint-comparison-component A B R L L' adj-L adj-L' a)
  :=
    let c : C := M (L' a) in
    let X : U := hom C (M (L a)) c in
    let Y : U := hom B (L a) (S c) in
    let Y' : U := hom B (L' a) (S c) in
    let Z : U := hom A a (R (S c)) in
    let W : U := hom C c c in
    let e : Equiv X Y := adj-M (L a) c in
    let e' : Equiv W Y' := adj-M (L' a) c in
    let d : Equiv Y Z := adj-L a (S c) in
    let d' : Equiv Y' Z := adj-L' a (S c) in
    let q : W := id-hom C c in
    let eta : Y' := first e' q in
    let z : Z := first d' eta in
    let inv-comp : X := first (inv-equiv X Z (equiv-comp X Y Z e d)) z in
    let iterated : X := first (inv-equiv X Y e) (first (inv-equiv Y Z d) z) in
    let k : hom B (L a) (L' a) := left-adjoint-comparison-component A B R L L' adj-L adj-L' a in
    let Mk : X := ap-hom B C M (L a) (L' a) k in
    let pre : Y := comp-is-segal B segal-B (L a) (L' a) (S c) k eta in
    let post : X := comp-is-segal C segal-C (M (L a)) c c Mk (first (inv-equiv W Y' e') eta) in
    quadruple-concat X inv-comp iterated (first (inv-equiv X Y e) pre) post Mk
      (inverse-equiv-composite-at X Y Z e d z)
      (ap Y X (first (inv-equiv Y Z d) z) pre (first (inv-equiv X Y e))
        (rev Y pre (first (inv-equiv Y Z d) z)
          (left-adjoint-comparison-precompose A B R segal-B L L' adj-L adj-L' a (S c) eta)))
      (rev X post (first (inv-equiv X Y e) pre)
        (inverse-transposing-adj-precompose B C segal-B segal-C M S adj-M (L' a) (L a) c k eta))
      (concat X post (comp-is-segal C segal-C (M (L a)) c c Mk q) Mk
        (ap W X (first (inv-equiv W Y' e') eta) q (comp-is-segal C segal-C (M (L a)) c c Mk)
          (inv-equiv-cancel W Y' e' q))
        (comp-id-is-segal C segal-C (M (L a)) c Mk))

#end left-composite-whiskering
```
