# Exponentiability and covariant representables

Every cocartesian family `P` with Rezk fibers over `B` is a
dependent retract of the relative comma family
`b ↦ Σ (e : total-type B P), hom B (first e) b`. The inclusion uses
the identity of `b`. The retraction takes the endpoint of a
cocartesian lift of the indicated arrow. The identity law for
cocartesian transport gives the retraction equation.

The comma family is a sum of covariant representables with a
fixed indexing type. The Segal horn condition for
exponentiability is closed under such sums and under dependent
retracts. Consequently, on a fixed Segal base, exponentiability
for all covariant representables is equivalent to exponentiability
for all cocartesian families with Rezk fibers.

```rzk
#lang rzk-1

#def relative-horn-filling-for-mapping-family-retract
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P Q : B → U)
  ( retract : (b : B) → is-retract-of (P b) (Q b))
  ( fill-Q : has-unique-inner-horn-extensions-in-family B (\ b → Q b → S))
  : has-unique-inner-horn-extensions-in-family B (\ b → P b → S)
  :=
    \ alpha boundary →
      let F : Δ² → U := \ p → P (alpha p) → S in
      let G : Δ² → U := \ p → Q (alpha p) → S in
      let mapping-retract : (p : Δ²) → is-retract-of (F p) (G p) :=
        \ p →
          let (i , (r , law)) := retract (alpha p) in
          ( \ f q → f (r q)
          , ( \ g x → g (i x)
            , \ f → eq-htpy funext (P (alpha p)) (\ _ → S) (\ x → f (r (i x))) f
                (\ x → ap (P (alpha p)) S (r (i x)) x f (law x)))) in
      let part : (p : Λ) → G p := \ p → first (mapping-retract p) (boundary p) in
      is-contr-is-retract-of-is-contr
        ((p : Δ²) → F p [Λ p ↦ boundary p])
        ((p : Δ²) → G p [Λ p ↦ part p])
        (is-retract-of-extensions-are-retract-of extext (2 × 2) Δ² (\ p → Λ p) F G mapping-retract boundary)
        (fill-Q alpha part)

#def is-segal-exponentiable-family-retract
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P Q : B → U)
  ( retract : (b : B) → is-retract-of (P b) (Q b))
  ( exponentiable-Q : is-segal-exponentiable-family B Q)
  : is-segal-exponentiable-family B P
  :=
    \ S seg-S → relative-horn-filling-for-mapping-family-retract funext extext B S P Q retract (exponentiable-Q S seg-S)

#def relative-horn-filling-for-mapping-family-of-sum-over-fixed-index
  ( funext : FunExt)
  ( I B S : U)
  ( P : I → B → U)
  ( fill-P : (i : I) → has-unique-inner-horn-extensions-in-family B (\ b → P i b → S))
  : has-unique-inner-horn-extensions-in-family B (\ b → (Σ (i : I) , P i b) → S)
  :=
    \ alpha boundary →
      let F : U := (p : Δ²) → ((Σ (i : I) , P i (alpha p)) → S) [Λ p ↦ boundary p] in
      let Fill : I → U := \ i → (p : Δ²) → (P i (alpha p) → S) [Λ p ↦ \ x → boundary p (i , x)] in
      let split : F → ((i : I) → Fill i) := \ H i p x → H p (i , x) in
      let join : ((i : I) → Fill i) → F := \ H p (i , x) → H i p x in
      is-contr-equiv-is-contr' F ((i : I) → Fill i)
        (split , ((join , \ _ → refl) , (join , \ _ → refl)))
        (weakfunext-funext funext I Fill
          (\ i → fill-P i alpha (\ p x → boundary p (i , x))))

#def is-segal-exponentiable-family-sum-over-fixed-index
  ( funext : FunExt)
  ( I B : U)
  ( P : I → B → U)
  ( exponentiable-P : (i : I) → is-segal-exponentiable-family B (P i))
  : is-segal-exponentiable-family B (\ b → Σ (i : I) , P i b)
  :=
    \ S seg-S → relative-horn-filling-for-mapping-family-of-sum-over-fixed-index funext I B S P
      (\ i → exponentiable-P i S seg-S)

#def is-dependent-retract-of-comma-over-for-cocartesian-family
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  : (b : B) → is-retract-of (P b) (comma-over (total-type B P) B (\ e → first e) b)
  :=
    \ b →
      ( \ x → ((b , x) , id-hom B b)
      , ( \ ((a , x) , u) → cocartesian-transport-in-family B P lifts a b u x
        , cocartesian-transport-identity funext extext B P inner-P rezk-P lifts b))

#def has-segal-exponentiable-covariant-representables
  ( B : U)
  : U
  := (a : B) → is-segal-exponentiable-family B (hom B a)

#def has-segal-exponentiable-cocartesian-families
  ( B : U)
  : U
  :=
    (P : B → U) → is-inner-family B P → ((b : B) → is-rezk (P b)) →
      has-cocartesian-lifts B P → is-segal-exponentiable-family B P

#def is-segal-exponentiable-relative-comma-over-from-representables
  ( funext : FunExt)
  ( A B : U)
  ( f : A → B)
  ( representables : has-segal-exponentiable-covariant-representables B)
  : is-segal-exponentiable-family B (comma-over A B f)
  :=
    is-segal-exponentiable-family-sum-over-fixed-index funext A B
      (\ a → hom B (f a)) (\ a → representables (f a))

#def is-segal-exponentiable-cocartesian-family-from-representables
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( representables : has-segal-exponentiable-covariant-representables B)
  : has-segal-exponentiable-cocartesian-families B
  :=
    \ P inner-P rezk-P lifts →
      let E : U := total-type B P in
      let pi : E → B := \ e → first e in
      is-segal-exponentiable-family-retract funext extext B P (comma-over E B pi)
        (is-dependent-retract-of-comma-over-for-cocartesian-family funext extext B P inner-P rezk-P lifts)
        (is-segal-exponentiable-relative-comma-over-from-representables funext E B pi representables)

#def is-segal-exponentiable-covariant-representables-from-cocartesian-families
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( exponentiable-cocartesian : has-segal-exponentiable-cocartesian-families B)
  : has-segal-exponentiable-covariant-representables B
  :=
    \ a →
      let P : B → U := hom B a in
      let cov-P : is-covariant B P := is-covariant-representable-is-segal B seg-B a in
      let inner-P := is-inner-covariant-family extext B seg-B P cov-P in
      let rezk-P : (b : B) → is-rezk (P b) :=
        \ b → is-rezk-is-discrete extext (P b) (is-discrete-is-covariant B P cov-P b) in
      exponentiable-cocartesian P inner-P rezk-P (has-cocartesian-lifts-covariant-family B P inner-P cov-P)

#def iff-segal-exponentiable-cocartesian-families-and-covariant-representables
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  : iff (has-segal-exponentiable-cocartesian-families B) (has-segal-exponentiable-covariant-representables B)
  :=
    ( \ from-cocartesian a S seg-S alpha boundary → is-segal-exponentiable-covariant-representables-from-cocartesian-families
        extext B seg-B from-cocartesian a S seg-S alpha boundary
    , \ from-representables P inner-P rezk-P lifts S seg-S alpha boundary →
        is-segal-exponentiable-cocartesian-family-from-representables
          funext extext B from-representables P inner-P rezk-P lifts S seg-S alpha boundary)
```
