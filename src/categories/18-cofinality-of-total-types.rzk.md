# Cofinality of maps between total types

On a fixed base, a map that is initial or final on every fiber is
initial or final on the total type. Restriction in a covariant or
contravariant family is the product of the restrictions on its fibers.

For a change of base, the comma type of the map between total types
can instead be assembled from dependent arrow types over the comma
type of the map of bases. Cartesian or cocartesian lifts identify its
fibers with slices or coslices. These have an identity as terminal or
initial object, supplying the weak contractibility input to Quillen A.
The base-change cases use pullbacks presented by substitution of type
families. The proof of
[Gratzer–Weinberger–Buchholtz, v4, Theorem 5.26](https://arxiv.org/pdf/2501.13229v4#page=34)
identifies the same slice and coslice fibers of the comma type. Here
weak contractibility is expressed by restriction of constant sections
as in the preceding Quillen A module, while their statement uses
groupoid completion and pullbacks of crisp functors.
The cone and cocone comparison specializes cofinality invariance
to these total types. See also
[Cisinski–Cnossen–Walde, Section 13.1](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/cofinality-and-pointwise-kan-extensions/index.html).

```rzk
#lang rzk-1

#def is-initial-total-map-from-fibers
  ( funext : FunExt)
  ( B : U)
  ( P Q : B → U)
  ( f : (b : B) → P b → Q b)
  ( initial-f : (b : B) → is-initial-functor (P b) (Q b) (f b))
  : is-initial-functor (total-type B P) (total-type B Q) (total-map B P Q f)
  :=
    \ T cov-T →
      let sections : U := (e : total-type B Q) → T e in
      let local-sections : U := (b : B) → (y : Q b) → T (b , y) in
      let local-restricted : U := (b : B) → (x : P b) → T (b , f b x) in
      let restricted : U := (e : total-type B P) → T (total-map B P Q f e) in
      second
        (equiv-triple-comp sections local-sections local-restricted restricted
          (equiv-dependent-curry B Q (\ b y → T (b , y)))
          (equiv-function-equiv-family funext B (\ b → (y : Q b) → T (b , y)) (\ b → (x : P b) → T (b , f b x))
            (\ b →
              let i : Q b → total-type B Q := \ y → (b , y) in
              (restrict-sections (P b) (Q b) (f b) (\ y → T (i y))
              , initial-f b (\ y → T (i y))
                (is-covariant-substitution-is-covariant (total-type B Q) (Q b) T cov-T i))))
          (inv-equiv restricted local-restricted (equiv-dependent-curry B P (\ b x → T (b , f b x)))))

#def is-final-total-map-from-fibers
  ( funext : FunExt)
  ( B : U)
  ( P Q : B → U)
  ( f : (b : B) → P b → Q b)
  ( final-f : (b : B) → is-final-functor (P b) (Q b) (f b))
  : is-final-functor (total-type B P) (total-type B Q) (total-map B P Q f)
  :=
    \ T contra-T →
      let sections : U := (e : total-type B Q) → T e in
      let local-sections : U := (b : B) → (y : Q b) → T (b , y) in
      let local-restricted : U := (b : B) → (x : P b) → T (b , f b x) in
      let restricted : U := (e : total-type B P) → T (total-map B P Q f e) in
      second
        (equiv-triple-comp sections local-sections local-restricted restricted
          (equiv-dependent-curry B Q (\ b y → T (b , y)))
          (equiv-function-equiv-family funext B (\ b → (y : Q b) → T (b , y)) (\ b → (x : P b) → T (b , f b x))
            (\ b →
              let i : Q b → total-type B Q := \ y → (b , y) in
              (restrict-sections (P b) (Q b) (f b) (\ y → T (i y))
              , final-f b (\ y → T (i y))
                (is-contravariant-substitution-is-contravariant (total-type B Q) (Q b) T contra-T i))))
          (inv-equiv restricted local-restricted (equiv-dependent-curry B P (\ b x → T (b , f b x)))))

#def is-equiv-precompose-with-equivalence
  ( funext : FunExt)
  ( A B S : U)
  ( e : Equiv A B)
  : is-equiv (B → S) (A → S) (\ k a → k (first e a))
  :=
    let f : A → B := first e in
    let g : B → A := first (inv-equiv A B e) in
    ( ( (\ k b → k (g b))
      , \ k → eq-htpy funext B (\ _ → S) (\ b → k (f (g b))) k
          (\ b → ap B S (f (g b)) b k (inv-equiv-cancel' A B e b)))
    , ( (\ k b → k (g b))
      , \ k → eq-htpy funext A (\ _ → S) (\ a → k (g (f a))) k
          (\ a → ap A S (g (f a)) a k (inv-equiv-cancel A B e a))))

#def is-weakly-contractible-from-equivalence
  ( funext : FunExt)
  ( A B : U)
  ( e : Equiv A B)
  ( weak-B : is-weakly-contractible B)
  : is-weakly-contractible A
  :=
    \ S discrete-S → is-equiv-comp S (B → S) (A → S) (constant B S) (weak-B S discrete-S)
      (\ k a → k (first e a)) (is-equiv-precompose-with-equivalence funext A B S e)

#def is-weakly-contractible-total-from-base-and-fibers
  ( funext : FunExt)
  ( B : U)
  ( P : B → U)
  ( weak-B : is-weakly-contractible B)
  ( weak-P : (b : B) → is-weakly-contractible (P b))
  : is-weakly-contractible (total-type B P)
  :=
    \ S discrete-S →
      let functions : U := total-type B P → S in
      let curried : U := (b : B) → P b → S in
      second (equiv-triple-comp S (B → S) curried functions
        (constant B S , weak-B S discrete-S)
        (equiv-function-equiv-family funext B (\ _ → S) (\ b → P b → S)
          (\ b → (constant (P b) S , weak-P b S discrete-S)))
        (inv-equiv functions curried (equiv-dependent-curry B P (\ _ _ → S))))

#section cofinal-base-change

#variables A B : U
#variable g : A → B
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P

#def total-base-change uses (B g P)
  : total-type A (\ a → P (g a)) → total-type B P
  := \ (a , x) → (g a , x)

#def equiv-comma-over-total-base-change uses (g P)
  ( b : B)
  ( y : P b)
  : Equiv (comma-over (total-type A (\ a → P (g a))) (total-type B P) total-base-change (b , y))
      (Σ ((a , u) : comma-over A B g b) , Σ (x : P (g a)) , dhom B (g a) b u P x y)
  :=
    ( \ ((a , x) , h) → ((a , \ t → first (h t)) , (x , \ t → second (h t)))
    , ( (\ ((a , u) , (x , h)) → ((a , x) , \ t → (u t , h t)) , \ _ → refl)
      , (\ ((a , u) , (x , h)) → ((a , x) , \ t → (u t , h t)) , \ _ → refl)))

#def equiv-comma-under-total-base-change uses (g P)
  ( b : B)
  ( y : P b)
  : Equiv (comma-under (total-type A (\ a → P (g a))) (total-type B P) total-base-change (b , y))
      (Σ ((a , u) : comma-under A B g b) , Σ (x : P (g a)) , dhom B b (g a) u P y x)
  :=
    ( \ ((a , x) , h) → ((a , \ t → first (h t)) , (x , \ t → second (h t)))
    , ( (\ ((a , u) , (x , h)) → ((a , x) , \ t → (u t , h t)) , \ _ → refl)
      , (\ ((a , u) , (x , h)) → ((a , x) , \ t → (u t , h t)) , \ _ → refl)))

#def is-initial-total-base-change-along-cartesian
  uses (B g P funext extext inner-P)
  ( initial-g : is-initial-functor A B g)
  ( cartesian-P : has-cartesian-lifts B P)
  : is-initial-functor (total-type A (\ a → P (g a))) (total-type B P) total-base-change
  :=
    let segal-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let E : U := total-type B P in
    let E' : U := total-type A (\ a → P (g a)) in
    is-initial-functor-weakly-contractible-comma-over funext E' E total-base-change
      (\ (b , y) →
        let K : U := comma-over A B g b in
        let Q : K → U := \ (a , u) → Σ (x : P (g a)) , dhom B (g a) b u P x y in
        let weak-K : is-weakly-contractible K :=
          is-weakly-contractible-comma-over-is-initial-functor funext extext A B segal-B g initial-g b in
        let weak-Q : (j : K) → is-weakly-contractible (Q j) := \ (a , u) →
          let lift : Σ (x : P (g a)) , Σ (k : dhom B (g a) b u P x y) ,
            is-cartesian-arrow B (g a) b u P x y k := cartesian-P (g a) b u y in
          let x : P (g a) := first lift in
          let equivalence : Equiv (slice (P (g a)) x) (Q (a , u)) :=
            total-equiv-family-of-equiv (P (g a)) (\ z → hom (P (g a)) z x) (\ z → dhom B (g a) b u P z y)
              (\ z → hom-equiv-from-cartesian-lift B P inner-P (g a) b u z x y (first (second lift)) (second (second lift))) in
          is-weakly-contractible-from-equivalence funext (Q (a , u)) (slice (P (g a)) x)
            (inv-equiv (slice (P (g a)) x) (Q (a , u)) equivalence)
            (is-weakly-contractible-has-final-object funext (slice (P (g a)) x) (x , id-hom (P (g a)) x)
              (is-final-id-hom-is-segal (P (g a)) (second inner-P (g a)) x)) in
        is-weakly-contractible-from-equivalence funext (comma-over E' E total-base-change (b , y)) (total-type K Q)
          (equiv-comma-over-total-base-change b y)
          (is-weakly-contractible-total-from-base-and-fibers funext K Q weak-K weak-Q))

#def is-final-total-base-change-along-cocartesian
  uses (B g P funext extext inner-P)
  ( final-g : is-final-functor A B g)
  ( cocartesian-P : has-cocartesian-lifts B P)
  : is-final-functor (total-type A (\ a → P (g a))) (total-type B P) total-base-change
  :=
    let segal-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let E : U := total-type B P in
    let E' : U := total-type A (\ a → P (g a)) in
    is-final-functor-weakly-contractible-comma-under funext E' E total-base-change
      (\ (b , y) →
        let K : U := comma-under A B g b in
        let Q : K → U := \ (a , u) → Σ (x : P (g a)) , dhom B b (g a) u P y x in
        let weak-K : is-weakly-contractible K :=
          is-weakly-contractible-comma-under-is-final-functor funext extext A B segal-B g final-g b in
        let weak-Q : (j : K) → is-weakly-contractible (Q j) := \ (a , u) →
          let lift : cocartesian-lift B b (g a) u P y := cocartesian-P b (g a) u y in
          let x : P (g a) := first lift in
          let equivalence : Equiv (coslice (P (g a)) x) (Q (a , u)) :=
            total-equiv-family-of-equiv (P (g a)) (\ z → hom (P (g a)) x z) (\ z → dhom B b (g a) u P y z)
              (\ z → hom-equiv-from-cocartesian-lift B P inner-P b (g a) u y x z (first (second lift)) (second (second lift))) in
          is-weakly-contractible-from-equivalence funext (Q (a , u)) (coslice (P (g a)) x)
            (inv-equiv (coslice (P (g a)) x) (Q (a , u)) equivalence)
            (is-weakly-contractible-has-initial-object funext (coslice (P (g a)) x) (x , id-hom (P (g a)) x)
              (is-initial-id-hom-is-segal (P (g a)) (second inner-P (g a)) x)) in
        is-weakly-contractible-from-equivalence funext (comma-under E' E total-base-change (b , y)) (total-type K Q)
          (equiv-comma-under-total-base-change b y)
          (is-weakly-contractible-total-from-base-and-fibers funext K Q weak-K weak-Q))

#variable C : U
#variable seg-C : is-segal C

#def limit-iff-restrict-along-cartesian-base-change
  uses (A B g P funext extext inner-P seg-C)
  ( initial-g : is-initial-functor A B g)
  ( cartesian-P : has-cartesian-lifts B P)
  ( F : total-type B P → C)
  ( c : cone (total-type B P) C F)
  : iff (is-final (cone (total-type B P) C F) c)
      (is-final (cone (total-type A (\ a → P (g a))) C (\ e → F (total-base-change e)))
        (first c , \ t e → second c t (total-base-change e)))
  :=
    is-limit-iff-restrict-cone-is-limit-is-initial extext
      (total-type A (\ a → P (g a))) (total-type B P) C seg-C total-base-change F
      (is-initial-total-base-change-along-cartesian initial-g cartesian-P) c

#def colimit-iff-restrict-along-cocartesian-base-change
  uses (A B g P funext extext inner-P seg-C)
  ( final-g : is-final-functor A B g)
  ( cocartesian-P : has-cocartesian-lifts B P)
  ( F : total-type B P → C)
  ( c : cocone (total-type B P) C F)
  : iff (is-initial (cocone (total-type B P) C F) c)
      (is-initial (cocone (total-type A (\ a → P (g a))) C (\ e → F (total-base-change e)))
        (first c , \ t e → second c t (total-base-change e)))
  :=
    is-colimit-iff-restrict-cocone-is-colimit-is-final extext
      (total-type A (\ a → P (g a))) (total-type B P) C seg-C total-base-change F
      (is-final-total-base-change-along-cocartesian final-g cocartesian-P) c

#end cofinal-base-change
```
