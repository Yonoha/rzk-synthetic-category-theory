# Fiberwise Kan extensions

For a family $P$ over $B$, the fiber over $b$ includes into the comma
types of the projection $\sum_{b:B} P(b)\to B$ by pairing a fiber object
with the identity of $b$. Cartesian lifts give a right adjoint to the
inclusion into the comma-under type. Cocartesian lifts give a left
adjoint to the inclusion into the comma-over type.

## Adjoints and cofinality

The comma type of a left adjoint over $b$ is equivalent, by
transposition, to the slice over the image of $b$ under its right
adjoint. The slice has a final object. Evaluating a map into a discrete
type at this object inverts the constant-map function. Quillen A then
gives initiality of the left adjoint. The proof for right adjoints uses
the initial object of a coslice.

```rzk
#lang rzk-1

#def is-weakly-contractible-has-final-object
  ( funext : FunExt)
  ( X : U)
  ( a : X)
  ( final-a : is-final X a)
  : is-weakly-contractible X
  :=
    \ S discrete-S →
      let maps : U := X → S in
      let eval : maps → S := \ h → h a in
      let const : S → maps := \ s _ → s in
      ( (eval , \ _ → refl)
      , (eval , \ h → eq-htpy funext X (\ _ → S) (const (eval h)) h
          (\ x → rev S (h x) (h a)
            (first (inv-equiv (h x = h a) (hom S (h x) (h a))
              (hom-eq S (h x) (h a) , discrete-S (h x) (h a)))
              (ap-hom X S h x a (first (final-a x)))))))

#def is-weakly-contractible-has-initial-object
  ( funext : FunExt)
  ( X : U)
  ( a : X)
  ( initial-a : is-initial X a)
  : is-weakly-contractible X
  :=
    \ S discrete-S →
      let maps : U := X → S in
      let eval : maps → S := \ h → h a in
      let const : S → maps := \ s _ → s in
      ( (eval , \ _ → refl)
      , (eval , \ h → eq-htpy funext X (\ _ → S) (const (eval h)) h
          (\ x → first (inv-equiv (h a = h x) (hom S (h a) (h x))
            (hom-eq S (h a) (h x) , discrete-S (h a) (h x)))
            (ap-hom X S h a x (first (initial-a x))))))

#def is-initial-functor-left-transposing-adjoint
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( segal-A : is-segal A)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  : is-initial-functor A B L
  :=
    is-initial-functor-weakly-contractible-comma-over funext A B L
      (\ b →
        let X : U := comma-over A B L b in
        let Y : U := slice A (R b) in
        let e : Equiv X Y := total-equiv-family-of-equiv A
          (\ a → hom B (L a) b) (\ a → hom A a (R b)) (\ a → adj a b) in
        let ident : Y := (R b , id-hom A (R b)) in
        let back : Equiv Y X := inv-equiv X Y e in
        is-weakly-contractible-has-final-object funext X (first back ident)
          (is-final-equiv-is-final extext Y X back ident (is-final-id-hom-is-segal A segal-A (R b))))

#def is-final-functor-right-transposing-adjoint
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( segal-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  : is-final-functor B A R
  :=
    is-final-functor-weakly-contractible-comma-under funext B A R
      (\ a →
        let X : U := comma-under B A R a in
        let Y : U := coslice B (L a) in
        let e : Equiv Y X := total-equiv-family-of-equiv B
          (\ b → hom B (L a) b) (\ b → hom A a (R b)) (\ b → adj a b) in
        let ident : Y := (L a , id-hom B (L a)) in
        is-weakly-contractible-has-initial-object funext X (first e ident)
          (is-inital-equiv-is-initial extext Y X e ident (is-initial-id-hom-is-segal B segal-B (L a))))
```

## The fiber inclusions and their mapping types

Projection sends the comma-under type to the coslice in the base and
the comma-over type to the slice in the base. Each comma is the total
type of the family obtained by pulling back $P$ to that (co)slice. For
the relevant mapping types, the base of the dependent hom description
is contractible, since an identity is initial in its coslice and final
in its slice.

```rzk
#def fiber-into-comma-under
  ( B : U)
  ( P : B → U)
  ( b : B)
  : P b → comma-under (total-type B P) B (\ (a , _) → a) b
  := \ z → ((b , z) , id-hom B b)

#def fiber-into-comma-over
  ( B : U)
  ( P : B → U)
  ( b : B)
  : P b → comma-over (total-type B P) B (\ (a , _) → a) b
  := \ z → ((b , z) , id-hom B b)

#def arrow-from-id-in-coslice
  ( B : U)
  ( b a : B)
  ( u : hom B b a)
  : hom (coslice B b) (b , id-hom B b) (a , u)
  := \ t → (u t , \ s → recOR(s ≤ t ↦ u s , t ≤ s ↦ u t))

#def arrow-to-id-in-slice
  ( B : U)
  ( b a : B)
  ( u : hom B a b)
  : hom (slice B b) (a , u) (b , id-hom B b)
  := \ t → (u t , \ s → recOR(s ≤ t ↦ u t , t ≤ s ↦ u s))

#def equiv-comma-under-hom-from-fiber
  ( B : U)
  ( P : B → U)
  ( segal-B : is-segal B)
  ( b a : B)
  ( u : hom B b a)
  ( z : P b)
  ( y : P a)
  : Equiv
      (hom (comma-under (total-type B P) B (\ (v , _) → v) b)
        (fiber-into-comma-under B P b z) ((a , y) , u))
      (dhom B b a u P z y)
  :=
    let K : U := comma-under (total-type B P) B (\ (v , _) → v) b in
    let x : K := fiber-into-comma-under B P b z in
    let x' : K := ((a , y) , u) in
    let S : U := coslice B b in
    let s : S := (b , id-hom B b) in
    let s' : S := (a , u) in
    let Q : S → U := \ v → P (first v) in
    let arrows : U := hom (total-type S Q) (s , z) (s' , y) in
    let paths : U := hom S s s' in
    let lifts : paths → U := \ k → dhom S s s' k Q z y in
    let move : Equiv (hom K x x') arrows :=
      ( \ h t → ((first (first (h t)) , second (h t)) , second (first (h t)))
      , ( (\ h t → ((first (first (h t)) , second (h t)) , second (first (h t))) , \ _ → refl)
        , (\ h t → ((first (first (h t)) , second (h t)) , second (first (h t))) , \ _ → refl))) in
    equiv-triple-comp (hom K x x') arrows (Σ (k : paths) , lifts k) (dhom B b a u P z y)
      move (axiom-choice-dhom S s s' Q z y)
      (transport-equiv-center-fiber-total-type-is-contr-base
        paths (is-initial-id-hom-is-segal B segal-B b s') lifts (arrow-from-id-in-coslice B b a u))

#def equiv-comma-over-hom-to-fiber
  ( B : U)
  ( P : B → U)
  ( segal-B : is-segal B)
  ( b a : B)
  ( u : hom B a b)
  ( y : P a)
  ( z : P b)
  : Equiv
      (hom (comma-over (total-type B P) B (\ (v , _) → v) b)
        ((a , y) , u) (fiber-into-comma-over B P b z))
      (dhom B a b u P y z)
  :=
    let K : U := comma-over (total-type B P) B (\ (v , _) → v) b in
    let x : K := ((a , y) , u) in
    let x' : K := fiber-into-comma-over B P b z in
    let S : U := slice B b in
    let s : S := (a , u) in
    let s' : S := (b , id-hom B b) in
    let Q : S → U := \ v → P (first v) in
    let arrows : U := hom (total-type S Q) (s , y) (s' , z) in
    let paths : U := hom S s s' in
    let lifts : paths → U := \ k → dhom S s s' k Q y z in
    let move : Equiv (hom K x x') arrows :=
      ( \ h t → ((first (first (h t)) , second (h t)) , second (first (h t)))
      , ( (\ h t → ((first (first (h t)) , second (h t)) , second (first (h t))) , \ _ → refl)
        , (\ h t → ((first (first (h t)) , second (h t)) , second (first (h t))) , \ _ → refl))) in
    equiv-triple-comp (hom K x x') arrows (Σ (k : paths) , lifts k) (dhom B a b u P y z)
      move (axiom-choice-dhom S s s' Q y z)
      (transport-equiv-center-fiber-total-type-is-contr-base
        paths (is-final-id-hom-is-segal B segal-B b s) lifts (arrow-to-id-in-slice B b a u))
```

## Factorization through a lift

We use the dependent-triangle condition for a cocartesian lift from
[Buchholtz–Weinberger, v6, §5.1](https://arxiv.org/abs/2105.01724v6),
as defined in the pinned sHoTT dependency. For the cartesian condition
we fix the second edge and the composite instead. The Segal conditions
on the base and the total type make dependent composition over a
specified base triangle contractible.

```rzk
#def equiv-total-composites-to-dependent-composites
  ( B : U)
  ( P : B → U)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( f : dhom B a b u P x y)
  ( g : dhom B b c v P y z)
  : Equiv
      ( Σ (k : hom (total-type B P) (a , x) (c , z)) ,
        hom2 (total-type B P) (a , x) (b , y) (c , z) (\ t → (u t , f t)) (\ t → (v t , g t)) k)
      ( Σ ((k , tau) : Σ (k : hom B a c) , hom2 B a b c u v k) ,
        Σ (h : dhom B a c k P x z) , dhom2 B a b c u v k tau P x y z f g h)
  :=
    let E : U := total-type B P in
    let total-f : hom E (a , x) (b , y) := \ t → (u t , f t) in
    let total-g : hom E (b , y) (c , z) := \ t → (v t , g t) in
    let whole : U := Σ (k : hom E (a , x) (c , z)) ,
      hom2 E (a , x) (b , y) (c , z) total-f total-g k in
    let base : U := Σ (k : hom B a c) , hom2 B a b c u v k in
    let lifts : base → U := \ (k , tau) →
      Σ (h : dhom B a c k P x z) , dhom2 B a b c u v k tau P x y z f g h in
    let split : whole → Σ (K : base) , lifts K :=
      \ (k , T) → ((\ t → first (k t) , \ ts → first (T ts)) , (\ t → second (k t) , \ ts → second (T ts))) in
    let assemble : (Σ (K : base) , lifts K) → whole :=
      \ ((k , tau) , (h , H)) → (\ t → (k t , h t) , \ ts → (tau ts , H ts)) in
    (split , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))

#def is-contr-dependent-composites-over-triangle
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( w : hom B a c)
  ( sigma : hom2 B a b c u v w)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( f : dhom B a b u P x y)
  ( g : dhom B b c v P y z)
  : is-contr (Σ (h : dhom B a c w P x z) , dhom2 B a b c u v w sigma P x y z f g h)
  :=
    let E : U := total-type B P in
    let total-f : hom E (a , x) (b , y) := \ t → (u t , f t) in
    let total-g : hom E (b , y) (c , z) := \ t → (v t , g t) in
    let whole : U := Σ (k : hom E (a , x) (c , z)) ,
      hom2 E (a , x) (b , y) (c , z) total-f total-g k in
    let base : U := Σ (k : hom B a c) , hom2 B a b c u v k in
    let lifts : base → U := \ (k , tau) →
      Σ (h : dhom B a c k P x z) , dhom2 B a b c u v k tau P x y z f g h in
    let fiber : U := lifts (w , sigma) in
    is-contr-equiv-is-contr whole fiber
      ( equiv-comp whole (Σ (K : base) , lifts K) fiber
        (equiv-total-composites-to-dependent-composites B P a b c u v x y z f g)
        (transport-equiv-center-fiber-total-type-is-contr-base
          base (is-segal-base-is-inner B P inner-P a b c u v) lifts (w , sigma)))
      (is-segal-total-type-is-inner B P inner-P (a , x) (b , y) (c , z) total-f total-g)

#def equiv-relation-with-contractible-fibers
  ( X Y : U)
  ( relates : X → Y → U)
  ( from-X : (x : X) → is-contr (Σ (y : Y) , relates x y))
  ( from-Y : (y : Y) → is-contr (Σ (x : X) , relates x y))
  : Equiv X Y
  :=
    let over-X : U := Σ (x : X) , Σ (y : Y) , relates x y in
    let over-Y : U := Σ (y : Y) , Σ (x : X) , relates x y in
    let project-X : Equiv over-X X :=
      equiv-total-type-is-contr-fiber X (\ x → Σ (y : Y) , relates x y) from-X in
    let project-Y : Equiv over-Y Y :=
      equiv-total-type-is-contr-fiber Y (\ y → Σ (x : X) , relates x y) from-Y in
    let swap : Equiv over-X over-Y :=
      ( \ (x , (y , p)) → (y , (x , p))
      , ((\ (y , (x , p)) → (x , (y , p)) , \ _ → refl)
        , (\ (y , (x , p)) → (x , (y , p)) , \ _ → refl))) in
    equiv-triple-comp X over-X over-Y Y (inv-equiv over-X X project-X) swap project-Y

#def is-cartesian-arrow
  ( B : U)
  ( b c : B)
  ( v : hom B b c)
  ( P : B → U)
  ( y : P b)
  ( z : P c)
  ( g : dhom B b c v P y z)
  : U
  :=
    (a : B) → (u : hom B a b) → (w : hom B a c) →
      (sigma : hom2 B a b c u v w) → (x : P a) → (h : dhom B a c w P x z) →
      is-contr (Σ (f : dhom B a b u P x y) , dhom2 B a b c u v w sigma P x y z f g h)

#def has-cartesian-lifts
  ( B : U)
  ( P : B → U)
  : U
  :=
    (b c : B) → (v : hom B b c) → (z : P c) →
      Σ (y : P b) , Σ (g : dhom B b c v P y z) , is-cartesian-arrow B b c v P y z g

#def hom-equiv-from-cartesian-lift
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( b c : B)
  ( v : hom B b c)
  ( x y : P b)
  ( z : P c)
  ( g : dhom B b c v P y z)
  ( cartesian-g : is-cartesian-arrow B b c v P y z g)
  : Equiv (hom (P b) x y) (dhom B b c v P x z)
  :=
    let u : hom B b b := id-hom B b in
    let sigma : hom2 B b b c u v v := \ (t , s) → v s in
    equiv-relation-with-contractible-fibers
      (hom (P b) x y) (dhom B b c v P x z)
      (\ f h → dhom2 B b b c u v v sigma P x y z f g h)
      (\ f → is-contr-dependent-composites-over-triangle B P inner-P b b c u v v sigma x y z f g)
      (cartesian-g b u v sigma x)

#def hom-equiv-from-cocartesian-lift
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( y z : P b)
  ( f : dhom B a b u P x y)
  ( cocartesian-f : is-cocartesian-arrow B a b u P x y f)
  : Equiv (hom (P b) y z) (dhom B a b u P x z)
  :=
    let v : hom B b b := id-hom B b in
    let sigma : hom2 B a b b u v u := \ (t , s) → u t in
    equiv-relation-with-contractible-fibers
      (hom (P b) y z) (dhom B a b u P x z)
      (\ g h → dhom2 B a b b u v u sigma P x y z f g h)
      (\ g → is-contr-dependent-composites-over-triangle B P inner-P a b b u v u sigma x y z f g)
      (cocartesian-f b v u sigma z)
```

## Initiality and finality of the inclusions

The two hom equivalences compose to give the transposing adjunctions.
The arrows establishing initiality or finality thus arise from the
factorization properties of the chosen lifts.

```rzk
#section fiber-adjoints

#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable b : B
#variable funext : FunExt
#variable extext : ExtExt
#variable cartesian-lifts : has-cartesian-lifts B P
#variable cocartesian-lifts : has-cocartesian-lifts B P

#def cartesian-pullback-to-fiber uses (cartesian-lifts)
  : comma-under (total-type B P) B (projection-total-type B P) b → P b
  := \ ((a , z) , v) → first (cartesian-lifts b a v z)

#def cocartesian-pushforward-to-fiber uses (cocartesian-lifts)
  : comma-over (total-type B P) B (projection-total-type B P) b → P b
  := \ ((a , x) , u) → first (cocartesian-lifts a b u x)

#def is-transposing-adj-fiber-into-comma-under uses (inner-P cartesian-lifts)
  : is-transposing-adj (P b) (comma-under (total-type B P) B (projection-total-type B P) b)
      (fiber-into-comma-under B P b) cartesian-pullback-to-fiber
  :=
    \ x ((a , z) , v) →
      let lift : Σ (y : P b) , Σ (g : dhom B b a v P y z) , is-cartesian-arrow B b a v P y z g :=
        cartesian-lifts b a v z in
      let y : P b := first lift in
      let links : U := dhom B b a v P x z in
      equiv-comp
        (hom (comma-under (total-type B P) B (projection-total-type B P) b)
          (fiber-into-comma-under B P b x) ((a , z) , v))
        links (hom (P b) x y)
        (equiv-comma-under-hom-from-fiber B P (is-segal-base-is-inner B P inner-P) b a v x z)
        (inv-equiv (hom (P b) x y) links
          (hom-equiv-from-cartesian-lift B P inner-P b a v x y z (first (second lift)) (second (second lift))))

#def is-transposing-adj-fiber-into-comma-over uses (inner-P cocartesian-lifts)
  : is-transposing-adj (comma-over (total-type B P) B (projection-total-type B P) b) (P b)
      cocartesian-pushforward-to-fiber (fiber-into-comma-over B P b)
  :=
    \ ((a , x) , u) z →
      let lift : cocartesian-lift B a b u P x := cocartesian-lifts a b u x in
      let y : P b := first lift in
      let links : U := dhom B a b u P x z in
      let arrows : U := hom (comma-over (total-type B P) B (projection-total-type B P) b)
        ((a , x) , u) (fiber-into-comma-over B P b z) in
      equiv-comp (hom (P b) y z) links arrows
        (hom-equiv-from-cocartesian-lift B P inner-P a b u x y z (first (second lift)) (second (second lift)))
        (inv-equiv arrows links (equiv-comma-over-hom-to-fiber B P (is-segal-base-is-inner B P inner-P) b a u x z))

#def is-initial-functor-fiber-into-comma-under uses (inner-P funext extext cartesian-lifts)
  : is-initial-functor (P b) (comma-under (total-type B P) B (projection-total-type B P) b)
      (fiber-into-comma-under B P b)
  :=
    is-initial-functor-left-transposing-adjoint funext extext (P b)
      (comma-under (total-type B P) B (projection-total-type B P) b)
      (second inner-P b) (fiber-into-comma-under B P b) cartesian-pullback-to-fiber
      is-transposing-adj-fiber-into-comma-under

#def is-final-functor-fiber-into-comma-over uses (inner-P funext extext cocartesian-lifts)
  : is-final-functor (P b) (comma-over (total-type B P) B (projection-total-type B P) b)
      (fiber-into-comma-over B P b)
  :=
    is-final-functor-right-transposing-adjoint funext extext
      (comma-over (total-type B P) B (projection-total-type B P) b) (P b)
      (second inner-P b) cocartesian-pushforward-to-fiber (fiber-into-comma-over B P b)
      is-transposing-adj-fiber-into-comma-over

#end fiber-adjoints
```

## Computation by limits and colimits on fibers

Restricting a pointwise comma limit along the initial inclusion gives a
fiber limit with the same apex. Conversely the fiber limit extends to
the comma. Finality gives the corresponding two constructions for
colimits, so fiber colimits can supply the inputs to the pointwise left
Kan adjunction just as fiber limits supply those to the right one.

```rzk
#section fiberwise-computation

#variables B C : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable segal-C : is-segal C
#variable funext : FunExt
#variable extext : ExtExt
#variable cartesian-lifts : has-cartesian-lifts B P
#variable cocartesian-lifts : has-cocartesian-lifts B P

#def fiber-limit-from-comma-limit uses (inner-P segal-C funext extext cartesian-lifts)
  ( F : total-type B P → C)
  ( b : B)
  ( given : limit (comma-under (total-type B P) B (projection-total-type B P) b) C
      (right-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b))
  : limit (P b) C (\ z → F (b , z))
  :=
    limit-restriction-is-initial extext (P b) (comma-under (total-type B P) B (projection-total-type B P) b)
      C segal-C (fiber-into-comma-under B P b)
      (right-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
      (is-initial-functor-fiber-into-comma-under B P inner-P b funext extext cartesian-lifts) given

#def comma-limit-from-fiber-limit uses (inner-P segal-C funext extext cartesian-lifts)
  ( F : total-type B P → C)
  ( b : B)
  ( given : limit (P b) C (\ z → F (b , z)))
  : limit (comma-under (total-type B P) B (projection-total-type B P) b) C
      (right-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
  :=
    limit-from-restriction-is-initial extext (P b) (comma-under (total-type B P) B (projection-total-type B P) b)
      C segal-C (fiber-into-comma-under B P b)
      (right-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
      (is-initial-functor-fiber-into-comma-under B P inner-P b funext extext cartesian-lifts) given

#def fiber-colimit-from-comma-colimit uses (inner-P segal-C funext extext cocartesian-lifts)
  ( F : total-type B P → C)
  ( b : B)
  ( given : colimit (comma-over (total-type B P) B (projection-total-type B P) b) C
      (left-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b))
  : colimit (P b) C (\ z → F (b , z))
  :=
    colimit-restriction-is-final extext (P b) (comma-over (total-type B P) B (projection-total-type B P) b)
      C segal-C (fiber-into-comma-over B P b)
      (left-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
      (is-final-functor-fiber-into-comma-over B P inner-P b funext extext cocartesian-lifts) given

#def comma-colimit-from-fiber-colimit uses (inner-P segal-C funext extext cocartesian-lifts)
  ( F : total-type B P → C)
  ( b : B)
  ( given : colimit (P b) C (\ z → F (b , z)))
  : colimit (comma-over (total-type B P) B (projection-total-type B P) b) C
      (left-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
  :=
    colimit-from-restriction-is-final extext (P b) (comma-over (total-type B P) B (projection-total-type B P) b)
      C segal-C (fiber-into-comma-over B P b)
      (left-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
      (is-final-functor-fiber-into-comma-over B P inner-P b funext extext cocartesian-lifts) given

#def is-transposing-adj-fiberwise-right-kan uses (inner-P segal-C funext extext cartesian-lifts)
  ( limits : (F : total-type B P → C) → (b : B) → limit (P b) C (\ z → F (b , z)))
  : is-transposing-adj (B → C) (total-type B P → C)
      (right-kan-precompose (total-type B P) B C (projection-total-type B P))
      (\ F b → first (first (limits F b)))
  :=
    is-transposing-adj-pointwise-right-kan (total-type B P) B C (projection-total-type B P)
      funext (is-segal-base-is-inner B P inner-P) segal-C
      (\ F b → comma-limit-from-fiber-limit F b (limits F b))

#def is-transposing-adj-fiberwise-left-kan uses (inner-P segal-C funext extext cocartesian-lifts)
  ( colimits : (F : total-type B P → C) → (b : B) → colimit (P b) C (\ z → F (b , z)))
  : is-transposing-adj (total-type B P → C) (B → C)
      (\ F b → first (first (colimits F b)))
      (right-kan-precompose (total-type B P) B C (projection-total-type B P))
  :=
    is-transposing-adj-pointwise-left-kan (total-type B P) B C (projection-total-type B P)
      funext (is-segal-base-is-inner B P inner-P) segal-C
      (\ F b → comma-colimit-from-fiber-colimit F b (colimits F b))

#end fiberwise-computation
```

## Base change along a family projection

Pull back $P$ along $g:B'\to B$ by substitution. Its total type is
$\sum_{b':B'}P(g(b'))$ and its map to the original total type sends
$(b',x)$ to $(g(b'),x)$. The square of projections commutes by
reflexivity. The proof uses this displayed presentation of the pullback
and requires $B'$ to be Segal. Dependent composition and the
(co)cartesian lifting conditions are preserved under substitution.

```rzk
#def is-inner-family-substitution
  ( B B' : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( g : B' → B)
  ( segal-B' : is-segal B')
  : is-inner-family B' (\ b' → P (g b'))
  :=
    let Q : B' → U := \ b' → P (g b') in
    let E : U := total-type B' Q in
    let segal-E : is-segal E := \ (a , x) (b , y) (c , z) f h →
      let u : hom B' a b := \ t → first (f t) in
      let v : hom B' b c := \ t → first (h t) in
      let ff : dhom B' a b u Q x y := \ t → second (f t) in
      let hh : dhom B' b c v Q y z := \ t → second (h t) in
      let base : U := Σ (k : hom B' a c) , hom2 B' a b c u v k in
      let composites : U := Σ (k : hom E (a , x) (c , z)) , hom2 E (a , x) (b , y) (c , z) f h k in
      let lifts : base → U := \ (k , tau) →
        Σ (e : dhom B' a c k Q x z) , dhom2 B' a b c u v k tau Q x y z ff hh e in
      let base-contr : is-contr base := segal-B' a b c u v in
      let lifts-contr : (q : base) → is-contr (lifts q) := \ (k , tau) →
        is-contr-dependent-composites-over-triangle B P inner-P (g a) (g b) (g c)
          (\ t → g (u t)) (\ t → g (v t)) (\ t → g (k t)) (\ ts → g (tau ts))
          x y z ff hh in
      is-contr-equiv-is-contr' composites base
        (equiv-comp composites (Σ (q : base) , lifts q) base
          (equiv-total-composites-to-dependent-composites B' Q a b c u v x y z ff hh)
          (equiv-total-type-is-contr-fiber base lifts lifts-contr))
        base-contr in
    ((segal-B' , segal-E) , \ b' → second inner-P (g b'))

#def has-cartesian-lifts-substitution
  ( B B' : U)
  ( P : B → U)
  ( lift-P : has-cartesian-lifts B P)
  ( g : B' → B)
  : has-cartesian-lifts B' (\ b' → P (g b'))
  :=
    \ b c v z →
      let lift : Σ (y : P (g b)) , Σ (k : dhom B (g b) (g c) (\ t → g (v t)) P y z) ,
        is-cartesian-arrow B (g b) (g c) (\ t → g (v t)) P y z k := lift-P (g b) (g c) (\ t → g (v t)) z in
      ( first lift
      , ( first (second lift)
        , \ a u w sigma x h → second (second lift) (g a)
          (\ t → g (u t)) (\ t → g (w t)) (\ ts → g (sigma ts)) x h))

#def has-cocartesian-lifts-substitution
  ( B B' : U)
  ( P : B → U)
  ( lift-P : has-cocartesian-lifts B P)
  ( g : B' → B)
  : has-cocartesian-lifts B' (\ b' → P (g b'))
  :=
    \ a b u x →
      let lift : cocartesian-lift B (g a) (g b) (\ t → g (u t)) P x := lift-P (g a) (g b) (\ t → g (u t)) x in
      ( first lift
      , ( first (second lift)
        , \ c v w sigma z h → second (second lift) (g c)
          (\ t → g (v t)) (\ t → g (w t)) (\ ts → g (sigma ts)) z h))

#def is-initial-functor-cancel-initial-factor
  ( A B D : U)
  ( i : A → B)
  ( k : B → D)
  ( initial-i : is-initial-functor A B i)
  ( initial-ki : is-initial-functor A D (\ a → k (i a)))
  : is-initial-functor B D k
  :=
    \ P covariant-P →
      is-equiv-right-factor ((d : D) → P d) ((b : B) → P (k b)) ((a : A) → P (k (i a)))
        (restrict-sections B D k P)
        (restrict-sections A B i (\ b → P (k b)))
        (initial-i (\ b → P (k b)) (is-covariant-substitution-is-covariant D B P covariant-P k))
        (initial-ki P covariant-P)

#def is-final-functor-cancel-final-factor
  ( A B D : U)
  ( i : A → B)
  ( k : B → D)
  ( final-i : is-final-functor A B i)
  ( final-ki : is-final-functor A D (\ a → k (i a)))
  : is-final-functor B D k
  :=
    \ P contravariant-P →
      is-equiv-right-factor ((d : D) → P d) ((b : B) → P (k b)) ((a : A) → P (k (i a)))
        (restrict-sections B D k P)
        (restrict-sections A B i (\ b → P (k b)))
        (final-i (\ b → P (k b)) (is-contravariant-substitution-is-contravariant D B P contravariant-P k))
        (final-ki P contravariant-P)
```

The induced comma comparison composes with the fiber inclusion at $b'$
to give the original fiber inclusion at $g(b')$. Restriction along both
inclusions is an equivalence on the appropriate sections. Cancellation
therefore gives initiality or finality of the comma comparison. The
resulting natural isomorphisms use the mates constructed in the preceding
module. For the general synthetic cofinality method, compare
[Cisinski–Cnossen–Walde, §13.1](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/cofinality-and-pointwise-kan-extensions/index.html).

```rzk
#section family-projection-base-change

#variables B B' : U
#variable P : B → U
#variable g : B' → B
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable segal-B' : is-segal B'

#def pulled-family-total-map uses (P g)
  : total-type B' (\ b' → P (g b')) → total-type B P
  := \ (b' , z) → (g b' , z)

#def is-homotopy-cartesian-pullback-of-family uses (P g)
  : is-homotopy-cartesian B' (\ b' → P (g b')) B P g (\ _ z → z)
  := \ b' → is-equiv-identity (P (g b'))

#def is-initial-comma-under-of-cartesian-family-pullback
  uses (P g funext extext inner-P segal-B')
  ( cartesian-lifts : has-cartesian-lifts B P)
  ( b' : B')
  : is-initial-functor
      (comma-under (total-type B' (\ t → P (g t))) B' (projection-total-type B' (\ t → P (g t))) b')
      (comma-under (total-type B P) B (projection-total-type B P) (g b'))
      (beck-chevalley-comma-under (total-type B P) (total-type B' (\ t → P (g t))) B B'
        (projection-total-type B P) (projection-total-type B' (\ t → P (g t)))
        pulled-family-total-map g (\ _ → refl) b')
  :=
    let Q : B' → U := \ t → P (g t) in
    let E : U := total-type B P in
    let E' : U := total-type B' Q in
    let K : U := comma-under E B (projection-total-type B P) (g b') in
    let K' : U := comma-under E' B' (projection-total-type B' Q) b' in
    let k : K' → K := beck-chevalley-comma-under E E' B B' (projection-total-type B P) (projection-total-type B' Q)
      pulled-family-total-map g (\ _ → refl) b' in
    is-initial-functor-cancel-initial-factor (P (g b')) K' K (fiber-into-comma-under B' Q b') k
      (is-initial-functor-fiber-into-comma-under B' Q (is-inner-family-substitution B B' P inner-P g segal-B')
        b' funext extext (has-cartesian-lifts-substitution B B' P cartesian-lifts g))
      (is-initial-functor-fiber-into-comma-under B P inner-P (g b') funext extext cartesian-lifts)

#def is-final-comma-over-of-cocartesian-family-pullback
  uses (P g funext extext inner-P segal-B')
  ( cocartesian-lifts : has-cocartesian-lifts B P)
  ( b' : B')
  : is-final-functor
      (comma-over (total-type B' (\ t → P (g t))) B' (projection-total-type B' (\ t → P (g t))) b')
      (comma-over (total-type B P) B (projection-total-type B P) (g b'))
      (beck-chevalley-comma-over (total-type B P) (total-type B' (\ t → P (g t))) B B'
        (projection-total-type B P) (projection-total-type B' (\ t → P (g t)))
        pulled-family-total-map g (\ _ → refl) b')
  :=
    let Q : B' → U := \ t → P (g t) in
    let E : U := total-type B P in
    let E' : U := total-type B' Q in
    let K : U := comma-over E B (projection-total-type B P) (g b') in
    let K' : U := comma-over E' B' (projection-total-type B' Q) b' in
    let k : K' → K := beck-chevalley-comma-over E E' B B' (projection-total-type B P) (projection-total-type B' Q)
      pulled-family-total-map g (\ _ → refl) b' in
    is-final-functor-cancel-final-factor (P (g b')) K' K (fiber-into-comma-over B' Q b') k
      (is-final-functor-fiber-into-comma-over B' Q (is-inner-family-substitution B B' P inner-P g segal-B')
        b' funext extext (has-cocartesian-lifts-substitution B B' P cocartesian-lifts g))
      (is-final-functor-fiber-into-comma-over B P inner-P (g b') funext extext cocartesian-lifts)

#variable C : U
#variable segal-C : is-segal C
#def pulled-family uses (B P g)
  : B' → U
  := \ b' → P (g b')

#variable limits : (F : total-type B P → C) → (b : B) →
  limit (comma-under (total-type B P) B (projection-total-type B P) b) C
    (right-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
#variable limits' : (F' : total-type B' pulled-family → C) → (b' : B') →
  limit (comma-under (total-type B' pulled-family) B' (projection-total-type B' pulled-family) b') C
    (right-kan-comma-diagram (total-type B' pulled-family) B' C (projection-total-type B' pulled-family) F' b')

#def right-kan-base-change-cartesian-family
  uses (B P g funext extext inner-P segal-B' segal-C limits limits')
  ( cartesian-lifts : has-cartesian-lifts B P)
  : Iso ((total-type B P → C) → B' → C)
      ( is-segal-function-type funext (total-type B P → C) (\ _ → B' → C)
        (\ _ → is-segal-function-type funext B' (\ _ → C) (\ _ → segal-C)))
      (\ F b' → pointwise-right-kan (total-type B P) B C (projection-total-type B P) limits F (g b'))
      (\ F → pointwise-right-kan (total-type B' pulled-family) B' C
        (projection-total-type B' pulled-family) limits' (\ x → F (pulled-family-total-map x)))
  :=
    let E : U := total-type B P in
    let E' : U := total-type B' pulled-family in
    ( right-beck-chevalley E E' B B' (projection-total-type B P) (projection-total-type B' pulled-family)
        pulled-family-total-map g (\ _ → refl) C funext segal-C segal-B' limits limits'
    , is-iso-right-beck-chevalley E E' B B' (projection-total-type B P) (projection-total-type B' pulled-family)
        pulled-family-total-map g (\ _ → refl) C funext segal-C segal-B' limits limits' extext
        (is-initial-comma-under-of-cartesian-family-pullback cartesian-lifts))

#variable colimits : (F : total-type B P → C) → (b : B) →
  colimit (comma-over (total-type B P) B (projection-total-type B P) b) C
    (left-kan-comma-diagram (total-type B P) B C (projection-total-type B P) F b)
#variable colimits' : (F' : total-type B' pulled-family → C) → (b' : B') →
  colimit (comma-over (total-type B' pulled-family) B' (projection-total-type B' pulled-family) b') C
    (left-kan-comma-diagram (total-type B' pulled-family) B' C (projection-total-type B' pulled-family) F' b')

#def left-kan-base-change-cocartesian-family
  uses (B P g funext extext inner-P segal-B' segal-C colimits colimits')
  ( cocartesian-lifts : has-cocartesian-lifts B P)
  : Iso ((total-type B P → C) → B' → C)
      ( is-segal-function-type funext (total-type B P → C) (\ _ → B' → C)
        (\ _ → is-segal-function-type funext B' (\ _ → C) (\ _ → segal-C)))
      (\ F → pointwise-left-kan (total-type B' pulled-family) B' C
        (projection-total-type B' pulled-family) colimits' (\ x → F (pulled-family-total-map x)))
      (\ F b' → pointwise-left-kan (total-type B P) B C (projection-total-type B P) colimits F (g b'))
  :=
    let E : U := total-type B P in
    let E' : U := total-type B' pulled-family in
    ( left-beck-chevalley E E' B B' (projection-total-type B P) (projection-total-type B' pulled-family)
        pulled-family-total-map g (\ _ → refl) C funext segal-C segal-B' colimits colimits'
    , is-iso-left-beck-chevalley E E' B B' (projection-total-type B P) (projection-total-type B' pulled-family)
        pulled-family-total-map g (\ _ → refl) C funext segal-C segal-B' colimits colimits' extext
        (is-final-comma-over-of-cocartesian-family-pullback cocartesian-lifts))

#end family-projection-base-change
```
