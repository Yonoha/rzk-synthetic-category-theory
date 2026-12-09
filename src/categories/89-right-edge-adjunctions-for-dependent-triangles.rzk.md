# The right edge of a dependent triangle

Horizontal motion toward the right edge preserves both the
triangle and its inner horn. Cocartesian transport along this
motion gives a common right adjoint to evaluation on that edge.
Consequently, restriction from the triangle to the horn is an
equivalence on hom types with target extended from the right
edge. The Segal target may have noninvertible arrows.

```rzk
#lang rzk-1

#def horizontal-neighborhood
  ( rho : 2 → TOPE)
  : (2 × 2) → TOPE
  := \ (t , s) → s ≤ t ∧ (rho s ∨ t ≡ 1₂)

#section horizontal-edge-transport

#variables B S : U
#variables P : B → U
#variable base : Δ² → B
#variable rho : 2 → TOPE
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P

#def horizontal-row-of-base-triangle uses (B base)
  ( s : Δ¹)
  : hom B (base (s , s)) (base (1₂ , s))
  := \ r → base (sup s r , s)

#def functor-sections-on-right-edge uses (B S P base)
  : U
  := (s : Δ¹) → P (base (1₂ , s)) → S

#def functor-sections-on-horizontal-neighborhood uses (B S P base rho)
  : U
  := (p : horizontal-neighborhood rho) → P (base p) → S

#def restrict-functor-sections-to-right-edge uses (B S P base rho)
  : functor-sections-on-horizontal-neighborhood → functor-sections-on-right-edge
  := \ h s → h (1₂ , s)

#def extend-functor-sections-from-right-edge uses (B S P base rho funext extext inner-P rezk-P lifts)
  : functor-sections-on-right-edge → functor-sections-on-horizontal-neighborhood
  :=
    \ g (t , s) x → g s
      (first (suffix-lifts-for-endpoint-sections funext extext B P inner-P rezk-P lifts
        (base (s , s)) (base (1₂ , s)) (horizontal-row-of-base-triangle s) t x))

#def unit-of-extension-from-right-edge uses (B S P base rho funext extext inner-P rezk-P lifts)
  ( h : functor-sections-on-horizontal-neighborhood)
  : hom functor-sections-on-horizontal-neighborhood h
      (extend-functor-sections-from-right-edge (restrict-functor-sections-to-right-edge h))
  :=
    \ r (t , s) x → h (sup t r , s)
      (point-along-endpoint-transport funext extext B P inner-P rezk-P lifts
        (base (s , s)) (base (1₂ , s)) (horizontal-row-of-base-triangle s) t r x)

#def unit-is-identity-on-extension-from-right-edge uses (B S P base rho funext extext inner-P rezk-P lifts)
  ( g : functor-sections-on-right-edge)
  : unit-of-extension-from-right-edge (extend-functor-sections-from-right-edge g) =
      id-hom functor-sections-on-horizontal-neighborhood (extend-functor-sections-from-right-edge g)
  :=
    let A := functor-sections-on-horizontal-neighborhood in
    let image := extend-functor-sections-from-right-edge g in
    let eta := unit-of-extension-from-right-edge image in
    let F : horizontal-neighborhood rho → U := \ p → (x : P (base p)) → hom S (image p x) (image p x) in
    let H : U := (p : horizontal-neighborhood rho) → F p in
    let components : H := \ p x r → eta r p x in
    let id-components : H := \ p x → id-hom S (image p x) in
    let assemble : H → hom A image image := \ h r p x → h p x r in
    let compare : (p : horizontal-neighborhood rho) → components p = id-components p :=
      \ (t , s) →
        let a := base (s , s) in
        let b := base (1₂ , s) in
        let u := horizontal-row-of-base-triangle s in
        let extend := extend-from-last-fiber-by-precomposition funext extext B P inner-P rezk-P lifts a b u S in
        let D := interval-functor-sections B P a b u S in
        let comparison := unit-is-identity-on-extension-from-last-fiber funext extext B P inner-P rezk-P lifts a b u S (g s) in
        ap (hom D (extend (g s)) (extend (g s))) (F (t , s))
          (unit-of-extension-from-last-fiber funext extext B P inner-P rezk-P lifts a b u S (extend (g s)))
          (id-hom D (extend (g s)))
          (\ k x r → k r t x) comparison in
    ap H (hom A image image) components id-components assemble
      (naiveextext-extext extext (2 × 2) (horizontal-neighborhood rho) (\ _ → BOT) F (\ _ → recBOT)
        components id-components compare)

#def is-equiv-restrict-homs-into-right-edge-extension uses (B S P base rho funext extext inner-P rezk-P lifts)
  ( seg-S : is-segal S)
  ( h : functor-sections-on-horizontal-neighborhood)
  ( g : functor-sections-on-right-edge)
  : is-equiv (hom functor-sections-on-horizontal-neighborhood h (extend-functor-sections-from-right-edge g))
      (hom functor-sections-on-right-edge (restrict-functor-sections-to-right-edge h) g)
      (ap-hom functor-sections-on-horizontal-neighborhood functor-sections-on-right-edge
        restrict-functor-sections-to-right-edge h (extend-functor-sections-from-right-edge g))
  :=
    let A := functor-sections-on-horizontal-neighborhood in
    let C := functor-sections-on-right-edge in
    let eval : A → C := restrict-functor-sections-to-right-edge in
    let extend : C → A := extend-functor-sections-from-right-edge in
    let seg-A : is-segal A :=
      is-segal-extension-type extext (2 × 2) (horizontal-neighborhood rho) (\ p → P (base p) → S)
        (\ p → is-segal-function-type funext (P (base p)) (\ _ → S) (\ _ → seg-S)) in
    let seg-C : is-segal C :=
      is-segal-extension-type extext 2 Δ¹ (\ s → P (base (1₂ , s)) → S)
        (\ s → is-segal-function-type funext (P (base (1₂ , s))) (\ _ → S) (\ _ → seg-S)) in
    let eta : hom A h (extend (eval h)) := unit-of-extension-from-right-edge h in
    let extend-hom := ap-hom C A extend (eval h) g in
    is-equiv-on-homs-into-extended-object A C seg-A seg-C h (extend (eval h)) (extend g)
      eta (unit-of-extension-from-right-edge (extend g)) (unit-is-identity-on-extension-from-right-edge g)
      (eval h) g (ap-hom A C eval h (extend g)) extend-hom
      (\ e p → eval (witness-comp-is-segal A seg-A h (extend (eval h)) (extend g) eta (extend-hom e) p))
      (\ k (t , s) → unit-of-extension-from-right-edge (k s) t)

#def right-edge-restriction-adjunction uses (B S P base rho funext extext inner-P rezk-P lifts)
  ( seg-S : is-segal S)
  : is-transposing-adj functor-sections-on-horizontal-neighborhood functor-sections-on-right-edge
      restrict-functor-sections-to-right-edge extend-functor-sections-from-right-edge
  :=
    \ h g → inv-equiv (hom functor-sections-on-horizontal-neighborhood h (extend-functor-sections-from-right-edge g))
      (hom functor-sections-on-right-edge (restrict-functor-sections-to-right-edge h) g)
      (ap-hom functor-sections-on-horizontal-neighborhood functor-sections-on-right-edge
        restrict-functor-sections-to-right-edge h (extend-functor-sections-from-right-edge g) ,
        is-equiv-restrict-homs-into-right-edge-extension seg-S h g)

#end horizontal-edge-transport
```

## Comparison of hom types

The two adjunctions have the same category of sections on the
right edge. Both transpose a morphism into an extended section
by evaluation on that edge. This identifies the restriction map
on those hom types with the identity in the common presentation.

```rzk
#def is-equiv-restrict-triangle-homs-into-right-edge-extension
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( base : Δ² → B)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( seg-S : is-segal S)
  ( h : (p : Δ²) → P (base p) → S)
  ( g : functor-sections-on-right-edge B S P base)
  : let T := functor-sections-on-horizontal-neighborhood B S P base (\ _ → TOP) in
    let H := functor-sections-on-horizontal-neighborhood B S P base (\ s → s ≡ 0₂) in
    let to-horn : T → H := \ f p → f p in
    let end-T := extend-functor-sections-from-right-edge B S P base (\ _ → TOP) funext extext inner-P rezk-P lifts g in
    is-equiv (hom T h end-T) (hom H (to-horn h) (to-horn end-T)) (ap-hom T H to-horn h end-T)
  :=
    let T : U := functor-sections-on-horizontal-neighborhood B S P base (\ _ → TOP) in
    let H : U := functor-sections-on-horizontal-neighborhood B S P base (\ s → s ≡ 0₂) in
    let R : U := functor-sections-on-right-edge B S P base in
    let to-horn : T → H := \ f p → f p in
    let end-T := extend-functor-sections-from-right-edge B S P base (\ _ → TOP) funext extext inner-P rezk-P lifts g in
    let end-H := extend-functor-sections-from-right-edge B S P base (\ s → s ≡ 0₂) funext extext inner-P rezk-P lifts g in
    let eval-T := restrict-functor-sections-to-right-edge B S P base (\ _ → TOP) in
    let eval-H := restrict-functor-sections-to-right-edge B S P base (\ s → s ≡ 0₂) in
    let X : U := hom T h end-T in
    let Y : U := hom H (to-horn h) end-H in
    let Z : U := hom R (eval-T h) g in
    let m : X → Y := ap-hom T H to-horn h end-T in
    let v : Y → Z := ap-hom H R eval-H (to-horn h) end-H in
    let e-v := is-equiv-restrict-homs-into-right-edge-extension B S P base (\ s → s ≡ 0₂)
      funext extext inner-P rezk-P lifts seg-S (to-horn h) g in
    let e-vm := is-equiv-restrict-homs-into-right-edge-extension B S P base (\ _ → TOP)
      funext extext inner-P rezk-P lifts seg-S h g in
    is-equiv-right-factor X Y Z m v e-v e-vm
```

## Sections that invert horizontal transport

For a Rezk target, a section comes from the right edge up to
equality precisely when it sends each horizontal transport
arrow to an isomorphism. This gives an equivalence from the
right-edge section type to the corresponding subtype of
sections over the neighborhood.

```rzk
#section right-edge-local-sections

#variables B S : U
#variable P : B → U
#variable base : Δ² → B
#variable rho : 2 → TOPE
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable rezk-S : is-rezk S

#def extend-right-edge-restriction uses (B S P base rho funext extext inner-P rezk-P lifts)
  ( h : functor-sections-on-horizontal-neighborhood B S P base rho)
  : functor-sections-on-horizontal-neighborhood B S P base rho
  :=
    extend-functor-sections-from-right-edge B S P base rho funext extext inner-P rezk-P lifts
      (restrict-functor-sections-to-right-edge B S P base rho h)

#def inverts-horizontal-unit-at-point uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  ( h : functor-sections-on-horizontal-neighborhood B S P base rho)
  ( p : horizontal-neighborhood rho)
  ( x : P (base p))
  : U
  :=
    is-iso-arrow S (first rezk-S) (h p x) (extend-right-edge-restriction h p x)
      (\ r → unit-of-extension-from-right-edge B S P base rho funext extext inner-P rezk-P lifts h r p x)

#def inverts-horizontal-transport uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  ( h : functor-sections-on-horizontal-neighborhood B S P base rho)
  : U
  := (p : horizontal-neighborhood rho) → (x : P (base p)) → inverts-horizontal-unit-at-point h p x

#def is-prop-inverts-horizontal-transport uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  ( h : functor-sections-on-horizontal-neighborhood B S P base rho)
  : is-prop (inverts-horizontal-transport h)
  :=
    is-prop-shape-type-is-locally-prop (naiveextext-extext extext) (2 × 2) (horizontal-neighborhood rho)
      (\ p → (x : P (base p)) → inverts-horizontal-unit-at-point h p x)
      (\ p → is-prop-fiberwise-prop funext (P (base p)) (inverts-horizontal-unit-at-point h p)
        (\ x → is-prop-is-iso-arrow extext S (first rezk-S) (h p x) (extend-right-edge-restriction h p x)
          (\ r → unit-of-extension-from-right-edge B S P base rho funext extext inner-P rezk-P lifts h r p x)))

#def inverts-horizontal-transport-of-extension uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  ( g : functor-sections-on-right-edge B S P base)
  : inverts-horizontal-transport
      (extend-functor-sections-from-right-edge B S P base rho funext extext inner-P rezk-P lifts g)
  :=
    let A := functor-sections-on-horizontal-neighborhood B S P base rho in
    let h := extend-functor-sections-from-right-edge B S P base rho funext extext inner-P rezk-P lifts g in
    let eta := unit-of-extension-from-right-edge B S P base rho funext extext inner-P rezk-P lifts h in
    let eta-id := unit-is-identity-on-extension-from-right-edge B S P base rho funext extext inner-P rezk-P lifts g in
    \ p x →
      let D := hom A h h in
      let at-point : D → hom S (h p x) (h p x) := \ k r → k r p x in
      transport D (\ k → is-iso-arrow S (first rezk-S) (h p x) (h p x) (at-point k))
        (id-hom A h) eta (rev D eta (id-hom A h) eta-id)
        (is-iso-arrow-id-hom S (first rezk-S) (h p x))

#def path-to-extension-if-inverts-horizontal-transport uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  ( h : functor-sections-on-horizontal-neighborhood B S P base rho)
  ( local : inverts-horizontal-transport h)
  : h = extend-right-edge-restriction h
  :=
    let h' := extend-right-edge-restriction h in
    let F : horizontal-neighborhood rho → U := \ p → P (base p) → S in
    naiveextext-extext extext (2 × 2) (horizontal-neighborhood rho) (\ _ → BOT) F (\ _ → recBOT)
      h h'
      (\ p → eq-htpy funext (P (base p)) (\ _ → S) (h p) (h' p)
        (\ x → eq-iso-is-rezk S rezk-S (h p x) (h' p x)
          ((\ r → unit-of-extension-from-right-edge B S P base rho funext extext inner-P rezk-P lifts h r p x) , local p x)))

#def horizontal-transport-inverting-sections uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  : U
  := Σ (h : functor-sections-on-horizontal-neighborhood B S P base rho) , inverts-horizontal-transport h

#def equiv-right-edge-sections-and-horizontal-transport-inverting-sections
  uses (B S P base rho funext extext inner-P rezk-P lifts rezk-S)
  : Equiv (functor-sections-on-right-edge B S P base) horizontal-transport-inverting-sections
  :=
    let A := functor-sections-on-horizontal-neighborhood B S P base rho in
    let R := functor-sections-on-right-edge B S P base in
    let res := restrict-functor-sections-to-right-edge B S P base rho in
    let extend := extend-functor-sections-from-right-edge B S P base rho funext extext inner-P rezk-P lifts in
    let map : R → horizontal-transport-inverting-sections := \ g → (extend g , inverts-horizontal-transport-of-extension g) in
    let inv : horizontal-transport-inverting-sections → R := \ w → res (first w) in
    let sec : (w : horizontal-transport-inverting-sections) → map (inv w) = w := \ (h , mark) →
      let f := extend (res h) in
      let path : f = h := rev A h f (path-to-extension-if-inverts-horizontal-transport h mark) in
      subtype-eq-reflection A inverts-horizontal-transport is-prop-inverts-horizontal-transport
        (map (res h)) (h , mark) path in
    (map , ((inv , \ _ → refl) , (inv , sec)))

#end right-edge-local-sections
```

In particular, a section on the horn that inverts horizontal
transport has a unique extension among the sections that also
invert horizontal transport on the triangle.

```rzk
#section restriction-of-transport-inverting-sections

#variables B S : U
#variable P : B → U
#variable base : Δ² → B
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable rezk-S : is-rezk S

#def horizontal-transport-inverting-triangle-sections
  uses (B S P base funext extext inner-P rezk-P lifts rezk-S)
  : U
  :=
    horizontal-transport-inverting-sections B S P base (\ _ → TOP) funext extext inner-P rezk-P lifts rezk-S

#def horizontal-transport-inverting-horn-sections
  uses (B S P base funext extext inner-P rezk-P lifts rezk-S)
  : U
  :=
    horizontal-transport-inverting-sections B S P base (\ s → s ≡ 0₂) funext extext inner-P rezk-P lifts rezk-S

#def restrict-horizontal-transport-inverting-sections
  uses (B S P base funext extext inner-P rezk-P lifts rezk-S)
  : horizontal-transport-inverting-triangle-sections → horizontal-transport-inverting-horn-sections
  := \ (h , mark) → (\ p → h p , \ p → mark p)

#def is-equiv-restrict-horizontal-transport-inverting-sections
  uses (B S P base funext extext inner-P rezk-P lifts rezk-S)
  : is-equiv horizontal-transport-inverting-triangle-sections horizontal-transport-inverting-horn-sections
      restrict-horizontal-transport-inverting-sections
  :=
    let A := horizontal-transport-inverting-triangle-sections in
    let H := horizontal-transport-inverting-horn-sections in
    let R := functor-sections-on-right-edge B S P base in
    let triangle-equiv := equiv-right-edge-sections-and-horizontal-transport-inverting-sections B S P base (\ _ → TOP)
      funext extext inner-P rezk-P lifts rezk-S in
    let horn-equiv := equiv-right-edge-sections-and-horizontal-transport-inverting-sections B S P base (\ s → s ≡ 0₂)
      funext extext inner-P rezk-P lifts rezk-S in
    let compare : (g : R) → restrict-horizontal-transport-inverting-sections (first triangle-equiv g) = first horn-equiv g :=
      \ g → subtype-eq-reflection (functor-sections-on-horizontal-neighborhood B S P base (\ s → s ≡ 0₂))
        (inverts-horizontal-transport B S P base (\ s → s ≡ 0₂) funext extext inner-P rezk-P lifts rezk-S)
        (is-prop-inverts-horizontal-transport B S P base (\ s → s ≡ 0₂) funext extext inner-P rezk-P lifts rezk-S)
        (restrict-horizontal-transport-inverting-sections (first triangle-equiv g)) (first horn-equiv g) refl in
    is-equiv-left-factor R A H (first triangle-equiv) (second triangle-equiv) restrict-horizontal-transport-inverting-sections
      (is-equiv-homotopy R H (\ g → restrict-horizontal-transport-inverting-sections (first triangle-equiv g))
        (first horn-equiv) compare (second horn-equiv))

#end restriction-of-transport-inverting-sections
```
