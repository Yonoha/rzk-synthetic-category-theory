# Terminal fillers for the precomposition edge

The diagonal adjunctions for a triangle and its outer horn have the
same right-adjoint extensions after restriction. For every triangle
with the prescribed outer horn, restriction on arrows into the
extended triangle is an equivalence. Its fiber over the identity of
the prescribed horn is the type of arrows of fillers. Consequently
the extended triangle is a terminal filler.

```rzk
#lang rzk-1

#section relative-outside-horn-adjunction

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable base : Δ² → B
#variable S : U
#variable seg-S : is-segal S

#def diagonal-extension-on-full-triangle uses (funext extext B P inner-P rezk-P lifts base S)
  : functor-sections-on-diagonal B P base S → ((p : Δ²) → P (base p) → S)
  :=
    \ g p → extend-functor-sections-from-diagonal funext extext B P inner-P rezk-P lifts base S (\ _ → TOP) g p

#variable g : functor-sections-on-diagonal B P base S

#def normalized-diagonal-outer-horn uses (funext extext B P inner-P rezk-P lifts base S g)
  ( p : right-and-diagonal-horn)
  : P (base p) → S
  := diagonal-extension-on-full-triangle g p

#def normalized-diagonal-outer-horn-is-given-by-its-sides
  uses (funext extext B P inner-P rezk-P lifts base S g)
  : normalized-diagonal-outer-horn =
    (\ (t , s) →
      recOR (t ≡ s ↦ g t,
        t ≡ 1₂ ↦ lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts
          S (base (1₂ , 0₂)) (base (1₂ , 1₂)) (\ r → base (1₂ , r)) (g 1₂) s))
  :=
    let Q : right-and-diagonal-horn → U := \ p → P (base p) → S in
    naiveextext-extext extext (2 × 2) right-and-diagonal-horn (\ _ → BOT) Q (\ _ → recBOT)
      normalized-diagonal-outer-horn
      (\ (t , s) →
        recOR (t ≡ s ↦ g t ,
          t ≡ 1₂ ↦ lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts
            S (base (1₂ , 0₂)) (base (1₂ , 1₂)) (\ r → base (1₂ , r)) (g 1₂) s))
      (\ (t , s) → recOR (t ≡ s ↦ refl , t ≡ 1₂ ↦ refl))

#def diagonal-outer-horn-fillers uses (funext extext B P inner-P rezk-P lifts base S g) : U :=
  (p : Δ²) → (P (base p) → S) [right-and-diagonal-horn p ↦ normalized-diagonal-outer-horn p]

#def chosen-diagonal-outer-horn-filler uses (funext extext B P inner-P rezk-P lifts base S g)
  : diagonal-outer-horn-fillers
  := \ p → diagonal-extension-on-full-triangle g p

#def is-equiv-restrict-homs-into-diagonal-extension-to-outer-horn
  uses (funext extext B P inner-P rezk-P lifts base S seg-S g)
  ( h : (p : Δ²) → P (base p) → S)
  : is-equiv
      (hom ((p : Δ²) → P (base p) → S) h (diagonal-extension-on-full-triangle g))
      (hom ((p : right-and-diagonal-horn) → P (base p) → S) (\ p → h p) normalized-diagonal-outer-horn)
      (\ k t p → k t p)
  :=
    let A : U := (p : Δ²) → P (base p) → S in
    let H : U := (p : right-and-diagonal-horn) → P (base p) → S in
    let D : U := functor-sections-on-diagonal B P base S in
    let Q : Δ² → U := \ p → P (base p) → S in
    let seg-A : is-segal A :=
      is-segal-extension-type extext (2 × 2) Δ² Q (\ p →
        is-segal-function-type funext (P (base p)) (\ _ → S) (\ _ → seg-S)) in
    let seg-H : is-segal H :=
      is-segal-extension-type extext (2 × 2) right-and-diagonal-horn (\ p → Q p) (\ p →
        is-segal-function-type funext (P (base p)) (\ _ → S) (\ _ → seg-S)) in
    let seg-D : is-segal D :=
      is-segal-extension-type extext 2 Δ¹ (\ t → Q (t , t)) (\ t →
        is-segal-function-type funext (P (base (t , t))) (\ _ → S) (\ _ → seg-S)) in
    let X : U := hom A h (diagonal-extension-on-full-triangle g) in
    let Y : U := hom H (\ p → h p) normalized-diagonal-outer-horn in
    let Z : U := hom D (\ t → h (t , t)) g in
    let to-H : X → Y := \ k t p → k t p in
    let to-D : Y → Z := \ k r t → k r (t , t) in
    let eq-A :=
      is-equiv-restrict-homs-into-diagonal-extension funext extext B P inner-P rezk-P lifts base S (\ _ → TOP)
        seg-A seg-D h g in
    let eq-H :=
      is-equiv-restrict-homs-into-diagonal-extension funext extext B P inner-P rezk-P lifts base S (\ t → t ≡ 1₂)
        seg-H seg-D (\ p → h p) g in
    is-equiv-right-factor X Y Z to-H to-D eq-H eq-A

#def is-final-chosen-diagonal-outer-horn-filler
  uses (funext extext B P inner-P rezk-P lifts base S seg-S g)
  : is-final diagonal-outer-horn-fillers chosen-diagonal-outer-horn-filler
  :=
    \ h →
      let F : U := diagonal-outer-horn-fillers in
      let A : U := (p : Δ²) → P (base p) → S in
      let H : U := (p : right-and-diagonal-horn) → P (base p) → S in
      let target : F := chosen-diagonal-outer-horn-filler in
      let h-full : A := \ p → h p in
      let g-full : A := diagonal-extension-on-full-triangle g in
      let bndry : H := normalized-diagonal-outer-horn in
      let X : U := hom A h-full g-full in
      let Y : U := hom H bndry bndry in
      let restrict : X → Y := \ k t p → k t p in
      let eq-restrict := is-equiv-restrict-homs-into-diagonal-extension-to-outer-horn h-full in
      let K : Δ² → U := \ p → hom (P (base p) → S) (h-full p) (g-full p) in
      let hom-H : (p : right-and-diagonal-horn) → K p := \ p → id-hom (P (base p) → S) (bndry p) in
      let local : U := (p : Δ²) → K p [right-and-diagonal-horn p ↦ hom-H p] in
      let transpose-local : hom F h target → local := \ f p t → f t p in
      let uncurry-local : local → hom F h target := \ f t p → f p t in
      let rel-comp := extension-type-weakening (2 × 2) Δ² (\ p → right-and-diagonal-horn p) K hom-H in
      let point-X : U := (p : Δ²) → K p in
      let point-Y : U := (p : right-and-diagonal-horn) → K p in
      let point-restrict : point-X → point-Y := \ f p → f p in
      let swap-X : X → point-X := \ f p t → f t p in
      let unswap-X : point-X → X := \ f t p → f p t in
      let swap-Y : Y → point-Y := \ f p t → f t p in
      let unswap-Y : point-Y → Y := \ f t p → f p t in
      let square : Equiv-of-maps X Y restrict point-X point-Y point-restrict :=
        (((swap-X , swap-Y) , \ _ → refl) ,
          (((unswap-X , \ _ → refl) , (unswap-X , \ _ → refl)) ,
           ((unswap-Y , \ _ → refl) , (unswap-Y , \ _ → refl)))) in
      let eq-point := is-equiv-Equiv-is-equiv' X Y restrict point-X point-Y point-restrict square eq-restrict in
      let weak-fiber : U := fib point-X point-Y point-restrict hom-H in
      is-contr-equiv-is-contr' (hom F h target) weak-fiber
        (equiv-comp (hom F h target) local weak-fiber
          (transpose-local , ((uncurry-local , \ _ → refl) , (uncurry-local , \ _ → refl))) rel-comp)
        (is-contr-map-is-equiv point-X point-Y point-restrict eq-point hom-H)

#def is-weakly-contractible-diagonal-outer-horn-fillers
  uses (funext extext B P inner-P rezk-P lifts base S seg-S g)
  : is-weakly-contractible diagonal-outer-horn-fillers
  :=
    is-weakly-contractible-has-final-object funext diagonal-outer-horn-fillers
      chosen-diagonal-outer-horn-filler is-final-chosen-diagonal-outer-horn-filler

#end relative-outside-horn-adjunction
```

## The factorization space of the precomposition edge

For a base triangle with fixed diagonal arrow of the mapping
family, the space used to test whether precomposition is
cartesian is exactly the relative extension type above. This
identifies its terminal filler and gives its discrete reflection
universal property for the center.

```rzk

#def equiv-fillers-with-two-fixed-sides-and-factorizations
  ( B : U)
  ( Q : B → U)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( w : hom B a c)
  ( base : hom2 B a b c u v w)
  ( x : Q a)
  ( y : Q b)
  ( z : Q c)
  ( h : dhom B a c w Q x z)
  ( k : dhom B b c v Q y z)
  : Equiv
      (((t , s) : Δ²) → Q (base (t , s)) [t ≡ s ↦ h t, t ≡ 1₂ ↦ k s])
      (Σ (j : dhom B a b u Q x y) , dhom2 B a b c u v w base Q x y z j k h)
  :=
    let F : U := ((t , s) : Δ²) → Q (base (t , s)) [t ≡ s ↦ h t, t ≡ 1₂ ↦ k s] in
    let C : U := Σ (j : dhom B a b u Q x y) , dhom2 B a b c u v w base Q x y z j k h in
    let to-factors : F → C := \ T → (\ t → T (t , 0₂) , \ p → T p) in
    let to-fillers : C → F := \ (_ , T) p → T p in
    (to-factors , ((to-fillers , \ _ → refl) , (to-fillers , \ _ → refl)))

#section precomposition-factorizations

#variable funext : FunExt
#variable extext : ExtExt
#variables B S : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable base : Δ² → B
#variable h : functor-sections-on-diagonal B P base S

#def precomposition-base-0 uses (B base) : B := base (0₂ , 0₂)
#def precomposition-base-1 uses (B base) : B := base (1₂ , 0₂)
#def precomposition-base-2 uses (B base) : B := base (1₂ , 1₂)

#def precomposition-base-left uses (B base) : hom B precomposition-base-0 precomposition-base-1 :=
  \ t → base (t , 0₂)

#def precomposition-base-right uses (B base) : hom B precomposition-base-1 precomposition-base-2 :=
  \ s → base (1₂ , s)

#def precomposition-base-diagonal uses (B base) : hom B precomposition-base-0 precomposition-base-2 :=
  \ t → base (t , t)

#def precomposition-boundary-edge uses (funext extext B S P inner-P rezk-P lifts base h)
  : dhom B precomposition-base-1 precomposition-base-2 precomposition-base-right (\ q → P q → S)
      (\ x → h 1₂ (cocartesian-transport-in-family B P lifts precomposition-base-1 precomposition-base-2
        precomposition-base-right x))
      (h 1₂)
  :=
    lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts S
      precomposition-base-1 precomposition-base-2 precomposition-base-right (h 1₂)

#def precomposition-factorizations uses (funext extext B S P inner-P rezk-P lifts base h)
  : U
  :=
    let Q : B → U := \ q → P q → S in
    let g : Q precomposition-base-2 := h 1₂ in
    let g' : Q precomposition-base-1 := \ x →
      g (cocartesian-transport-in-family B P lifts precomposition-base-1 precomposition-base-2
        precomposition-base-right x) in
    Σ (j : dhom B precomposition-base-0 precomposition-base-1 precomposition-base-left Q (h 0₂) g') ,
      dhom2 B precomposition-base-0 precomposition-base-1 precomposition-base-2
        precomposition-base-left precomposition-base-right precomposition-base-diagonal
        base Q (h 0₂) g' g j precomposition-boundary-edge (\ t → h t)

#def equiv-outer-horn-fillers-and-precomposition-factorizations
  uses (funext extext B S P inner-P rezk-P lifts base h)
  : Equiv (diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S h) precomposition-factorizations
  :=
    let Q : Δ² → U := \ p → P (base p) → S in
    let H : U := (p : right-and-diagonal-horn) → Q p in
    let F : U := diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S h in
    let normalized : H := normalized-diagonal-outer-horn funext extext B P inner-P rezk-P lifts base S h in
    let specified : H := \ (t , s) → recOR (t ≡ s ↦ h t , t ≡ 1₂ ↦ precomposition-boundary-edge s) in
    let filler-type : H → U := \ bndry → (p : Δ²) → Q p [right-and-diagonal-horn p ↦ bndry p] in
    let F' : U := filler-type specified in
    let value-b : P precomposition-base-1 → S := \ x → h 1₂
      (cocartesian-transport-in-family B P lifts precomposition-base-1 precomposition-base-2
        precomposition-base-right x) in
    let to-pair : Equiv F' precomposition-factorizations :=
      equiv-fillers-with-two-fixed-sides-and-factorizations B (\ q → P q → S)
        precomposition-base-0 precomposition-base-1 precomposition-base-2
        precomposition-base-left precomposition-base-right precomposition-base-diagonal base
        (h 0₂) value-b (h 1₂) (\ t → h t) precomposition-boundary-edge in
    equiv-comp F F' precomposition-factorizations
      (equiv-transport H filler-type normalized specified
        (normalized-diagonal-outer-horn-is-given-by-its-sides funext extext B P inner-P rezk-P lifts base S h))
      to-pair

#def terminal-precomposition-factorization uses (funext extext B S P inner-P rezk-P lifts base h)
  ( seg-S : is-segal S)
  : Σ (center : precomposition-factorizations) , is-final precomposition-factorizations center
  :=
    let F : U := diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S h in
    let center : F := chosen-diagonal-outer-horn-filler funext extext B P inner-P rezk-P lifts base S h in
    let e := equiv-outer-horn-fillers-and-precomposition-factorizations in
    ( first e center
    , is-final-equiv-is-final extext F precomposition-factorizations e center
        (is-final-chosen-diagonal-outer-horn-filler funext extext B P inner-P rezk-P lifts base S seg-S h))

#def is-weakly-contractible-precomposition-factorizations
  uses (funext extext B S P inner-P rezk-P lifts base h)
  ( seg-S : is-segal S)
  : is-weakly-contractible precomposition-factorizations
  :=
    let (center , final-center) := terminal-precomposition-factorization seg-S in
    is-weakly-contractible-has-final-object funext precomposition-factorizations center final-center

#end precomposition-factorizations
```
