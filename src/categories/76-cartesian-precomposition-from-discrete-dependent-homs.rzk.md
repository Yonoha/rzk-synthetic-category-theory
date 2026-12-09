# Cartesian precomposition from discrete dependent arrow types

For a Rezk target, the normalization of a right outer horn
filler is invertible if the dependent arrow types in the mapping
family are discrete. The argument first restricts the normalization
to the left edge, then uses the two endpoints of each vertical edge
of the triangle. A transformation between sections of an interval
is invertible if its endpoints are invertible and the types of
sections with fixed endpoints are discrete.

```rzk
#lang rzk-1

#def is-iso-arrow-from-a-lift-to-a-discrete-fiber
  ( A B : U)
  ( seg-A : is-segal A)
  ( f : A → B)
  ( x y : A)
  ( k : hom A x y)
  ( disc-F : is-discrete (fib A B f (f y)))
  ( p : f x = f y)
  ( q : (t : Δ¹) → (f (k t) = f y) [t ≡ 0₂ ↦ p, t ≡ 1₂ ↦ refl])
  : is-iso-arrow A seg-A x y k
  :=
    let F : U := fib A B f (f y) in
    let a : F := (x , p) in
    let b : F := (y , refl) in
    let l : hom F a b := \ t → (k t , q t) in
    let r : a = b := path-from-arrow-in-discrete F disc-F a b l in
    let pr : F → A := \ z → first z in
    let eq : hom-eq F a b r = l :=
      second (has-section-is-equiv (a = b) (hom F a b) (hom-eq F a b) (disc-F a b)) l in
    let m : x = y := ap F A a b pr r in
    let compute-m : hom-eq A x y m = k :=
      let H : U := hom A x y in
      let w : H := \ t → pr (hom-eq F a b r t) in
      concat H (hom-eq A x y m) w k
        (rev H w (hom-eq A x y m) (hom-eq-natural-under-map F A pr a b r))
        (ap (hom F a b) H (hom-eq F a b r) l (\ h t → first (h t)) eq) in
    transport (hom A x y) (is-iso-arrow A seg-A x y) (hom-eq A x y m) k compute-m
      (is-iso-arrow-hom-eq A seg-A x y m)

#def path-to-endpoint-of-iso-arrow
  ( S : U)
  ( rezk-S : is-rezk S)
  ( x y : S)
  ( k : hom S x y)
  ( iso-k : is-iso-arrow S (first rezk-S) x y k)
  : Σ (p : x = y) , (t : Δ¹) → (k t =_{S} y) [t ≡ 0₂ ↦ p, t ≡ 1₂ ↦ refl]
  :=
    let p : x = y := eq-iso-is-rezk S rezk-S x y (k , iso-k) in
    let q : hom-eq S x y p = k := compute-first-iso-eq-eq-iso-is-rezk S rezk-S x y (k , iso-k) in
    let D : hom S x y → U := \ h → (t : Δ¹) → (h t =_{S} y) [t ≡ 0₂ ↦ p, t ≡ 1₂ ↦ refl] in
    (p , transport (hom S x y) D (hom-eq S x y p) k q
      (ind-path S x
        (\ y' p' → (t : Δ¹) → (hom-eq S x y' p' t =_{S} y') [t ≡ 0₂ ↦ p', t ≡ 1₂ ↦ refl])
        (\ _ → refl) y p))

#def equiv-eval-boundary-of-interval
  ( extext : ExtExt)
  ( Q : Δ¹ → U)
  : Equiv ((t : ∂Δ¹) → Q t) (product (Q 0₂) (Q 1₂))
  :=
    let A : U := (t : ∂Δ¹) → Q t in
    let C : U := product (Q 0₂) (Q 1₂) in
    let ev : A → C := \ h → (h 0₂ , h 1₂) in
    let make : C → A := \ (x , y) t → recOR (t ≡ 0₂ ↦ x , t ≡ 1₂ ↦ y) in
    ( ev
    , ( (make , \ h →
          naiveextext-extext extext 2 ∂Δ¹ (\ _ → BOT) (\ t → Q t) (\ _ → recBOT)
            (make (ev h)) h (\ t → recOR (t ≡ 0₂ ↦ refl , t ≡ 1₂ ↦ refl)))
      , (make , \ _ → refl)))

#def equiv-fixed-endpoint-sections-and-fiber-of-endpoint-evaluation
  ( extext : ExtExt)
  ( Q : Δ¹ → U)
  ( x : Q 0₂)
  ( y : Q 1₂)
  : Equiv ((t : Δ¹) → Q t [t ≡ 0₂ ↦ x, t ≡ 1₂ ↦ y])
      (fib ((t : Δ¹) → Q t) (product (Q 0₂) (Q 1₂)) (\ h → (h 0₂ , h 1₂)) (x , y))
  :=
    let X : U := (t : Δ¹) → Q t in
    let A : U := (t : ∂Δ¹) → Q t in
    let C : U := product (Q 0₂) (Q 1₂) in
    let restrict : X → A := \ h t → h t in
    let eval : X → C := \ h → (h 0₂ , h 1₂) in
    let boundary : A := \ t → recOR (t ≡ 0₂ ↦ x , t ≡ 1₂ ↦ y) in
    let T : U := (t : Δ¹) → Q t [t ≡ 0₂ ↦ x, t ≡ 1₂ ↦ y] in
    let W : U := (t : Δ¹) → Q t [∂Δ¹ t ↦ boundary t] in
    let e : Equiv T W := (\ h t → h t , ((\ h t → h t , \ _ → refl) , (\ h t → h t , \ _ → refl))) in
    let mid : U := fib X A restrict boundary in
    let boundary-eval := equiv-eval-boundary-of-interval extext Q in
    let square : Equiv-of-maps X A restrict X C eval :=
      (((identity X , first boundary-eval) , \ _ → refl) , (is-equiv-identity X , second boundary-eval)) in
    equiv-comp T mid (fib X C eval (x , y))
      (equiv-comp T W mid e (extension-type-weakening 2 Δ¹ ∂Δ¹ Q boundary))
      (Equiv-of-fibers-Equiv-of-maps X A restrict X C eval square boundary)

#def is-iso-arrow-between-interval-sections-if-iso-at-endpoints
  ( extext : ExtExt)
  ( Q : Δ¹ → U)
  ( rezk-Q : (t : Δ¹) → is-rezk (Q t))
  ( disc-extensions : (x : Q 0₂) → (y : Q 1₂) → is-discrete ((t : Δ¹) → Q t [t ≡ 0₂ ↦ x, t ≡ 1₂ ↦ y]))
  ( h k : (t : Δ¹) → Q t)
  ( a : hom ((t : Δ¹) → Q t) h k)
  ( i0 : is-iso-arrow (Q 0₂) (first (rezk-Q 0₂)) (h 0₂) (k 0₂) (\ r → a r 0₂))
  ( i1 : is-iso-arrow (Q 1₂) (first (rezk-Q 1₂)) (h 1₂) (k 1₂) (\ r → a r 1₂))
  : is-iso-arrow ((t : Δ¹) → Q t) (is-segal-extension-type extext 2 Δ¹ Q (\ t → first (rezk-Q t))) h k a
  :=
    let A : U := (t : Δ¹) → Q t in
    let C : U := product (Q 0₂) (Q 1₂) in
    let ev : A → C := \ h' → (h' 0₂ , h' 1₂) in
    let X : U := (t : Δ¹) → Q t [t ≡ 0₂ ↦ k 0₂, t ≡ 1₂ ↦ k 1₂] in
    let F : U := fib A C ev (ev k) in
    let disc-F : is-discrete F :=
      equiv-preserve-discreteness extext F X
        (inv-equiv X F (equiv-fixed-endpoint-sections-and-fiber-of-endpoint-evaluation extext Q (k 0₂) (k 1₂)))
        (disc-extensions (k 0₂) (k 1₂)) in
    let (p0 , q0) := path-to-endpoint-of-iso-arrow (Q 0₂) (rezk-Q 0₂) (h 0₂) (k 0₂) (\ r → a r 0₂) i0 in
    let (p1 , q1) := path-to-endpoint-of-iso-arrow (Q 1₂) (rezk-Q 1₂) (h 1₂) (k 1₂) (\ r → a r 1₂) i1 in
    let p : ev h = ev k := path-product (Q 0₂) (Q 1₂) (h 0₂) (k 0₂) (h 1₂) (k 1₂) p0 p1 in
    let q : (r : Δ¹) → (ev (a r) = ev k) [r ≡ 0₂ ↦ p, r ≡ 1₂ ↦ refl] :=
      \ r → path-product (Q 0₂) (Q 1₂) (a r 0₂) (k 0₂) (a r 1₂) (k 1₂) (q0 r) (q1 r) in
    is-iso-arrow-from-a-lift-to-a-discrete-fiber A C
      (is-segal-extension-type extext 2 Δ¹ Q (\ t → first (rezk-Q t))) ev h k a disc-F p q

#def has-discrete-dependent-homs
  ( B : U)
  ( Q : B → U)
  : U
  := (a b : B) → (u : hom B a b) → (x : Q a) → (y : Q b) → is-discrete (dhom B a b u Q x y)

#def has-discrete-dependent-homs-in-inner-family
  ( extext : ExtExt)
  ( B : U)
  ( Q : B → U)
  ( inner-Q : is-inner-family B Q)
  : has-discrete-dependent-homs B Q
  := is-discrete-dependent-hom-in-inner-family extext B Q inner-Q

#def is-iso-at-point-of-arrow-between-outer-horn-fillers
  ( extext : ExtExt)
  ( B : U)
  ( Q : B → U)
  ( rezk-Q : (b : B) → is-rezk (Q b))
  ( disc-hom : has-discrete-dependent-homs B Q)
  ( base : Δ² → B)
  ( boundary : (p : right-and-diagonal-horn) → Q (base p))
  ( h k : (p : Δ²) → Q (base p) [right-and-diagonal-horn p ↦ boundary p])
  ( a : hom ((p : Δ²) → Q (base p) [right-and-diagonal-horn p ↦ boundary p]) h k)
  ( p : Δ²)
  : is-iso-arrow (Q (base p)) (first (rezk-Q (base p))) (h p) (k p) (\ r → a r p)
  :=
    let (t , s) := p in
    let l : hom B (base (0₂ , 0₂)) (base (1₂ , 0₂)) := \ r → base (r , 0₂) in
    let L : U := dhom B (base (0₂ , 0₂)) (base (1₂ , 0₂)) l Q (boundary (0₂ , 0₂)) (boundary (1₂ , 0₂)) in
    let disc-L : is-discrete L :=
      disc-hom (base (0₂ , 0₂)) (base (1₂ , 0₂)) l (boundary (0₂ , 0₂)) (boundary (1₂ , 0₂)) in
    let hl : L := \ r → h (r , 0₂) in
    let kl : L := \ r → k (r , 0₂) in
    let al : hom L hl kl := \ r d → a r (d , 0₂) in
    let end0 : is-iso-arrow (Q (base (t , 0₂))) (first (rezk-Q (base (t , 0₂)))) (h (t , 0₂)) (k (t , 0₂))
        (\ r → a r (t , 0₂)) :=
      ap-hom-is-iso-arrow L (Q (base (t , 0₂))) (is-segal-is-discrete extext L disc-L)
        (first (rezk-Q (base (t , 0₂)))) (\ e → e t) hl kl al
        (has-iso-arrows-is-discrete extext L disc-L hl kl al) in
    let v : hom B (base (t , 0₂)) (base (t , t)) := \ d → base (t , inf t d) in
    let K : Δ¹ → U := \ d → Q (v d) in
    let C : U := (d : Δ¹) → K d in
    let hv : C := \ d → h (t , inf t d) in
    let kv : C := \ d → k (t , inf t d) in
    let av : hom C hv kv := \ r d → a r (t , inf t d) in
    let dK : (x : K 0₂) → (y : K 1₂) → is-discrete ((d : Δ¹) → K d [d ≡ 0₂ ↦ x, d ≡ 1₂ ↦ y]) :=
      \ x y → disc-hom (base (t , 0₂)) (base (t , t)) v x y in
    let seg-C : is-segal C := is-segal-extension-type extext 2 Δ¹ K (\ d → first (rezk-Q (v d))) in
    let av-iso : is-iso-arrow C seg-C hv kv av :=
      is-iso-arrow-between-interval-sections-if-iso-at-endpoints extext K (\ d → rezk-Q (v d)) dK hv kv av
        end0 (is-iso-arrow-id-hom (Q (base (t , t))) (first (rezk-Q (base (t , t)))) (boundary (t , t))) in
    ap-hom-is-iso-arrow C (Q (base p)) seg-C (first (rezk-Q (base p))) (\ e → e s) hv kv av av-iso

#def strict-relative-arrow-over-horn-identity
  ( Q : Δ² → U)
  ( bndry : (p : right-and-diagonal-horn) → Q p)
  ( h k : (p : Δ²) → Q p [right-and-diagonal-horn p ↦ bndry p])
  ( eta : hom ((p : Δ²) → Q p) (\ p → h p) (\ p → k p))
  ( restriction-id :
    let H : U := (p : right-and-diagonal-horn) → Q p in
    (\ r p → eta r p) =_{hom H bndry bndry} id-hom H bndry)
  : let F : U := (p : Δ²) → Q p [right-and-diagonal-horn p ↦ bndry p] in
    let X : U := hom ((p : Δ²) → Q p) (\ p → h p) (\ p → k p) in
    Σ (a : hom F h k) , (\ r p → a r p) =_{X} eta
  :=
    let F : U := (p : Δ²) → Q p [right-and-diagonal-horn p ↦ bndry p] in
    let X : U := hom ((p : Δ²) → Q p) (\ p → h p) (\ p → k p) in
    let H : U := (p : right-and-diagonal-horn) → Q p in
    let K : Δ² → U := \ p → hom (Q p) (h p) (k p) in
    let Y : U := (p : right-and-diagonal-horn) → K p in
    let c : Y := \ p → id-hom (Q p) (bndry p) in
    let A : U := (p : Δ²) → K p in
    let W : U := fib A Y (\ n p → n p) c in
    let witness : W :=
      ( (\ p r → eta r p)
      , ap (hom H bndry bndry) Y (\ r p → eta r p) (id-hom H bndry) (\ n p r → n r p) restriction-id) in
    let (l , eq-witness) :=
      section-extension-type-weakening' (2 × 2) Δ² (\ p → right-and-diagonal-horn p) K c witness in
    let a : hom F h k := \ r p → l p r in
    (a , ap W X (l , refl) witness (\ w r p → first w p r) eq-witness)

#section normalization-from-discrete-dependent-homs

#variable funext : FunExt
#variable extext : ExtExt
#variables B S : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable rezk-S : is-rezk S
#variable disc-hom : has-discrete-dependent-homs B (\ b → P b → S)

#def pointwise-invertible-normalization-from-discrete-dependent-homs
  uses (funext extext B S P inner-P rezk-P lifts rezk-S disc-hom)
  ( base : Δ² → B)
  ( g : functor-sections-on-diagonal B P base S)
  : pointwise-diagonal-normalization-is-iso funext extext B S P inner-P rezk-P lifts base g (first rezk-S)
  :=
    \ h p x →
      let Q : B → U := \ b → P b → S in
      let rezk-Q : (b : B) → is-rezk (Q b) := \ b →
        is-rezk-function-type funext extext (P b) (\ _ → S) (\ _ → rezk-S) in
      let A : U := (q : Δ²) → Q (base q) in
      let H : U := (q : right-and-diagonal-horn) → Q (base q) in
      let bndry : H := normalized-diagonal-outer-horn funext extext B P inner-P rezk-P lifts base S g in
      let k := chosen-diagonal-outer-horn-filler funext extext B P inner-P rezk-P lifts base S g in
      let X : U := hom A (\ q → h q) (\ q → k q) in
      let eta : X := unit-of-diagonal-section-extension funext extext B P inner-P rezk-P lifts base S (\ _ → TOP)
        (\ q → h q) in
      let eta-horn-id : (\ r q → eta r q) =_{hom H bndry bndry} id-hom H bndry :=
        unit-is-identity-on-extension-from-diagonal funext extext B P inner-P rezk-P lifts base S
          (\ t → t ≡ 1₂) g in
      let (a , eq-eta) := strict-relative-arrow-over-horn-identity
        (\ q → Q (base q)) bndry h k eta eta-horn-id in
      let iso-a := is-iso-at-point-of-arrow-between-outer-horn-fillers extext B Q rezk-Q disc-hom base bndry h k a p in
      let Hx : U := hom S (h p x) (k p x) in
      let eval : X → Hx := \ z r → z r p x in
      transport Hx (is-iso-arrow S (first rezk-S) (h p x) (k p x)) (\ r → a r p x) (eval eta)
        (ap X Hx (\ r q → a r q) eta eval eq-eta)
        (ap-hom-is-iso-arrow (Q (base p)) S (first (rezk-Q (base p))) (first rezk-S)
          (\ f → f x) (h p) (k p) (\ r → a r p) iso-a)

#def is-contr-precomposition-factorizations-from-discrete-dependent-homs
  uses (funext extext B S P inner-P rezk-P lifts rezk-S disc-hom)
  ( base : Δ² → B)
  ( g : functor-sections-on-diagonal B P base S)
  : is-contr (precomposition-factorizations funext extext B S P inner-P rezk-P lifts base g)
  :=
    let E : U := diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S g in
    let F : U := precomposition-factorizations funext extext B S P inner-P rezk-P lifts base g in
    is-contr-equiv-is-contr E F (equiv-outer-horn-fillers-and-precomposition-factorizations
      funext extext B S P inner-P rezk-P lifts base g)
      (is-contr-outer-horn-fillers-if-pointwise-normalization-is-iso
        funext extext B S P inner-P rezk-P lifts base g rezk-S
        (pointwise-invertible-normalization-from-discrete-dependent-homs base g))

#def has-cartesian-lifts-fiberwise-functor-family-from-discrete-dependent-homs
  uses (funext extext B S P inner-P rezk-P lifts rezk-S disc-hom)
  : has-cartesian-lifts B (\ b → P b → S)
  :=
    has-cartesian-lifts-from-factorizations-over-raw-triangles B (\ b → P b → S)
      (\ b c v g x → g (cocartesian-transport-in-family B P lifts b c v x))
      (lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts S)
      (\ base _ _ h → is-contr-precomposition-factorizations-from-discrete-dependent-homs base (\ t → h t))

#end normalization-from-discrete-dependent-homs
```
