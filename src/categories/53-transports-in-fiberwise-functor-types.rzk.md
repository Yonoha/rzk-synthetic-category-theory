# Contravariant transport in fiberwise functor types

Fix an arrow `u : hom B a b` and a functor `g : P b → S`. For an
intermediate point of `u`, transport to the last fiber along the
remaining part of the arrow, then apply `g`. The choices of
cocartesian lifts can be fixed at the endpoints of the interval
because the type of lifts is contractible. This constructs an edge
over `u` from precomposition by `u_!` to `g`.

For a triangle ending at `g`, the same construction projects the
triangle to its diagonal. It extends its diagonal and the constructed
right edge to a triangle. When the target is discrete, a separate
argument proves uniqueness and hence the cartesian lifting property.

```rzk
#lang rzk-1

#section precomposition-transport

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P

#def cocartesian-transport-identity
  uses (funext extext B P inner-P rezk-P lifts)
  ( b : B)
  ( x : P b)
  : cocartesian-transport-in-family B P lifts b b (id-hom B b) x = x
  :=
    let L : U := cocartesian-lift B b b (id-hom B b) P x in
    let l : L := lifts b b (id-hom B b) x in
    let identity-lift : L := (x , ((\ _ → x) , is-cocartesian-identity B P inner-P b x)) in
    ap L (P b) l identity-lift (\ v → first v)
      (eq-cocartesian-lifts funext extext B P inner-P b b (id-hom B b) x (rezk-P b) l identity-lift)

#def cocartesian-transport-composition
  uses (funext extext B P inner-P rezk-P lifts)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( w : hom B a c)
  ( base : hom2 B a b c u v w)
  ( x : P a)
  : cocartesian-transport-in-family B P lifts a c w x =
      cocartesian-transport-in-family B P lifts b c v (cocartesian-transport-in-family B P lifts a b u x)
  :=
    let (y , (f , fc)) := lifts a b u x in
    let (z , (g , gc)) := lifts b c v y in
    let (j , T) := first (is-contr-dependent-composites-over-triangle B P inner-P a b c u v w base x y z f g) in
    let L : U := cocartesian-lift B a c w P x in
    let composite : L := (z , (j ,
      is-cocartesian-composite extext B P inner-P a b c u v w base x y z f g j T fc gc)) in
    ap L (P c) (lifts a c w x) composite (\ l → first l)
      (eq-cocartesian-lifts funext extext B P inner-P a c w x (rezk-P c) (lifts a c w x) composite)

#def suffix-arrow-of-interval uses (B)
  ( a b : B)
  ( u : hom B a b)
  ( t : Δ¹)
  : hom B (u t) b
  := \ s → join-square-arrow B u (t , s)

#def endpoint-fixed-cocartesian-suffix-lifts
  uses (funext extext B P inner-P rezk-P lifts)
  ( a b : B)
  ( u : hom B a b)
  : let K : Δ¹ → U :=
      \ t → (x : P (u t)) → cocartesian-lift B (u t) b (suffix-arrow-of-interval a b u t) P x in
    (t : Δ¹) → K t
      [t ≡ 0₂ ↦ lifts a b u , t ≡ 1₂ ↦ \ x → (x , ((\ _ → x) , is-cocartesian-identity B P inner-P b x))]
  :=
    let K : Δ¹ → U :=
      \ t → (x : P (u t)) → cocartesian-lift B (u t) b (suffix-arrow-of-interval a b u t) P x in
    let both : (t : ∂Δ¹) → K t := \ t → recOR
      (t ≡ 0₂ ↦ lifts a b u ,
        t ≡ 1₂ ↦ \ x → (x , ((\ _ → x) , is-cocartesian-identity B P inner-P b x))) in
    first (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) 2 Δ¹ ∂Δ¹ K
      (\ t → weakfunext-funext funext (P (u t))
        (\ x → cocartesian-lift B (u t) b (suffix-arrow-of-interval a b u t) P x)
        (\ x → is-contr-cocartesian-lift funext extext B P inner-P (u t) b
          (suffix-arrow-of-interval a b u t) x (rezk-P b) (lifts (u t) b (suffix-arrow-of-interval a b u t) x)))
      both)

#def lift-precomposition-by-cocartesian-transport
  uses (funext extext B P inner-P rezk-P lifts)
  ( S : U)
  ( a b : B)
  ( u : hom B a b)
  ( g : P b → S)
  : dhom B a b u (\ q → P q → S)
      (\ x → g (cocartesian-transport-in-family B P lifts a b u x)) g
  :=
    \ t x → g (first (endpoint-fixed-cocartesian-suffix-lifts a b u t x))

#def factorization-through-precomposition-lift
  uses (funext extext B P inner-P rezk-P lifts)
  ( S : U)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( w : hom B a c)
  ( base : hom2 B a b c u v w)
  ( f : P a → S)
  ( g : P c → S)
  ( h : dhom B a c w (\ q → P q → S) f g)
  : let Q : B → U := \ q → P q → S in
    let k : Q b := \ x → g (cocartesian-transport-in-family B P lifts b c v x) in
    Σ (j : dhom B a b u Q f k) ,
      dhom2 B a b c u v w base Q f k g j (lift-precomposition-by-cocartesian-transport S b c v g) h
  :=
    let Q : B → U := \ q → P q → S in
    let arrow-to-diagonal : (p : Δ²) → hom B (base p) (w (first p)) :=
      \ (t , s) r → recOR (r ≤ s ↦ base (t , s), s ≤ r ∧ r ≤ t ↦ base (t , r), t ≤ r ↦ base (t , t)) in
    let K : Δ² → U := \ p → (x : P (base p)) →
      cocartesian-lift B (base p) (w (first p)) (arrow-to-diagonal p) P x in
    let outer : Δ² → TOPE := \ (t , s) → t ≡ 1₂ ∨ t ≡ s in
    let boundary : (p : (2 × 2) | Δ² p ∧ outer p) → K p := \ (t , s) → recOR
      ( t ≡ 1₂ ↦ endpoint-fixed-cocartesian-suffix-lifts b c v s
      , t ≡ s ↦ \ x → (x , ((\ _ → x) , is-cocartesian-identity B P inner-P (w t) x))) in
    let diagonal-lifts :=
      first (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) (2 × 2) Δ² outer K
        (\ p → weakfunext-funext funext (P (base p))
          (\ x → cocartesian-lift B (base p) (w (first p)) (arrow-to-diagonal p) P x)
          (\ x → is-contr-cocartesian-lift funext extext B P inner-P (base p) (w (first p))
            (arrow-to-diagonal p) x (rezk-P (w (first p))) (lifts (base p) (w (first p)) (arrow-to-diagonal p) x)))
        boundary) in
    let fill : (p : Δ²) → Q (base p) [outer p ↦
      recOR (first p ≡ 1₂ ↦ lift-precomposition-by-cocartesian-transport S b c v g (second p),
        first p ≡ second p ↦ h (first p))] :=
      \ p x → h (first p) (first (diagonal-lifts p x)) in
    (\ t → fill (t , 0₂) , \ p → fill p)

#def is-contravariant-fiberwise-functions-into-discrete
  uses (funext extext B P inner-P rezk-P lifts)
  ( S : U)
  ( discrete-S : is-discrete S)
  : is-contravariant B (\ b → P b → S)
  :=
    is-contravariant-has-unique-fixed-codomain-lifts B (\ b → P b → S)
      (\ a b u g →
        let K : Δ¹ → U := \ t → P (u t) → S in
        let suffix := endpoint-fixed-cocartesian-suffix-lifts a b u in
        let sections : U := (t : Δ¹) → K t in
        let eval : sections → K 1₂ := \ h → h 1₂ in
        let extend : K 1₂ → sections := \ v t x → v (first (suffix t x)) in
        let retraction : (h : sections) → extend (eval h) = h :=
          \ h → naiveextext-extext extext 2 Δ¹ (\ _ → BOT) K (\ _ → recBOT)
            (extend (eval h)) h
            (\ t → eq-htpy funext (P (u t)) (\ _ → S) (extend (eval h) t) (h t)
              (\ x →
                let l := first (second (suffix t x)) in
                let path : hom S (h t x) (h 1₂ (first (suffix t x))) :=
                  \ r → recOR (r ≤ t ↦ h t (l r), t ≤ r ↦ h r (l r)) in
                rev S (h t x) (extend (eval h) t x)
                  (path-from-arrow-in-discrete S discrete-S (h t x) (extend (eval h) t x) path))) in
        is-contr-endpoint-extension-is-equiv-eval 1₂ K
          (is-equiv-has-inverse sections (K 1₂) eval (extend , (retraction , \ _ → refl))) g)

#end precomposition-transport
```

A contravariant family has unique extensions across the outer horn
formed by the diagonal and the right edge. The contraction of the
triangle to its last vertex preserves both edges of that horn.
A section on the horn therefore determines a partial family of
arrows with fixed codomain. Each of these lift types is contractible.
The type of triangle fillers is a retract of the extension type of
that family of arrows.

```rzk
#def is-contr-right-outer-horn-extension-in-contravariant-family
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( contra-P : is-contravariant B P)
  ( base : Δ² → B)
  ( horn : ((t , s) : (2 × 2) | s ≤ t ∧ (t ≡ 1₂ ∨ t ≡ s)) → P (base (t , s)))
  : is-contr (((t , s) : Δ²) → P (base (t , s)) [t ≡ 1₂ ∨ t ≡ s ↦ horn (t , s)])
  :=
    let end : B := base (1₂ , 1₂) in
    let z : P end := horn (1₂ , 1₂) in
    let outer : Δ² → TOPE := \ (t , s) → t ≡ 1₂ ∨ t ≡ s in
    let L : Δ² → U := \ p → dhom-to B (base p) end (triangle-arrow-to-last-vertex B base p) P z in
    let on-horn : (p : (2 × 2) | Δ² p ∧ outer p) → L p := \ (t , s) →
      ( horn (t , s)
      , \ r → recOR (r ≤ s ↦ horn (t , s), s ≤ r ∧ r ≤ t ↦ horn (t , r), t ≤ r ↦ horn (r , r))) in
    let fillers : U := (p : Δ²) → P (base p) [outer p ↦ horn p] in
    let lift-fields : U := (p : Δ²) → L p [outer p ↦ on-horn p] in
    let make : fillers → lift-fields := \ fill (t , s) →
      ( fill (t , s)
      , \ r → recOR (r ≤ s ↦ fill (t , s), s ≤ r ∧ r ≤ t ↦ fill (t , r), t ≤ r ↦ fill (r , r))) in
    let forget : lift-fields → fillers := \ k p → first (k p) in
    is-contr-is-retract-of-is-contr fillers lift-fields (make , (forget , \ _ → refl))
      (is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) (2 × 2) Δ² outer L
        (\ p → contra-P (base p) end (triangle-arrow-to-last-vertex B base p) z) on-horn)

#def is-cartesian-arrow-in-contravariant-family
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( contra-P : is-contravariant B P)
  ( b c : B)
  ( v : hom B b c)
  ( y : P b)
  ( z : P c)
  ( g : dhom B b c v P y z)
  : is-cartesian-arrow B b c v P y z g
  :=
    \ a u w base x h →
      let outer : Δ² → TOPE := \ (t , s) → t ≡ 1₂ ∨ t ≡ s in
      let horn : (p : (2 × 2) | Δ² p ∧ outer p) → P (base p) :=
        \ (t , s) → recOR (t ≡ 1₂ ↦ g s , t ≡ s ↦ h t) in
      let fillers : U := (p : Δ²) → P (base p) [outer p ↦ horn p] in
      let factorizations : U :=
        Σ (f : dhom B a b u P x y) , dhom2 B a b c u v w base P x y z f g h in
      let split : fillers → factorizations := \ T → (\ t → T (t , 0₂) , \ p → T p) in
      let assemble : factorizations → fillers := \ (_ , T) p → T p in
      is-contr-equiv-is-contr fillers factorizations (split , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))
        (is-contr-right-outer-horn-extension-in-contravariant-family extext B P contra-P base horn)

#def is-cartesian-precomposition-lift-into-discrete
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( discrete-S : is-discrete S)
  ( b c : B)
  ( v : hom B b c)
  ( g : P c → S)
  : is-cartesian-arrow B b c v (\ q → P q → S) (\ x → g (cocartesian-transport-in-family B P lifts b c v x)) g
      (lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts S b c v g)
  :=
    is-cartesian-arrow-in-contravariant-family extext B (\ q → P q → S)
      (is-contravariant-fiberwise-functions-into-discrete funext extext B P inner-P rezk-P lifts S discrete-S)
      b c v (\ x → g (cocartesian-transport-in-family B P lifts b c v x)) g
      (lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts S b c v g)
```
