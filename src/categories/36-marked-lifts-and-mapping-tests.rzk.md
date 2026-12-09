# Marked lifts over paths and their mapping test

A path in the base gives a cocartesian lift by transport. When a
base arrow is identified with the arrow of a path, it has the
same lift by changing the boundary. For a dependent arrow of
functors over such a base arrow, invertibility in the total type
of the mapping family is equivalent to pointwise invertibility
after evaluating along the path lifts.

```rzk
#lang rzk-1

#def hom-eq-natural-under-map
  ( A B : U)
  ( f : A → B)
  ( x y : A)
  ( p : x = y)
  : (\ t → f (hom-eq A x y p t)) =_{hom B (f x) (f y)}
    hom-eq B (f x) (f y) (ap A B x y f p)
  :=
    ind-path A x
      (\ y' q → (\ t → f (hom-eq A x y' q t)) =_{hom B (f x) (f y')}
        hom-eq B (f x) (f y') (ap A B x y' f q))
      refl y p

#def is-contr-path-presentations-of-identity
  ( extext : ExtExt)
  ( B : U)
  ( rezk-B : is-rezk B)
  ( b : B)
  : is-contr (Σ (p : b = b) , hom-eq B b b p = id-hom B b)
  :=
    let I : U := Iso B (first rezk-B) b b in
    let H : U := hom B b b in
    let q : (b = b) → I := iso-eq B (first rezk-B) b b in
    let identity-iso : I := q refl in
    let space : U := Σ (p : b = b) , hom-eq B b b p = id-hom B b in
    let fiber : U := fib (b = b) I q identity-iso in
    let map : Equiv fiber space :=
      total-equiv-family-of-equiv (b = b)
        (\ p → q p = identity-iso) (\ p → hom-eq B b b p = id-hom B b)
        (\ p → (ap I H (q p) identity-iso (\ e → first e) ,
          is-emb-subtype-projection H (is-iso-arrow B (first rezk-B) b b)
            (\ h → is-prop-is-iso-arrow extext B (first rezk-B) b b h) (q p) identity-iso)) in
    is-contr-equiv-is-contr fiber space map
      (is-contr-fib-over-image-is-emb (b = b) I q
        (is-emb-is-equiv (b = b) I q (second rezk-B b b)) refl)

#def normalize-dependent-arrow-over-path
  ( B : U)
  ( P : B → U)
  ( x y : B)
  ( p : x = y)
  ( z : P x)
  : (w : P y) → dhom B x y (hom-eq B x y p) P z w →
    hom (P y) (transport B P x y p z) w
  :=
    ind-path B x (\ y' p' → (w : P y') → dhom B x y' (hom-eq B x y' p') P z w →
      hom (P y') (transport B P x y' p' z) w)
      (\ _ a → a) y p

#def iso-vertical-arrow-in-rezk-total-type
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( rezk-E : is-rezk (total-type B P))
  ( seg-P : (b : B) → is-segal (P b))
  ( b : B)
  ( x y : P b)
  ( h : hom (P b) x y)
  : iff
      (is-iso-arrow (total-type B P) (first rezk-E) (b , x) (b , y) (\ t → (b , h t)))
      (is-iso-arrow (P b) (seg-P b) x y h)
  :=
    let E : U := total-type B P in
    let normals : (Y : E) → Iso E (first rezk-E) (b , x) Y → U :=
      \ Y i → Σ (p : b = first Y) , hom-eq B b (first Y) p =_{hom B b (first Y)} (\ t → first (first i t)) in
    let property : (Y : E) → (i : Iso E (first rezk-E) (b , x) Y) → normals Y i → U :=
      \ Y i (p , q) →
        let a : dhom B b (first Y) (hom-eq B b (first Y) p) P x (second Y) :=
          transport-rev (hom B b (first Y)) (\ w → dhom B b (first Y) w P x (second Y))
            (hom-eq B b (first Y) p) (\ t → first (first i t)) q (\ t → second (first i t)) in
        is-iso-arrow (P (first Y)) (seg-P (first Y)) (transport B P b (first Y) p x) (second Y)
          (normalize-dependent-arrow-over-path B P b (first Y) p x (second Y) a) in
    let i0 : Iso E (first rezk-E) (b , x) (b , x) := iso-eq E (first rezk-E) (b , x) (b , x) refl in
    let N : U := normals (b , x) i0 in
    let at-refl : (n : N) → property (b , x) i0 n :=
      \ n → transport N (property (b , x) i0) (refl , refl) n
        (all-elements-equal-is-contr N (is-contr-path-presentations-of-identity extext B rezk-B b) (refl , refl) n)
        (is-iso-arrow-id-hom (P b) (seg-P b) x) in
    ( \ i → iso-ind-is-rezk E rezk-E (b , x) (\ Y j → (n : normals Y j) → property Y j n)
        at-refl (b , y) ((\ t → (b , h t)) , i) (refl , refl)
    , ap-hom-is-iso-arrow (P b) E (seg-P b) (first rezk-E) (\ z → (b , z)) x y h)

#def lift-path-in-family
  ( B : U)
  ( P : B → U)
  ( x y : B)
  ( p : x = y)
  ( u : hom B x y)
  ( p-arrow : hom-eq B x y p = u)
  ( z : P x)
  : dhom B x y u P z (transport B P x y p z)
  :=
    let initial-lift : dhom B x y (hom-eq B x y p) P z (transport B P x y p z) :=
      ind-path B x (\ y' p' → dhom B x y' (hom-eq B x y' p') P z (transport B P x y' p' z))
        (\ _ → z) y p in
    transport (hom B x y) (\ v → dhom B x y v P z (transport B P x y p z))
      (hom-eq B x y p) u p-arrow initial-lift

#def is-cocartesian-lift-path-in-family
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( x y : B)
  ( p : x = y)
  ( u : hom B x y)
  ( p-arrow : hom-eq B x y p = u)
  ( z : P x)
  : is-cocartesian-arrow B x y u P z (transport B P x y p z) (lift-path-in-family B P x y p u p-arrow z)
  :=
    ind-path B x (\ y' p' → (v : hom B x y') → (h : hom-eq B x y' p' = v) →
      is-cocartesian-arrow B x y' v P z (transport B P x y' p' z) (lift-path-in-family B P x y' p' v h z))
      (\ v → ind-path (hom B x x) (id-hom B x)
        (\ v' h → is-cocartesian-arrow B x x v' P z z (lift-path-in-family B P x x refl v' h z))
        (is-cocartesian-identity B P inner-P x z) v)
      y p u p-arrow

#def iff-iso-arrow-of-mapping-family-over-path
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( seg-S : is-segal S)
  ( rezk-T : is-rezk (total-type B (\ b → P b → S)))
  ( x y : B)
  ( p : x = y)
  ( u : hom B x y)
  ( p-arrow : hom-eq B x y p = u)
  ( f : P x → S)
  ( g : P y → S)
  ( alpha : dhom B x y u (\ b → P b → S) f g)
  : iff
      (is-iso-arrow (total-type B (\ b → P b → S)) (first rezk-T) (x , f) (y , g) (\ t → (u t , alpha t)))
      ((z : P x) → is-iso-arrow S seg-S (f z) (g (transport B P x y p z))
        (\ t → alpha t (lift-path-in-family B P x y p u p-arrow z t)))
  :=
    let Q : B → U := \ b → P b → S in
    let T : U := total-type B Q in
    let condition : (y' : B) → (p' : x = y') → (u' : hom B x y') → (hom-eq B x y' p' = u') → U :=
      \ y' p' u' e → (g' : Q y') → (a : dhom B x y' u' Q f g') →
        iff (is-iso-arrow T (first rezk-T) (x , f) (y' , g') (\ t → (u' t , a t)))
          ((z : P x) → is-iso-arrow S seg-S (f z) (g' (transport B P x y' p' z))
            (\ t → a t (lift-path-in-family B P x y' p' u' e z t))) in
    ind-path B x
      (\ y' p' → (v : hom B x y') → (e : hom-eq B x y' p' = v) → condition y' p' v e)
      (\ v → ind-path (hom B x x) (id-hom B x) (\ v' e → condition x refl v' e)
        (\ g' a →
          let global := iso-vertical-arrow-in-rezk-total-type extext B Q rezk-B rezk-T
            (\ b → is-segal-function-type funext (P b) (\ _ → S) (\ _ → seg-S)) x f g' a in
          let component := iff-is-iso-pointwise-is-iso funext (P x) (\ _ → S) (\ _ → seg-S) f g' a in
          (\ iso → first component (first global iso) , \ isos → second global (second component isos)))
        v)
      y p u p-arrow g alpha
```
