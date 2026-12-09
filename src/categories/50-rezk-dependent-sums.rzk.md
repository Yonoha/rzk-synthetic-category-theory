# Rezk completeness of dependent sums

If the base and the fibers are Rezk and the total type is Segal, then
the total type is Rezk. This is the completeness step in
[Buchholtz–Weinberger, Proposition 4.2.6](https://doi.org/10.21136/HS.2023.04).
A total isomorphism projects to an isomorphism in the base. Completeness
of the base identifies that isomorphism with a path. Over a base identity,
invertibility can be tested in the fiber: the triangle for a section or
retraction projects to a contractible factorization through the identity.

```rzk
#lang rzk-1

#def is-iso-vertical-arrow-in-segal-total-type
  ( B : U)
  ( P : B → U)
  ( seg-B : is-segal B)
  ( seg-E : is-segal (total-type B P))
  ( b : B)
  ( seg-F : is-segal (P b))
  ( x y : P b)
  ( h : hom (P b) x y)
  : iff
      (is-iso-arrow (total-type B P) seg-E (b , x) (b , y) (\ t → (b , h t)))
      (is-iso-arrow (P b) seg-F x y h)
  :=
    let E : U := total-type B P in
    let e : E := (b , x) in
    let e' : E := (b , y) in
    let f : hom E e e' := \ t → (b , h t) in
    let id-b : hom B b b := id-hom B b in
    ( \ (r , s) →
        let (rE , rEq) := r in
        let (sE , sEq) := s in
        let rT : hom2 E e e' e f rE (id-hom E e) :=
          transport (hom E e e) (\ w → hom2 E e e' e f rE w)
            (comp-is-segal E seg-E e e' e f rE) (id-hom E e) rEq
            (witness-comp-is-segal E seg-E e e' e f rE) in
        let sT : hom2 E e' e e' sE f (id-hom E e') :=
          transport (hom E e' e') (\ w → hom2 E e' e e' sE f w)
            (comp-is-segal E seg-E e' e e' sE f) (id-hom E e') sEq
            (witness-comp-is-segal E seg-E e' e e' sE f) in
        let R : U := Σ (k : hom B b b) , hom2 B b b b id-b k id-b in
        let S : U := Σ (k : hom B b b) , hom2 B b b b k id-b id-b in
        let rBase : R := (\ t → first (rE t) , \ ts → first (rT ts)) in
        let sBase : S := (\ t → first (sE t) , \ ts → first (sT ts)) in
        let rFib : R → U := \ (k , K) →
          Σ (g : dhom B b b k P y x) , dhom2 B b b b id-b k id-b K P x y x h g (id-hom (P b) x) in
        let sFib : S → U := \ (k , K) →
          Σ (g : dhom B b b k P y x) , dhom2 B b b b k id-b id-b K P y x y g h (id-hom (P b) y) in
        let (rF , rFT) := transport R rFib rBase (id-b , \ _ → b)
          (all-elements-equal-is-contr R (is-contr-factorization-through-source-identity B seg-B b b id-b)
            rBase (id-b , \ _ → b))
          (\ t → second (rE t) , \ ts → second (rT ts)) in
        let (sF , sFT) := transport S sFib sBase (id-b , \ _ → b)
          (all-elements-equal-is-contr S (is-contr-factorization-through-target-identity B seg-B b b id-b)
            sBase (id-b , \ _ → b))
          (\ t → second (sE t) , \ ts → second (sT ts)) in
        ( (rF , uniqueness-comp-is-segal (P b) seg-F x y x h rF (id-hom (P b) x) rFT)
        , (sF , uniqueness-comp-is-segal (P b) seg-F y x y sF h (id-hom (P b) y) sFT))
    , ap-hom-is-iso-arrow (P b) E seg-F seg-E (\ z → (b , z)) x y h)

#def is-rezk-total-type-from-segal
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( seg-E : is-segal (total-type B P))
  ( rezk-P : (b : B) → is-rezk (P b))
  : is-rezk (total-type B P)
  :=
    let E : U := total-type B P in
    let seg-B : is-segal B := first rezk-B in
    (seg-E , \ (b , x) →
      let e : E := (b , x) in
      let based-iso : U := Σ (Y : E) , Iso E seg-E e Y in
      let base-paths : U := Σ (c : B) , b = c in
      let over-path : base-paths → U := \ (c , p) →
        Σ (y : P c) , Σ (h : dhom B b c (hom-eq B b c p) P x y) ,
          is-iso-arrow E seg-E e (c , y) (\ t → (hom-eq B b c p t , h t)) in
      let normalized : U := Σ (i : base-paths) , over-path i in
      let forget : normalized → based-iso :=
        \ ((c , p) , (y , (h , i))) → ((c , y) , (\ t → (hom-eq B b c p t , h t) , i)) in
      let normalize : based-iso → normalized :=
        \ ((c , y) , (h , i)) →
          let u : hom B b c := \ t → first (h t) in
          let ib : Iso B seg-B b c :=
            (u , ap-hom-is-iso-arrow E B seg-E seg-B (\ z → first z) e (c , y) h i) in
          let p : b = c := eq-iso-is-rezk B rezk-B b c ib in
          let q : hom-eq B b c p = u :=
            compute-first-iso-eq-eq-iso-is-rezk B rezk-B b c ib in
          let over-arrow : hom B b c → U := \ v →
            Σ (k : dhom B b c v P x y) ,
              is-iso-arrow E seg-E e (c , y) (\ t → (v t , k t)) in
          ((c , p) , (y , transport-rev (hom B b c) over-arrow (hom-eq B b c p) u q (\ t → second (h t) , i))) in
      let law : (j : based-iso) → forget (normalize j) = j :=
        \ ((c , y) , (h , i)) →
          let u : hom B b c := \ t → first (h t) in
          let ib : Iso B seg-B b c := (u ,
            ap-hom-is-iso-arrow E B seg-E seg-B (\ z → first z) e (c , y) h i) in
          let v : hom B b c := hom-eq B b c (eq-iso-is-rezk B rezk-B b c ib) in
          let q : v = u := compute-first-iso-eq-eq-iso-is-rezk B rezk-B b c ib in
          let over-arrow : hom B b c → U := \ w →
            Σ (k : dhom B b c w P x y) ,
              is-iso-arrow E seg-E e (c , y) (\ t → (w t , k t)) in
          let make : (w : hom B b c) → over-arrow w → based-iso :=
            \ w (k , v-iso) → ((c , y) , (\ t → (w t , k t) , v-iso)) in
          ind-path (hom B b c) v
            (\ w l → (k : over-arrow w) → make v (transport-rev (hom B b c) over-arrow v w l k) = make w k)
            (\ _ → refl) u q (\ t → second (h t) , i) in
      let at-refl : is-contr (over-path (b , refl)) :=
        let F : U := P b in
        let seg-F : is-segal F := first (rezk-P b) in
        let fiber-iso : F → U := Iso F seg-F x in
        let vertical-iso : F → U := \ y →
          Σ (h : hom F x y) , is-iso-arrow E seg-E e (b , y) (\ t → (b , h t)) in
        let compare : (y : F) → Equiv (fiber-iso y) (vertical-iso y) :=
          \ y → total-equiv-family-of-equiv (hom F x y)
            (is-iso-arrow F seg-F x y)
            (\ h → is-iso-arrow E seg-E e (b , y) (\ t → (b , h t)))
            (\ h →
              let iff-iso := is-iso-vertical-arrow-in-segal-total-type B P seg-B seg-E b seg-F x y h in
              equiv-iff-is-prop-is-prop
                (is-iso-arrow F seg-F x y h)
                (is-iso-arrow E seg-E e (b , y) (\ t → (b , h t)))
                (is-prop-is-iso-arrow extext F seg-F x y h)
                (is-prop-is-iso-arrow extext E seg-E e (b , y) (\ t → (b , h t)))
                (second iff-iso , first iff-iso)) in
        is-contr-equiv-is-contr (Σ (y : F) , fiber-iso y) (over-path (b , refl))
          (total-equiv-family-of-equiv F fiber-iso vertical-iso compare)
          (is-contr-total-are-equiv-from-paths F x fiber-iso (iso-eq F seg-F x) (second (rezk-P b) x)) in
      let all-normalized : is-contr normalized :=
        is-contr-sum-of-contractible-fibers base-paths over-path (is-contr-based-paths B b)
          (\ (c , p) → ind-path B b (\ c' p' → is-contr (over-path (c' , p'))) at-refl c p) in
      are-equiv-from-paths-is-contr-total E e (Iso E seg-E e) (iso-eq E seg-E e)
        (is-contr-is-retract-of-is-contr based-iso normalized (normalize , (forget , law)) all-normalized))
```
