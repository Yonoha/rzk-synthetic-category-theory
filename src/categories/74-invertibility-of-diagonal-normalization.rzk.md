# Path presentations of the diagonal comparison

For a Rezk target the normalization arrows can be converted to
equalities wherever they are isomorphisms. The boundary
equalities can be chosen reflexive. Thus pointwise invertibility
of those arrows suffices for contractibility of the filler type.

```rzk
#lang rzk-1

#def is-contr-path-presentations-of-iso
  ( extext : ExtExt)
  ( S : U)
  ( rezk-S : is-rezk S)
  ( x y : S)
  ( k : hom S x y)
  ( iso-k : is-iso-arrow S (first rezk-S) x y k)
  : is-contr (Σ (p : x = y) , hom-eq S x y p = k)
  :=
    iso-ind-is-rezk S rezk-S x
      (\ y' k' → is-contr (Σ (p : x = y') , hom-eq S x y' p = first k'))
      (is-contr-path-presentations-of-identity extext S rezk-S x)
      y (k , iso-k)

#section normalization-paths

#variable funext : FunExt
#variable extext : ExtExt
#variables B S : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P
#variable base : Δ² → B
#variable g : functor-sections-on-diagonal B P base S

#def pointwise-diagonal-normalization-is-iso uses (funext extext B S P inner-P rezk-P lifts base g)
  ( seg-S : is-segal S)
  : U
  :=
    (h : diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S g) →
    (p : Δ²) → (x : P (base p)) →
    is-iso-arrow S seg-S (h p x)
      (diagonal-extension-on-full-triangle funext extext B P inner-P rezk-P lifts base S g p x)
      (\ r → unit-of-diagonal-section-extension funext extext B P inner-P rezk-P lifts base S
        (\ _ → TOP) (\ q → h q) r p x)

#def is-contr-outer-horn-fillers-if-pointwise-normalization-is-iso
  uses (funext extext B S P inner-P rezk-P lifts base g)
  ( rezk-S : is-rezk S)
  ( iso-components : pointwise-diagonal-normalization-is-iso (first rezk-S))
  : is-contr (diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S g)
  :=
    let F : U := diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S g in
    let Q : Δ² → U := \ p → P (base p) → S in
    let center : F := chosen-diagonal-outer-horn-filler funext extext B P inner-P rezk-P lifts base S g in
    let bndry : (p : right-and-diagonal-horn) → Q p :=
      normalized-diagonal-outer-horn funext extext B P inner-P rezk-P lifts base S g in
    let to-center : (h : F) → h = center := \ h →
      let eta := unit-of-diagonal-section-extension funext extext B P inner-P rezk-P lifts base S (\ _ → TOP)
        (\ p → h p) in
      let K : Δ² → U := \ p → (x : P (base p)) →
        Σ (d : h p x = center p x) , hom-eq S (h p x) (center p x) d = (\ r → eta r p x) in
      let K-contr : (p : Δ²) → is-contr (K p) := \ p →
        weakfunext-funext funext (P (base p))
          (\ x → Σ (d : h p x = center p x) , hom-eq S (h p x) (center p x) d = (\ r → eta r p x))
          (\ x → is-contr-path-presentations-of-iso extext S rezk-S (h p x) (center p x)
            (\ r → eta r p x) (iso-components h p x)) in
      let H : U := (p : right-and-diagonal-horn) → Q p in
      let eta-horn : hom H bndry bndry := \ r p → eta r p in
      let eta-horn-id : eta-horn = id-hom H bndry :=
        unit-is-identity-on-extension-from-diagonal funext extext B P inner-P rezk-P lifts base S
          (\ t → t ≡ 1₂) g in
      let on-horn : (p : right-and-diagonal-horn) → K p := \ p x →
        (refl , ap (hom H bndry bndry) (hom S (bndry p x) (bndry p x)) (id-hom H bndry) eta-horn
          (\ k r → k r p x)
          (rev (hom H bndry bndry) eta-horn (id-hom H bndry) eta-horn-id)) in
      let point-paths := first (is-contr-extension-type-is-fiberwise-contr
        (weakextext-extext extext) (2 × 2) Δ² (\ p → right-and-diagonal-horn p) K K-contr on-horn) in
      let C : Δ² → U := \ p → fib (h p =_{Q p} center p)
        ((x : P (base p)) → h p x = center p x)
        (htpy-eq (P (base p)) (\ _ → S) (h p) (center p))
        (\ x → first (point-paths p x)) in
      let C-contr : (p : Δ²) → is-contr (C p) := \ p →
        is-contr-map-is-equiv (h p =_{Q p} center p) ((x : P (base p)) → h p x = center p x)
          (htpy-eq (P (base p)) (\ _ → S) (h p) (center p))
          (funext (P (base p)) (\ _ → S) (h p) (center p)) (\ x → first (point-paths p x)) in
      let comparisons := first (is-contr-extension-type-is-fiberwise-contr
        (weakextext-extext extext) (2 × 2) Δ² (\ p → right-and-diagonal-horn p) C C-contr
        (\ _ → (refl , refl))) in
      naiveextext-extext extext (2 × 2) Δ² (\ p → right-and-diagonal-horn p) Q bndry (\ p → h p) (\ p → center p)
        (\ p → first (comparisons p)) in
    (center , \ h → rev F h center (to-center h))


#def iff-contractible-fillers-and-pointwise-invertible-normalization
  uses (funext extext B S P inner-P rezk-P lifts base g)
  ( rezk-S : is-rezk S)
  : iff (is-contr (diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S g))
      (pointwise-diagonal-normalization-is-iso (first rezk-S))
  :=
    let F : U := diagonal-outer-horn-fillers funext extext B P inner-P rezk-P lifts base S g in
    let center : F := chosen-diagonal-outer-horn-filler funext extext B P inner-P rezk-P lifts base S g in
    let A : U := (p : Δ²) → P (base p) → S in
    let center-full : A := diagonal-extension-on-full-triangle funext extext B P inner-P rezk-P lifts base S g in
    let eta : hom A center-full center-full :=
      unit-of-diagonal-section-extension funext extext B P inner-P rezk-P lifts base S (\ _ → TOP) center-full in
    let eta-id : eta = id-hom A center-full :=
      unit-is-identity-on-extension-from-diagonal funext extext B P inner-P rezk-P lifts base S (\ _ → TOP) g in
    let Property : F → U := \ h →
      (p : Δ²) → (x : P (base p)) →
        is-iso-arrow S (first rezk-S) (h p x) (center-full p x)
          (\ r → unit-of-diagonal-section-extension funext extext B P inner-P rezk-P lifts base S
            (\ _ → TOP) (\ q → h q) r p x) in
    let at-center : Property center := \ p x →
      let value : S := center-full p x in
      let H : U := hom S value value in
      let component : H := \ r → eta r p x in
      let id-value : H := id-hom S value in
      let component-is-id : component = id-value :=
        ap (hom A center-full center-full) H eta (id-hom A center-full) (\ k r → k r p x) eta-id in
      transport-rev H (is-iso-arrow S (first rezk-S) value value) component id-value
        component-is-id (is-iso-arrow-id-hom S (first rezk-S) value) in
    ( \ contr h → transport F Property center h (all-elements-equal-is-contr F contr center h) at-center
    , is-contr-outer-horn-fillers-if-pointwise-normalization-is-iso rezk-S)

#end normalization-paths
```
