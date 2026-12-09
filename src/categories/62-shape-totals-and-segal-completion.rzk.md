# Shape totals and the Segal completion criterion

Rzk 0.11.4 can use a shape point as a constructor field. This
module uses that realisation rule to express the total space over
a shape as a type. Maps out of it are equivalent to the curried
sections over the shape. This comparison commutes with restriction
along the inner horn.

Thus the relative horn condition for a fixed target is equivalent
to the ordinary mapping-space comparison on the two realised
totals. For Segal targets this is the mapping-space part of the
Segal completion criterion in
[Bardomiano Martínez, Theorem 4.1(5)](https://doi.org/10.1017/S0960129525100339).
The comparison uses shape realisation, an extension of the
plain Riehl–Shulman syntax. It does not ask for a Segal or Rezk
structure on the realised totals.

```rzk
#lang rzk-1

#data dependent-shape-total
  ( I : CUBE)
  ( phi : I → TOPE)
  ( A : phi → U)
  := shape-total-point (p : phi) (a : A p)

#def equiv-maps-from-dependent-shape-total
  ( funext : FunExt)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( A : phi → U)
  ( S : U)
  : Equiv (dependent-shape-total I phi A → S) ((p : phi) → A p → S)
  :=
    let E : U := dependent-shape-total I phi A in
    let Sections : U := (p : phi) → A p → S in
    let evaluate : (E → S) → Sections := \ h p a → h (shape-total-point I phi A p a) in
    let assemble : Sections → E → S := rec-dependent-shape-total I phi A S in
    let retraction : (f : E → S) → assemble (evaluate f) = f := \ f →
      let C : E → U := \ e → assemble (evaluate f) e = f e in
      eq-htpy funext E (\ _ → S) (assemble (evaluate f)) f
        (ind-dependent-shape-total I phi A C (\ _ _ → refl)) in
    (evaluate , ((assemble , retraction) , (assemble , \ _ → refl)))

#section triangle-completion

#variables B S : U
#variable P : B → U
#variable alpha : Δ² → B

#def triangle-dependent-shape-total uses (B P alpha) : U :=
  dependent-shape-total (2 × 2) Δ² (\ p → P (alpha p))

#def horn-dependent-shape-total uses (B P alpha) : U :=
  dependent-shape-total (2 × 2) Λ²₁ (\ p → P (alpha p))

#def horn-to-triangle-dependent-shape-total uses (B P alpha)
  : horn-dependent-shape-total → triangle-dependent-shape-total
  :=
    rec-dependent-shape-total (2 × 2) Λ²₁ (\ p → P (alpha p)) triangle-dependent-shape-total
      (\ p x → shape-total-point (2 × 2) Δ² (\ q → P (alpha q)) p x)

#def is-equiv-restrict-maps-to-horn-dependent-shape-total uses (B S P alpha)
  : U
  :=
    is-equiv (triangle-dependent-shape-total → S) (horn-dependent-shape-total → S)
      (\ h x → h (horn-to-triangle-dependent-shape-total x))

#def equiv-of-restriction-on-dependent-shape-total-and-sections uses (B S P alpha)
  ( funext : FunExt)
  : Equiv-of-maps
    (triangle-dependent-shape-total → S) (horn-dependent-shape-total → S)
    (\ h x → h (horn-to-triangle-dependent-shape-total x))
    ((p : Δ²) → P (alpha p) → S) ((p : Λ) → P (alpha p) → S) (\ h p → h p)
  :=
    let e1 := equiv-maps-from-dependent-shape-total funext (2 × 2) Δ² (\ p → P (alpha p)) S in
    let e2 := equiv-maps-from-dependent-shape-total funext (2 × 2) Λ²₁ (\ p → P (alpha p)) S in
    (((first e1 , first e2) , \ _ → refl) , (second e1 , second e2))

#def iff-relative-inner-horn-filling-and-restriction-on-shape-totals uses (B S P alpha)
  ( funext : FunExt)
  : iff
      ((boundary : (p : Λ) → P (alpha p) → S) →
        is-contr ((p : Δ²) → (P (alpha p) → S) [Λ p ↦ boundary p]))
      is-equiv-restrict-maps-to-horn-dependent-shape-total
  :=
    let F : Δ² → U := \ p → P (alpha p) → S in
    let T : U := (p : Δ²) → F p in
    let H : U := (p : Λ) → F p in
    let restrict : T → H := \ h p → h p in
    let T' : U := triangle-dependent-shape-total → S in
    let H' : U := horn-dependent-shape-total → S in
    let restrict' : T' → H' := \ h x → h (horn-to-triangle-dependent-shape-total x) in
    let square := equiv-of-restriction-on-dependent-shape-total-and-sections funext in
    ( \ fillers →
        is-equiv-Equiv-is-equiv T' H' restrict' T H restrict square
          (is-equiv-is-contr-map T H restrict
            (\ boundary → is-contr-equiv-is-contr
              ((p : Δ²) → F p [Λ p ↦ boundary p]) (fib T H restrict boundary)
              (extension-type-weakening (2 × 2) Δ² (\ p → Λ p) F boundary) (fillers boundary)))
    , \ map-property boundary →
        is-contr-equiv-is-contr' ((p : Δ²) → F p [Λ p ↦ boundary p]) (fib T H restrict boundary)
          (extension-type-weakening (2 × 2) Δ² (\ p → Λ p) F boundary)
          (is-contr-map-is-equiv T H restrict
            (is-equiv-Equiv-is-equiv' T' H' restrict' T H restrict square map-property) boundary))

#end triangle-completion

#def iff-exponentiability-and-segal-completion-mapping-property
  ( funext : FunExt)
  ( B : U)
  ( P : B → U)
  : iff (is-segal-exponentiable-family B P)
      ((alpha : Δ² → B) → (S : U) → is-segal S → is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha)
  :=
    ( \ exponentiable alpha S seg-S →
        first (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P alpha funext)
          (exponentiable S seg-S alpha)
    , \ completions S seg-S alpha →
        second (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P alpha funext)
          (completions alpha S seg-S))
```
