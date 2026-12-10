# Cofinality of the realised inner horn over a point

For the realised inner horn, both the identity and the constant map at
the middle vertex admit directed homotopies to the map \((t,s)\mapsto(1,s)\).
Maps to a discrete target convert these two homotopies into paths. Thus
constant maps into a discrete target give an equivalence, with evaluation
at the middle vertex as inverse.

For a covariant or contravariant family over the terminal type, restriction
along the horn projection is evaluation at the unique point followed by
this constant-map equivalence. This checks both section-space definitions
of cofinality directly. The simplicial-set counterparts are
[Kerodon Definition 7.2.1.1](https://kerodon.net/tag/02N0) and
[Theorem 7.2.3.1](https://kerodon.net/tag/02NX).

```rzk
#lang rzk-1

#def is-weakly-contractible-realised-inner-horn
  ( funext : FunExt)
  : is-weakly-contractible realised-inner-horn
  :=
    \ S disc-S →
      let H := realised-inner-horn in
      let point : Λ²₁ → H := realised-shape-point (2 × 2) Λ²₁ in
      let middle := point (1₂ , 0₂) in
      let evaluate : (H → S) → S := \ f → f middle in
      let path-from-arrow : (x y : S) → hom S x y → (x = y) :=
        \ x y → first (inv-equiv (x = y) (hom S x y) (hom-eq S x y , disc-S x y)) in
      let section : (f : H → S) → constant H S (evaluate f) = f :=
        \ f → eq-htpy funext H (\ _ → S) (constant H S (evaluate f)) f
          (ind-realised-shape (2 × 2) Λ²₁ (\ q → f middle = f q)
            (\ (t , s) →
              let shared := f (point (1₂ , s)) in
              let from-middle := path-from-arrow (f middle) shared
                (\ r → f (point (1₂ , inf r s))) in
              let from-point := path-from-arrow (f (point (t , s))) shared
                (\ r → f (point (sup r t , s))) in
              concat S (f middle) shared (f (point (t , s))) from-middle
                (rev S (f (point (t , s))) shared from-point))) in
      ((evaluate , \ _ → refl) , (evaluate , section))

#def cofinality-of-realised-inner-horn-to-unit
  ( funext : FunExt)
  : product
      (is-initial-functor realised-inner-horn Unit (to-unit realised-inner-horn))
      (is-final-functor realised-inner-horn Unit (to-unit realised-inner-horn))
  :=
    let H := realised-inner-horn in
    let restrict : (P : Unit → U) → is-discrete (P unit) →
        is-equiv ((b : Unit) → P b) (H → P unit) (restrict-sections H Unit (to-unit H) P) :=
      \ P disc →
        is-equiv-comp ((b : Unit) → P b) (P unit) (H → P unit)
          (\ f → f unit) (is-equiv-evaluate-on-contractible-type funext Unit is-contr-Unit unit P)
          (constant H (P unit)) (is-weakly-contractible-realised-inner-horn funext (P unit) disc) in
    ( \ P cov-P → restrict P (is-discrete-is-covariant Unit P cov-P unit)
    , \ P contra-P → restrict P (is-discrete-fiber-is-contravariant Unit P contra-P unit))
```

## Dependencies and verification

The proof uses function extensionality (`FunExt`), the existing
[realised inner horn](64-pullbacks-of-shape-totals.rzk.md), and the
[section-restriction definitions](05-quillen-theorem-a.rzk.md). It uses
[terminal evaluation](12-kan-extensions-to-unit.rzk.md) for the families
over `Unit`. No Segal condition on the realised horn is assumed.

Verification used the public base commit
`d81b5ea6dd696f017f3c244e84e9f8c6261cf2eb`, Rzk v0.11.4, and the
pinned sHoTT revision `f3176d918c293faa42efbdda729963aba05bbf7e`.
Run `rzk typecheck` from the repository root with this dependency
checked out. The full check passed for 146 modules.
