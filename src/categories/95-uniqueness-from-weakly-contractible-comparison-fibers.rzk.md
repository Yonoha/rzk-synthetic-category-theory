# Uniqueness from weakly contractible comparison fibers

Hom types in a Segal target are discrete. Consequently, weak
contractibility of the fibers of a map suffices for precomposition
to induce an equivalence on hom types. For a Rezk target this
also makes precomposition an embedding on the underlying types
of maps.

```rzk
#lang rzk-1

#def is-equiv-precompose-homs-from-weakly-contractible-fibers
  ( funext : FunExt)
  ( X Y S : U)
  ( f : X → Y)
  ( weak-fibers : (y : Y) → is-weakly-contractible (fib X Y f y))
  ( seg-S : is-segal S)
  ( g h : Y → S)
  : is-equiv (hom (Y → S) g h) (hom (X → S) (\ x → g (f x)) (\ x → h (f x)))
      (\ u t x → u t (f x))
  :=
    let E := hom (Y → S) g h in
    let E' := hom (X → S) (\ x → g (f x)) (\ x → h (f x)) in
    let D : Y → U := \ y → hom S (g y) (h y) in
    let C : U := (y : Y) → D y in
    let C' : U := (x : X) → D (f x) in
    let split-E : Equiv E C := ((\ u y t → u t y) , (((\ u t y → u y t) , \ _ → refl) , ((\ u t y → u y t) , \ _ → refl))) in
    let split-E' : Equiv E' C' := ((\ u x t → u t x) , (((\ u t x → u x t) , \ _ → refl) , ((\ u t x → u x t) , \ _ → refl))) in
    let pointwise := is-equiv-dependent-precomposition-from-constant-maps-on-fibers funext X Y f D
      (\ y → weak-fibers y (D y) (is-discrete-hom-is-segal S seg-S (g y) (h y))) in
    is-equiv-Equiv-is-equiv E E' (\ u t x → u t (f x)) C C' (\ d x → d (f x))
      (((first split-E , first split-E') , \ _ → refl) , (second split-E , second split-E')) pointwise

#def is-discrete-paths-in-rezk-type
  ( extext : ExtExt)
  ( S : U)
  ( rezk-S : is-rezk S)
  ( a b : S)
  : is-discrete (a = b)
  :=
    let seg-S := first rezk-S in
    let H := hom S a b in
    let I := Iso S seg-S a b in
    let disc-I : is-discrete I :=
      is-discrete-total-type H (is-iso-arrow S seg-S a b) (is-discrete-hom-is-segal S seg-S a b)
        (\ u i j → is-discrete-is-contr extext (is-iso-arrow S seg-S a b u)
          (is-contr-is-inhabited-is-prop (is-iso-arrow S seg-S a b u)
            (is-prop-is-iso-arrow extext S seg-S a b u) i) i j) in
    equiv-preserve-discreteness extext (a = b) I (iso-eq S seg-S a b , second rezk-S a b) disc-I

#def is-emb-precomposition-into-rezk-from-weakly-contractible-fibers
  ( funext : FunExt)
  ( extext : ExtExt)
  ( X Y S : U)
  ( f : X → Y)
  ( weak-fibers : (y : Y) → is-weakly-contractible (fib X Y f y))
  ( rezk-S : is-rezk S)
  : is-emb (Y → S) (X → S) (\ h x → h (f x))
  :=
    \ g h →
      let restrict : (Y → S) → X → S := \ d x → d (f x) in
      let D : Y → U := \ y → g y = h y in
      let A := g = h in
      let C : U := restrict g = restrict h in
      let A' : U := (y : Y) → D y in
      let C' : U := (x : X) → D (f x) in
      let ht-Y := htpy-eq Y (\ _ → S) g h in
      let ht-X := htpy-eq X (\ _ → S) (restrict g) (restrict h) in
      let path-map : A → C := ap (Y → S) (X → S) g h restrict in
      let pointwise : A' → C' := \ d x → d (f x) in
      let commute : (p : A) → pointwise (ht-Y p) = ht-X (path-map p) :=
        ind-path (Y → S) g (\ k p →
          (\ (x : X) → htpy-eq Y (\ _ → S) g k p (f x)) =
          htpy-eq X (\ _ → S) (restrict g) (restrict k) (ap (Y → S) (X → S) g k restrict p)) refl h in
      is-equiv-Equiv-is-equiv A C path-map A' C' pointwise
        (((ht-Y , ht-X) , commute) , (funext Y (\ _ → S) g h , funext X (\ _ → S) (restrict g) (restrict h)))
        (is-equiv-dependent-precomposition-from-constant-maps-on-fibers funext X Y f D
          (\ y → weak-fibers y (D y) (is-discrete-paths-in-rezk-type extext S rezk-S (g y) (h y))))
```

## Separating existence and uniqueness for the horn comparison

For Segal targets, restriction from the pushout to its horn leg
is already an equivalence on maps. Weakly contractible fibers of
the pushout comparison therefore suffice for uniqueness of
ordinary horn fillers into a Rezk target. Existence of fillers
then gives the full relative horn condition at that target.

```rzk
#def is-emb-restrict-covariant-triangle-maps-to-horn-from-weakly-contractible-fibers
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( rezk-S : is-rezk S)
  ( weak-fibers : (z : triangle-dependent-shape-total B P base) →
    is-weakly-contractible (fib (covariant-triangle-pushout extext B P cov-P base)
      (triangle-dependent-shape-total B P base) (compare-covariant-triangle-pushout extext B P cov-P base) z))
  : is-emb (triangle-dependent-shape-total B P base → S) (horn-dependent-shape-total B P base → S)
      (\ f w → f (horn-to-triangle-dependent-shape-total B P base w))
  :=
    let T := triangle-dependent-shape-total B P base in
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let H := horn-dependent-shape-total B P base in
    let A : U := T → S in
    let C : U := Q → S in
    let D : U := H → S in
    let compare := compare-covariant-triangle-pushout extext B P cov-P base in
    let leg := horn-leg-of-covariant-triangle-pushout extext B P cov-P base in
    let first-res : A → C := \ f w → f (compare w) in
    let second-res : C → D := \ f w → f (leg w) in
    let res : A → D := \ f w → f (horn-to-triangle-dependent-shape-total B P base w) in
    let emb-first := is-emb-precomposition-into-rezk-from-weakly-contractible-fibers funext extext Q T S compare weak-fibers rezk-S in
    let emb-second := is-emb-is-equiv C D second-res
      (is-equiv-restrict-covariant-pushout-maps-to-horn funext extext B P cov-P base S (first rezk-S)) in
    \ f g →
      let X := f = g in
      let Y := first-res f = first-res g in
      let Z := res f = res g in
      let first-path := ap A C f g first-res in
      let second-path := ap C D (first-res f) (first-res g) second-res in
      is-equiv-homotopy X Z (ap A D f g res) (\ p → second-path (first-path p))
        (ap-comp A C D f g first-res second-res)
        (is-equiv-comp X Y Z first-path (emb-first f g) second-path (emb-second (first-res f) (first-res g)))

#def is-contr-covariant-horn-fillers-from-weakly-contractible-comparison-fibers-and-existence
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( rezk-S : is-rezk S)
  ( weak-fibers : (z : triangle-dependent-shape-total B P base) →
    is-weakly-contractible (fib (covariant-triangle-pushout extext B P cov-P base)
      (triangle-dependent-shape-total B P base) (compare-covariant-triangle-pushout extext B P cov-P base) z))
  ( boundary : (p : Λ) → P (base p) → S)
  ( filler : (p : Δ²) → (P (base p) → S) [Λ p ↦ boundary p])
  : is-contr ((p : Δ²) → (P (base p) → S) [Λ p ↦ boundary p])
  :=
    let T := triangle-dependent-shape-total B P base in
    let H := horn-dependent-shape-total B P base in
    let incl := horn-to-triangle-dependent-shape-total B P base in
    let A : U := T → S in
    let C : U := H → S in
    let res : A → C := \ f w → f (incl w) in
    let specified := rec-dependent-shape-total (2 × 2) Λ²₁ (\ p → P (base p)) S boundary in
    let e-A := equiv-maps-from-dependent-shape-total funext (2 × 2) Δ² (\ p → P (base p)) S in
    let e-C := equiv-maps-from-dependent-shape-total funext (2 × 2) Λ²₁ (\ p → P (base p)) S in
    let Pointwise : Δ² → U := \ p → P (base p) → S in
    let A' : U := (p : Δ²) → Pointwise p in
    let C' : U := (p : Λ) → Pointwise p in
    let res' : A' → C' := \ f p → f p in
    let square : Equiv-of-maps A C res A' C' res' :=
      (((first e-A , first e-C) , \ _ → refl) , (second e-A , second e-C)) in
    let a := rec-dependent-shape-total (2 × 2) Δ² (\ p → P (base p)) S (\ p → filler p) in
    let path : res a = specified :=
      eq-htpy funext H (\ _ → S) (res a) specified
        (ind-dependent-shape-total (2 × 2) Λ²₁ (\ p → P (base p))
          (\ w → res a w = specified w) (\ _ _ → refl)) in
    let is-emb-res := is-emb-restrict-covariant-triangle-maps-to-horn-from-weakly-contractible-fibers
      funext extext B S P cov-P base rezk-S weak-fibers in
    let contr-fiber := is-contr-is-inhabited-is-prop (fib A C res specified)
      (is-prop-fib-is-emb A C res is-emb-res specified) (a , path) in
    let Ext : U := (p : Δ²) → Pointwise p [Λ p ↦ boundary p] in
    let e := equiv-comp (fib A C res specified) (fib A' C' res' boundary) Ext
      (Equiv-of-fibers-Equiv-of-maps A C res A' C' res' square specified)
      (inv-equiv Ext (fib A' C' res' boundary)
        (extension-type-weakening (2 × 2) Δ² (\ p → Λ p) Pointwise boundary)) in
    is-contr-equiv-is-contr (fib A C res specified) Ext e contr-fiber
```
