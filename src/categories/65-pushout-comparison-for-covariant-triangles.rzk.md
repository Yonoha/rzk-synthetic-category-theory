# The pushout comparison for covariant triangles

The square comparing the constant initial fiber with the covariant
family determines a map from a higher inductive pushout to the
realised triangle total. We prove the mapping property of that
pushout, including its computation on the gluing path. For each
target, precomposition by the comparison map is an equivalence
exactly when the gluing test in §63 is an equivalence.

```rzk
#lang rzk-1

#data homotopy-pushout
  ( A L R : U)
  ( left : A → L)
  ( right : A → R)
  :=
    pushout-left (x : L)
  | pushout-right (y : R)
  | pushout-glue (a : A) :
    (pushout-left A L R left right (left a)) =_{homotopy-pushout A L R left right} (pushout-right A L R left right (right a))

-- The generated path method reduces transport as a function applied to its input.
#def transport-for-path-constructor
  ( X : U)
  ( C : X → U)
  ( x y : X)
  ( p : x = y)
  ( u : C x)
  : C y
  := idJ (X , x , \ z _ → C x → C z , \ v → v , y , p) u

#def pathover-of-pointwise-equality
  ( X S : U)
  ( f g : X → S)
  ( x y : X)
  ( p : x = y)
  ( at-x : f x = g x)
  ( at-y : f y = g y)
  ( commutes : concat S (f x) (f y) (g y) (ap X S x y f p) at-y =
    concat S (f x) (g x) (g y) at-x (ap X S x y g p))
  : transport-for-path-constructor X (\ z → f z = g z) x y p at-x = at-y
  :=
    ind-path X x
      (\ y' p' → (at-y' : f y' = g y') →
        (concat S (f x) (f y') (g y') (ap X S x y' f p') at-y' =
          concat S (f x) (g x) (g y') at-x (ap X S x y' g p')) →
        transport-for-path-constructor X (\ z → f z = g z) x y' p' at-x = at-y')
      (\ at-x' eq →
        let left-unit := left-unit-concat S (f x) (g x) at-x' in
        rev (f x = g x) at-x' at-x
          (concat (f x = g x) at-x' (concat S (f x) (f x) (g x) refl at-x') at-x
            (rev (f x = g x) (concat S (f x) (f x) (g x) refl at-x') at-x' left-unit) eq))
      y p at-y commutes

#section pushout-cocones

#variable funext : FunExt
#variables A L R : U
#variable left : A → L
#variable right : A → R
#variable S : U

#def homotopy-pushout-cocones uses (A L R left right S) : U :=
  Σ (g : R → S) , Σ (f : L → S) , (a : A) → f (left a) = g (right a)

#def restrict-to-pushout-cocone uses (A L R left right S)
  ( k : homotopy-pushout A L R left right → S)
  : homotopy-pushout-cocones
  :=
    let Q : U := homotopy-pushout A L R left right in
    let l : L → Q := pushout-left A L R left right in
    let r : R → Q := pushout-right A L R left right in
    (\ y → k (r y) , (\ x → k (l x) ,
      \ a → ap Q S (l (left a)) (r (right a)) k (pushout-glue A L R left right a)))

#def assemble-map-from-pushout-cocone uses (A L R left right S)
  ( (g , (f , h)) : homotopy-pushout-cocones)
  : homotopy-pushout A L R left right → S
  := rec-homotopy-pushout A L R left right S f g h

#def equiv-restrict-to-pushout-cocone uses (funext A L R left right S)
  : Equiv (homotopy-pushout A L R left right → S) homotopy-pushout-cocones
  :=
    let Q : U := homotopy-pushout A L R left right in
    let l : L → Q := pushout-left A L R left right in
    let r : R → Q := pushout-right A L R left right in
    let cl := pushout-glue A L R left right in
    let eta-map : (k : Q → S) → assemble-map-from-pushout-cocone (restrict-to-pushout-cocone k) = k :=
      \ k →
        let k' : Q → S := assemble-map-from-pushout-cocone (restrict-to-pushout-cocone k) in
        let C : Q → U := \ z → k' z = k z in
        let path-case : (a : A) → transport-for-path-constructor Q C (l (left a)) (r (right a)) (cl a) refl = refl :=
          \ a →
            let x : Q := l (left a) in
            let y : Q := r (right a) in
            let path-image := ap Q S x y k (cl a) in
            let compute-path := compute-rec-homotopy-pushout-pushout-glue A L R left right S
              (\ x' → k (l x')) (\ y' → k (r y'))
              (\ a' → ap Q S (l (left a')) (r (right a')) k (cl a')) a in
            pathover-of-pointwise-equality Q S k' k x y (cl a) refl refl
              (concat (k x = k y) (ap Q S x y k' (cl a)) path-image
                (concat S (k x) (k x) (k y) refl path-image) compute-path
                (rev (k x = k y) (concat S (k x) (k x) (k y) refl path-image) path-image
                  (left-unit-concat S (k x) (k y) path-image))) in
        eq-htpy funext Q (\ _ → S) k' k
          (ind-homotopy-pushout A L R left right C (\ _ → refl) (\ _ → refl) path-case) in
    let eta-cocone : (c : homotopy-pushout-cocones) →
      restrict-to-pushout-cocone (assemble-map-from-pushout-cocone c) = c :=
      \ (g , (f , h)) →
        let agree : A → U := \ a → f (left a) = g (right a) in
        let induced : (a : A) → agree a :=
          \ a → ap Q S (l (left a)) (r (right a)) (rec-homotopy-pushout A L R left right S f g h) (cl a) in
        ap ((a : A) → agree a) homotopy-pushout-cocones induced h (\ eq → (g , (f , eq)))
          (eq-htpy funext A agree induced h
            (compute-rec-homotopy-pushout-pushout-glue A L R left right S f g h)) in
    (restrict-to-pushout-cocone ,
      ((assemble-map-from-pushout-cocone , eta-map) , (assemble-map-from-pushout-cocone , eta-cocone)))

#end pushout-cocones
```

## The comparison map and its Segal tests

```rzk
#section covariant-triangle-pushout

#variable funext : FunExt
#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable alpha : Δ² → B

#def covariant-triangle-pushout uses (extext B P cov-P alpha) : U :=
  homotopy-pushout
    (constant-horn-total B P alpha) (constant-triangle-total B P alpha)
    (horn-dependent-shape-total B P alpha)
    (constant-horn-to-triangle B P alpha) (comparison-from-constant-horn extext B P cov-P alpha)

#def compare-covariant-triangle-pushout uses (extext B P cov-P alpha)
  : covariant-triangle-pushout → triangle-dependent-shape-total B P alpha
  :=
    rec-homotopy-pushout
      (constant-horn-total B P alpha) (constant-triangle-total B P alpha)
      (horn-dependent-shape-total B P alpha)
      (constant-horn-to-triangle B P alpha) (comparison-from-constant-horn extext B P cov-P alpha)
      (triangle-dependent-shape-total B P alpha)
      (comparison-from-constant-triangle extext B P cov-P alpha)
      (horn-to-triangle-dependent-shape-total B P alpha)
      (constant-triangle-comparison-commutes extext B P cov-P alpha)

#variable S : U

#def equiv-maps-from-covariant-triangle-pushout uses (funext extext B P cov-P alpha S)
  : Equiv (covariant-triangle-pushout → S) (compatible-covariant-triangle-maps extext B P cov-P alpha S)
  :=
    let H0 : U := constant-horn-total B P alpha in
    let T0 : U := constant-triangle-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let incl0 : H0 → T0 := constant-horn-to-triangle B P alpha in
    let comp-H : H0 → H := comparison-from-constant-horn extext B P cov-P alpha in
    let Cocones : U := homotopy-pushout-cocones H0 T0 H incl0 comp-H S in
    let Compatibility : U := compatible-covariant-triangle-maps extext B P cov-P alpha S in
    let to-compatibility : Cocones → Compatibility :=
      \ (g , (f , h)) → (g , (f , eq-htpy funext H0 (\ _ → S) (\ a → f (incl0 a)) (\ a → g (comp-H a)) h)) in
    let define-equiv : is-equiv Cocones Compatibility to-compatibility :=
      is-equiv-total-is-equiv-fiberwise (H → S)
        (\ g → Σ (f : T0 → S) , (a : H0) → f (incl0 a) = g (comp-H a))
        (\ g → Σ (f : T0 → S) , (\ (a : H0) → f (incl0 a)) = (\ (a : H0) → g (comp-H a)))
        (\ g (f , h) → (f , eq-htpy funext H0 (\ _ → S) (\ a → f (incl0 a)) (\ a → g (comp-H a)) h))
        (\ g → is-equiv-total-is-equiv-fiberwise (T0 → S)
          (\ f → (a : H0) → f (incl0 a) = g (comp-H a))
          (\ f → (\ (a : H0) → f (incl0 a)) = (\ (a : H0) → g (comp-H a)))
          (\ f → eq-htpy funext H0 (\ _ → S) (\ a → f (incl0 a)) (\ a → g (comp-H a)))
          (\ f → is-equiv-retraction-is-equiv
            ((\ (a : H0) → f (incl0 a)) = (\ (a : H0) → g (comp-H a)))
            ((a : H0) → f (incl0 a) = g (comp-H a))
            (htpy-eq H0 (\ _ → S) (\ a → f (incl0 a)) (\ a → g (comp-H a)))
            (funext H0 (\ _ → S) (\ a → f (incl0 a)) (\ a → g (comp-H a))))) in
    equiv-comp (covariant-triangle-pushout → S) Cocones Compatibility
      (equiv-restrict-to-pushout-cocone funext H0 T0 H incl0 comp-H S)
      (to-compatibility , define-equiv)

#def precomposition-by-covariant-triangle-pushout-comparison uses (extext B P cov-P alpha S)
  ( f : triangle-dependent-shape-total B P alpha → S)
  : covariant-triangle-pushout → S
  := \ z → f (compare-covariant-triangle-pushout z)

#def precomposition-gives-covariant-triangle-gluing-data uses (funext extext B P cov-P alpha S)
  ( f : triangle-dependent-shape-total B P alpha → S)
  : first equiv-maps-from-covariant-triangle-pushout (precomposition-by-covariant-triangle-pushout-comparison f)
    = restrict-to-covariant-triangle-gluing-data extext funext B P cov-P alpha S f
  :=
    let H0 : U := constant-horn-total B P alpha in
    let T0 : U := constant-triangle-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let Q : U := covariant-triangle-pushout in
    let incl0 : H0 → T0 := constant-horn-to-triangle B P alpha in
    let incl : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    let comp-H : H0 → H := comparison-from-constant-horn extext B P cov-P alpha in
    let comp-T : T0 → T := comparison-from-constant-triangle extext B P cov-P alpha in
    let compare : Q → T := compare-covariant-triangle-pushout in
    let l : T0 → Q := pushout-left H0 T0 H incl0 comp-H in
    let r : H → Q := pushout-right H0 T0 H incl0 comp-H in
    let glue := pushout-glue H0 T0 H incl0 comp-H in
    let comparison-homotopy := constant-triangle-comparison-commutes extext B P cov-P alpha in
    let agrees : H0 → U := \ a → f (comp-T (incl0 a)) = f (incl (comp-H a)) in
    let via-pushout : (a : H0) → agrees a := \ a →
      ap Q S (l (incl0 a)) (r (comp-H a)) (\ z → f (compare z)) (glue a) in
    let via-comparison : (a : H0) → agrees a := \ a →
      ap T S (comp-T (incl0 a)) (incl (comp-H a)) f (comparison-homotopy a) in
    let agree-paths : (a : H0) → via-pushout a = via-comparison a := \ a →
      let from : Q := l (incl0 a) in
      let to : Q := r (comp-H a) in
      let from-T : T := comp-T (incl0 a) in
      let to-T : T := incl (comp-H a) in
      let ap-f : (from-T = to-T) → agrees a := ap T S from-T to-T f in
      let compute-path := compute-rec-homotopy-pushout-pushout-glue H0 T0 H incl0 comp-H T
        comp-T incl comparison-homotopy a in
      concat (agrees a) (via-pushout a) (ap-f (ap Q T from to compare (glue a))) (via-comparison a)
        (ap-comp Q T S from to compare f (glue a))
        (ap (from-T = to-T) (agrees a) (ap Q T from to compare (glue a)) (comparison-homotopy a) ap-f compute-path) in
    ap ((a : H0) → agrees a) (compatible-covariant-triangle-maps extext B P cov-P alpha S)
      via-pushout via-comparison
      (\ h → (\ b → f (incl b) , (\ t → f (comp-T t) ,
        eq-htpy funext H0 (\ _ → S) (\ a → f (comp-T (incl0 a))) (\ a → f (incl (comp-H a))) h)))
      (eq-htpy funext H0 agrees via-pushout via-comparison agree-paths)

#def iff-covariant-triangle-gluing-and-pushout-comparison uses (funext extext B P cov-P alpha S)
  : iff
      (is-equiv (triangle-dependent-shape-total B P alpha → S)
        (compatible-covariant-triangle-maps extext B P cov-P alpha S)
        (restrict-to-covariant-triangle-gluing-data extext funext B P cov-P alpha S))
      (is-equiv (triangle-dependent-shape-total B P alpha → S) (covariant-triangle-pushout → S)
        precomposition-by-covariant-triangle-pushout-comparison)
  :=
    let X : U := triangle-dependent-shape-total B P alpha → S in
    let Y : U := covariant-triangle-pushout → S in
    let Z : U := compatible-covariant-triangle-maps extext B P cov-P alpha S in
    let f : X → Y := precomposition-by-covariant-triangle-pushout-comparison in
    let equiv-YZ : Equiv Y Z := equiv-maps-from-covariant-triangle-pushout in
    let g : Y → Z := first equiv-YZ in
    let k : X → Z := restrict-to-covariant-triangle-gluing-data extext funext B P cov-P alpha S in
    let H := precomposition-gives-covariant-triangle-gluing-data in
    ( \ gluing → is-equiv-right-factor X Y Z f g (second equiv-YZ)
        (is-equiv-homotopy X Z (\ h → g (f h)) k H gluing)
    , \ comparison → is-equiv-rev-homotopy X Z (\ h → g (f h)) k H
        (is-equiv-comp X Y Z f comparison g (second equiv-YZ)))

#end covariant-triangle-pushout
```

## An equivalent test using only the horn restriction

For Segal targets, the constant-coefficient restriction already has
contractible fibers. Therefore the map forgetting the constant part
of the gluing data is an equivalence. Together with the pushout
mapping property, this gives both directions of the criterion.

```rzk
#def iff-horn-restriction-and-covariant-pushout-comparison
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( alpha : Δ² → B)
  ( S : U)
  ( seg-S : is-segal S)
  : iff (is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha)
      (is-equiv (triangle-dependent-shape-total B P alpha → S)
        (covariant-triangle-pushout extext B P cov-P alpha → S)
        (precomposition-by-covariant-triangle-pushout-comparison extext B P cov-P alpha S))
  :=
    let F0 : U := initial-covariant-triangle-fiber B P alpha in
    let H0 : U := constant-horn-total B P alpha in
    let T0 : U := constant-triangle-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let test : U := F0 → S in
    let P0 : B → U := \ _ → F0 in
    let restrict0 : (T0 → S) → (H0 → S) := \ h z → h (constant-horn-to-triangle B P alpha z) in
    let seg-test : is-segal test := is-segal-function-type funext F0 (\ _ → S) (\ _ → seg-S) in
    let restrict0-equiv : is-equiv (T0 → S) (H0 → S) restrict0 :=
      first (iff-relative-inner-horn-filling-and-restriction-on-shape-totals B S P0 alpha funext)
        (has-unique-inner-extensions-is-segal test seg-test) in
    let X : U := T → S in
    let Y : U := compatible-covariant-triangle-maps extext B P cov-P alpha S in
    let Z : U := H → S in
    let gluing : X → Y := restrict-to-covariant-triangle-gluing-data extext funext B P cov-P alpha S in
    let data-over : Z → U := \ h → fib (T0 → S) (H0 → S) restrict0
      (\ z → h (comparison-from-constant-horn extext B P cov-P alpha z)) in
    let forget : Y → Z := projection-total-type Z data-over in
    let forget-equiv : is-equiv Y Z forget :=
      is-equiv-projection-total-type-is-contr-fiber Z data-over
        (\ h → is-contr-map-is-equiv (T0 → S) (H0 → S) restrict0 restrict0-equiv
          (\ z → h (comparison-from-constant-horn extext B P cov-P alpha z))) in
    let criterion := iff-covariant-triangle-gluing-and-pushout-comparison funext extext B P cov-P alpha S in
    ( \ restrict-equiv → first criterion (is-equiv-right-factor X Y Z gluing forget forget-equiv restrict-equiv)
    , \ compare-equiv →
        is-equiv-restrict-maps-to-covariant-horn-from-gluing extext funext B P cov-P alpha S seg-S
          (second criterion compare-equiv))
```
