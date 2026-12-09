# Attaching inner horn fillers over a base

A family of boundary maps determines a homotopy pushout that adds
one filler for each boundary. Restriction from the pushout is an
equivalence on maps into every target local for the attaching map.
For the realised inner horn this means every Segal target.

The construction can be performed over an arbitrary base by
indexing the attached cells by both a boundary in the source and
a compatible filler in the base. This gives a single relative
attachment step of the kind used in the factorization in
[Lurie, Higher Algebra, proof of Proposition B.3.2](https://www.math.ias.edu/~lurie/papers/HA.pdf).

```rzk
#lang rzk-1

#def is-equiv-restrict-to-right-of-pushout
  ( funext : FunExt)
  ( K D A : U)
  ( r : K → D)
  ( b : K → A)
  ( S : U)
  ( local-S : is-equiv (D → S) (K → S) (\ g z → g (r z)))
  : is-equiv (homotopy-pushout K D A r b → S) (A → S) (\ g a → g (pushout-right K D A r b a))
  :=
    let W : U := homotopy-pushout K D A r b in
    let map-attach : (D → S) → (K → S) := \ g z → g (r z) in
    let extension : (A → S) → U := \ f → Σ (g : D → S) , (z : K) → g (r z) = f (b z) in
    let C : U := homotopy-pushout-cocones K D A r b S in
    let contr-extension : (f : A → S) → is-contr (extension f) := \ f →
      let h : K → S := \ z → f (b z) in
      let F : U := fib (D → S) (K → S) map-attach h in
      let e : Equiv F (extension f) :=
        total-equiv-family-of-equiv (D → S) (\ g → map-attach g = h) (\ g → (z : K) → map-attach g z = h z)
          (\ g → (htpy-eq K (\ _ → S) (map-attach g) h , funext K (\ _ → S) (map-attach g) h)) in
      is-contr-equiv-is-contr F (extension f) e
        (is-contr-map-is-equiv (D → S) (K → S) map-attach local-S h) in
    let e := equiv-restrict-to-pushout-cocone funext K D A r b S in
    is-equiv-comp (W → S) C (A → S) (first e) (second e)
      (projection-total-type (A → S) extension)
      (second (equiv-total-type-is-contr-fiber (A → S) extension contr-extension))


#section horn-attachment

#variables X Y A I : U
#variable i : X → Y
#variable boundary : I → X → A

#def horn-attachment-restrict-index uses (I X Y i)
  : product I X → product I Y
  := \ (c , x) → (c , i x)

#def horn-attachment-evaluate-boundary uses (I X A boundary)
  : product I X → A
  := \ (c , x) → boundary c x

#def horn-attachment uses (I X Y A i boundary)
  : U
  :=
    homotopy-pushout (product I X) (product I Y) A
      horn-attachment-restrict-index horn-attachment-evaluate-boundary

#def horn-attachment-unit uses (I X Y A i boundary)
  : A → horn-attachment
  :=
    pushout-right (product I X) (product I Y) A
      horn-attachment-restrict-index horn-attachment-evaluate-boundary

#def horn-attachment-cell uses (I X Y A i boundary)
  ( c : I)
  ( y : Y)
  : horn-attachment
  :=
    pushout-left (product I X) (product I Y) A
      horn-attachment-restrict-index horn-attachment-evaluate-boundary (c , y)

#def horn-attachment-cell-on-boundary uses (I X Y A i boundary)
  ( c : I)
  ( x : X)
  : horn-attachment-cell c (i x) = horn-attachment-unit (boundary c x)
  :=
    pushout-glue (product I X) (product I Y) A
      horn-attachment-restrict-index horn-attachment-evaluate-boundary (c , x)

#def is-equiv-restrict-along-horn-attachment uses (I X Y A i boundary)
  ( funext : FunExt)
  ( S : U)
  ( local-S : is-equiv (Y → S) (X → S) (\ f x → f (i x)))
  : is-equiv (horn-attachment → S) (A → S) (\ g a → g (horn-attachment-unit a))
  :=
    let K : U := product I X in
    let D : U := product I Y in
    let r : K → D := horn-attachment-restrict-index in
    let b : K → A := horn-attachment-evaluate-boundary in
    let map-attach : (D → S) → (K → S) := \ g z → g (r z) in
    let res : (Y → S) → (X → S) := \ g x → g (i x) in
    let (s , law-s) := has-section-is-equiv (Y → S) (X → S) res local-S in
    let (j , law-j) := has-retraction-is-equiv (Y → S) (X → S) res local-S in
    let s-all : (K → S) → (D → S) := \ g (c , y) → s (\ x → g (c , x)) y in
    let j-all : (K → S) → (D → S) := \ g (c , y) → j (\ x → g (c , x)) y in
    let section-law : (g : K → S) → map-attach (s-all g) = g := \ g →
      eq-htpy funext K (\ _ → S) (map-attach (s-all g)) g
        (\ (c , x) →
          let f : X → S := \ x' → g (c , x') in
          ap (X → S) S (res (s f)) f (\ k → k x) (law-s f)) in
    let retraction-law : (g : D → S) → j-all (map-attach g) = g := \ g →
      eq-htpy funext D (\ _ → S) (j-all (map-attach g)) g
        (\ (c , y) →
          let f : Y → S := \ y' → g (c , y') in
          ap (Y → S) S (j (res f)) f (\ k → k y) (law-j f)) in
    let is-equiv-map-attach : is-equiv (D → S) (K → S) map-attach :=
      ((j-all , retraction-law) , (s-all , section-law)) in
    is-equiv-restrict-to-right-of-pushout funext K D A r b S is-equiv-map-attach

#end horn-attachment

#def equiv-of-maps-realised-and-shape-horn-restriction
  ( funext : FunExt)
  ( S : U)
  : Equiv-of-maps (realised-triangle → S) (realised-inner-horn → S)
      (\ g x → g (realised-inner-horn-inclusion x)) (Δ² → S) (Λ → S) (horn-restriction S)
  :=
    let X : U := realised-inner-horn in
    let Y : U := realised-triangle in
    let L : U := Δ² → S in
    let R : U := Λ → S in
    let triangle-eval : (Y → S) → L := \ g p → g (realised-shape-point (2 × 2) Δ² p) in
    let horn-eval : (X → S) → R := \ g p → g (realised-shape-point (2 × 2) Λ²₁ p) in
    let triangle-fold : L → Y → S := rec-realised-shape (2 × 2) Δ² S in
    let horn-fold : R → X → S := rec-realised-shape (2 × 2) Λ²₁ S in
    let eT : is-equiv (Y → S) L triangle-eval :=
      ((triangle-fold , \ g →
        eq-htpy funext Y (\ _ → S) (triangle-fold (triangle-eval g)) g
          (ind-realised-shape (2 × 2) Δ² (\ y → triangle-fold (triangle-eval g) y = g y) (\ _ → refl))) ,
        (triangle-fold , \ _ → refl)) in
    let eH : is-equiv (X → S) R horn-eval :=
      ((horn-fold , \ g →
        eq-htpy funext X (\ _ → S) (horn-fold (horn-eval g)) g
          (ind-realised-shape (2 × 2) Λ²₁ (\ x → horn-fold (horn-eval g) x = g x) (\ _ → refl))) ,
        (horn-fold , \ _ → refl)) in
    (((triangle-eval , horn-eval) , \ _ → refl) , (eT , eH))

#def is-equiv-realised-inner-horn-restriction-into-segal
  ( funext : FunExt)
  ( S : U)
  ( seg-S : is-segal S)
  : is-equiv (realised-triangle → S) (realised-inner-horn → S)
      (\ g x → g (realised-inner-horn-inclusion x))
  :=
    is-equiv-Equiv-is-equiv (realised-triangle → S) (realised-inner-horn → S)
      (\ g x → g (realised-inner-horn-inclusion x)) (Δ² → S) (Λ → S) (horn-restriction S)
      (equiv-of-maps-realised-and-shape-horn-restriction funext S) (is-local-horn-inclusion-is-segal S seg-S)

#section relative-attachment

#variables X Y A B : U
#variable i : X → Y
#variable p : A → B

#def relative-attachment-data uses (X Y A B i p)
  : U
  := Σ (b : X → A) , Σ (f : Y → B) , (z : X) → f (i z) = p (b z)

#def relative-attachment-boundary uses (X Y A B i p)
  : relative-attachment-data → X → A
  := \ c → first c

#def relative-attachment uses (X Y A B i p)
  : U
  :=
    horn-attachment X Y A relative-attachment-data i relative-attachment-boundary

#def relative-attachment-unit uses (X Y A B i p)
  : A → relative-attachment
  :=
    horn-attachment-unit X Y A relative-attachment-data i relative-attachment-boundary

#def relative-attachment-projection uses (X Y A B i p)
  : relative-attachment → B
  :=
    let I : U := relative-attachment-data in
    rec-homotopy-pushout (product I X) (product I Y) A
      (horn-attachment-restrict-index X Y I i)
      (horn-attachment-evaluate-boundary X A I relative-attachment-boundary)
      B (\ ((_ , (f , _)) , y) → f y) p (\ ((_ , (_ , homotopy)) , x) → homotopy x)

#def relative-attachment-filler uses (X Y A B i p)
  ( (b , (f , boundary)) : relative-attachment-data)
  : Σ (g : Y → relative-attachment) ,
      Σ (h : (y : Y) → relative-attachment-projection (g y) = f y) ,
        Σ (on-boundary : (x : X) → g (i x) = relative-attachment-unit (b x)) ,
          (x : X) →
            ap relative-attachment B (g (i x)) (relative-attachment-unit (b x))
              relative-attachment-projection (on-boundary x) =
            concat B (relative-attachment-projection (g (i x))) (f (i x)) (p (b x)) (h (i x)) (boundary x)
  :=
    let I : U := relative-attachment-data in
    let c : I := (b , (f , boundary)) in
    let r : product I X → product I Y := horn-attachment-restrict-index X Y I i in
    let l : product I X → A := horn-attachment-evaluate-boundary X A I relative-attachment-boundary in
    let to-base : product I Y → B := \ ((_ , (f' , _)) , y) → f' y in
    let gluing : (z : product I X) → to-base (r z) = p (l z) :=
      \ ((_ , (_ , path)) , x) → path x in
    ( horn-attachment-cell X Y A I i relative-attachment-boundary c
    , ( \ _ → refl
      , ( horn-attachment-cell-on-boundary X Y A I i relative-attachment-boundary c
        , \ x →
            let beta := compute-rec-homotopy-pushout-pushout-glue (product I X) (product I Y) A r l B to-base p gluing (c , x) in
            let P : U := f (i x) = p (b x) in
            let a : P := ap relative-attachment B
              (horn-attachment-cell X Y A I i relative-attachment-boundary c (i x))
              (relative-attachment-unit (b x)) relative-attachment-projection
              (horn-attachment-cell-on-boundary X Y A I i relative-attachment-boundary c x) in
            let d : P := concat B (f (i x)) (f (i x)) (p (b x)) refl (boundary x) in
            concat P a (boundary x) d beta
              (rev P d (boundary x) (left-unit-concat B (f (i x)) (p (b x)) (boundary x))))))

#def is-equiv-restrict-along-relative-attachment uses (X Y A B i p)
  ( funext : FunExt)
  ( S : U)
  ( local-S : is-equiv (Y → S) (X → S) (\ g x → g (i x)))
  : is-equiv (relative-attachment → S) (A → S) (\ g a → g (relative-attachment-unit a))
  :=
    is-equiv-restrict-along-horn-attachment X Y A relative-attachment-data i relative-attachment-boundary funext S local-S

#end relative-attachment

#def relative-inner-horn-attachment
  ( A B : U)
  ( p : A → B)
  : U
  := relative-attachment realised-inner-horn realised-triangle A B realised-inner-horn-inclusion p

#def relative-inner-horn-attachment-unit
  ( A B : U)
  ( p : A → B)
  : A → relative-inner-horn-attachment A B p
  := relative-attachment-unit realised-inner-horn realised-triangle A B realised-inner-horn-inclusion p

#def relative-inner-horn-attachment-projection
  ( A B : U)
  ( p : A → B)
  : relative-inner-horn-attachment A B p → B
  := relative-attachment-projection realised-inner-horn realised-triangle A B realised-inner-horn-inclusion p

#def is-equiv-restrict-along-relative-inner-horn-attachment
  ( funext : FunExt)
  ( A B : U)
  ( p : A → B)
  ( S : U)
  ( seg-S : is-segal S)
  : is-equiv (relative-inner-horn-attachment A B p → S) (A → S)
      (\ g a → g (relative-inner-horn-attachment-unit A B p a))
  :=
    is-equiv-restrict-along-relative-attachment realised-inner-horn realised-triangle A B
      realised-inner-horn-inclusion p funext S (is-equiv-realised-inner-horn-restriction-into-segal funext S seg-S)
```

## Attaching paths between fillers

The codiagonal of the attaching map is the fold from two copies
of the target with their boundaries identified. Any target local
for the original map is also local for the fold. A relative
attachment along the fold therefore adds comparisons of fillers
with a common boundary and retains the same mapping property.

```rzk
#def horn-codiagonal
  ( X Y : U)
  ( i : X → Y)
  : homotopy-pushout X Y Y i i → Y
  :=
    rec-homotopy-pushout X Y Y i i Y (identity Y) (identity Y) (\ _ → refl)

#def is-equiv-restrict-along-codiagonal
  ( funext : FunExt)
  ( X Y : U)
  ( i : X → Y)
  ( S : U)
  ( local-S : is-equiv (Y → S) (X → S) (\ g x → g (i x)))
  : is-equiv (Y → S) (homotopy-pushout X Y Y i i → S)
      (\ g z → g (horn-codiagonal X Y i z))
  :=
    let P : U := homotopy-pushout X Y Y i i in
    let res : (P → S) → (Y → S) := \ g y → g (pushout-right X Y Y i i y) in
    let extend : (Y → S) → (P → S) := \ g z → g (horn-codiagonal X Y i z) in
    is-equiv-right-factor (Y → S) (P → S) (Y → S) extend res
      (is-equiv-restrict-to-right-of-pushout funext X Y Y i i S local-S)
      (is-equiv-identity (Y → S))

#def double-inner-horn
  : U
  := homotopy-pushout realised-inner-horn realised-triangle realised-triangle
      realised-inner-horn-inclusion realised-inner-horn-inclusion

#def fold-double-inner-horn
  : double-inner-horn → realised-triangle
  := horn-codiagonal realised-inner-horn realised-triangle realised-inner-horn-inclusion

#def relative-inner-horn-path-attachment
  ( A B : U)
  ( p : A → B)
  : U
  := relative-attachment double-inner-horn realised-triangle A B fold-double-inner-horn p

#def relative-inner-horn-path-attachment-unit
  ( A B : U)
  ( p : A → B)
  : A → relative-inner-horn-path-attachment A B p
  := relative-attachment-unit double-inner-horn realised-triangle A B fold-double-inner-horn p

#def relative-inner-horn-path-attachment-projection
  ( A B : U)
  ( p : A → B)
  : relative-inner-horn-path-attachment A B p → B
  := relative-attachment-projection double-inner-horn realised-triangle A B fold-double-inner-horn p

#def is-equiv-restrict-along-relative-inner-horn-path-attachment
  ( funext : FunExt)
  ( A B : U)
  ( p : A → B)
  ( S : U)
  ( seg-S : is-segal S)
  : is-equiv (relative-inner-horn-path-attachment A B p → S) (A → S)
      (\ g a → g (relative-inner-horn-path-attachment-unit A B p a))
  :=
    is-equiv-restrict-along-relative-attachment double-inner-horn realised-triangle A B fold-double-inner-horn p funext S
      (is-equiv-restrict-along-codiagonal funext realised-inner-horn realised-triangle realised-inner-horn-inclusion S
        (is-equiv-realised-inner-horn-restriction-into-segal funext S seg-S))
```
