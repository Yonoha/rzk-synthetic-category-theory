# Reflexive coherence of the pointed action on loops

```rzk
#lang rzk-1

#def naturality-of-reflexive-homotopy
  ( D W : U)
  ( F : D → W)
  ( x y : D)
  ( p : x = y)
  : nat-htpy D W F F (\ _ → refl) x y p =
    rev (F x = F y) (concat W (F x) (F x) (F y) refl (ap D W x y F p))
      (ap D W x y F p) (left-unit-concat W (F x) (F y) (ap D W x y F p))
  :=
    ind-path D x
      (\ y' p' → nat-htpy D W F F (\ _ → refl) x y' p' =
        rev (F x = F y') (concat W (F x) (F x) (F y') refl (ap D W x y' F p'))
          (ap D W x y' F p') (left-unit-concat W (F x) (F y') (ap D W x y' F p')))
      refl y p

#def reflexive-conjugation-comparison-at-unmarked-point
  ( W : U)
  ( y : W)
  ( ell : y = y)
  : let C := y = y in
    let L := concat W y y y refl in
    let u := left-unit-concat W y y ell in
    concat C (L ell) (L (L ell)) (L ell)
      (ap C C ell (L ell) L (rev C (L ell) ell u))
      (ap C C (L ell) ell L u) =
    refl
  :=
    let C := y = y in
    let L := concat W y y y refl in
    let u := left-unit-concat W y y ell in
    let v := ap C C (L ell) ell L u in
    let a := ap C C ell (L ell) L (rev C (L ell) ell u) in
    let b := rev C (L (L ell)) (L ell) v in
    concat (L ell = L ell) (concat C (L ell) (L (L ell)) (L ell) a v)
      (concat C (L ell) (L (L ell)) (L ell) b v) refl
      (concat-eq-left C (L ell) (L (L ell)) (L ell) a b
        (ap-rev C C (L ell) ell L u) v)
      (left-inverse-concat C (L (L ell)) (L ell) v)

#def conjugated-ap-loops-agree-for-reflexive-homotopy
  ( D W : U)
  ( F : D → W)
  ( x : D)
  ( y : W)
  ( p : y = F x)
  ( ell : x = x)
  : conjugated-ap-loops-agree-for-homotopy D W F F (\ _ → refl) x y p p refl ell = refl
  :=
    let z := F x in
    let C := z = z in
    let raw := ap D W x x F ell in
    let L := concat W z z z refl in
    let n := nat-htpy D W F F (\ _ → refl) x x ell in
    let u := left-unit-concat W z z raw in
    let goal := \ (n' : raw = L raw) →
      concat C (L raw) (L (L raw)) (L raw)
        (ap C C raw (L raw) L n') (ap C C (L raw) raw L u) = refl in
    let base := transport (raw = L raw) goal (rev C (L raw) raw u) n
      (rev (raw = L raw) n (rev C (L raw) raw u)
        (naturality-of-reflexive-homotopy D W F x x ell))
      (reflexive-conjugation-comparison-at-unmarked-point W z raw) in
    ind-path-end W z
      (\ y' p' → conjugated-ap-loops-agree-for-homotopy D W F F (\ _ → refl) x y' p' p' refl ell = refl)
      base y p

#section term-action-of-pointed-map-path

#variables D W : U
#variable x : D
#variable y : W

#def pointed-map-type-at uses (D W x y)
  : U
  := Σ (F : D → W) , y = F x

#def pointed-map-path-outside-homotopy uses (D W x y)
  ( a b : pointed-map-type-at)
  ( p : a = b)
  : (v : D) → first a v = first b v
  :=
    let Q := D → W in
    let proj := \ (F : pointed-map-type-at) → first F in
    htpy-eq D (\ _ → W) (first a) (first b)
      (ap pointed-map-type-at Q a b proj p)

#def pointed-map-path-outside-mark uses (D W x y)
  ( a b : pointed-map-type-at)
  ( p : a = b)
  : concat W y (first a x) (first b x) (second a)
      (pointed-map-path-outside-homotopy a b p x) = second b
  :=
    ind-path pointed-map-type-at a
      (\ b' p' → concat W y (first a x) (first b' x) (second a)
        (pointed-map-path-outside-homotopy a b' p' x) = second b') refl b p

#def pointed-map-loop-action uses (D W x y)
  ( ell : x = x)
  ( a : pointed-map-type-at)
  : y = y
  :=
    let (F , mark) := a in
    conjugate-loop-along-path W y (F x) mark (ap D W x x F ell)

#def pointed-map-actual-path-acts-by-conjugation-comparison uses (D W x y)
  ( ell : x = x)
  ( a b : pointed-map-type-at)
  ( p : a = b)
  : ap pointed-map-type-at (y = y) a b (pointed-map-loop-action ell) p =
    conjugated-ap-loops-agree-for-homotopy D W (first a) (first b)
      (pointed-map-path-outside-homotopy a b p) x y (second a) (second b)
      (pointed-map-path-outside-mark a b p) ell
  :=
    ind-path pointed-map-type-at a
      (\ b' p' → ap pointed-map-type-at (y = y) a b' (pointed-map-loop-action ell) p' =
        conjugated-ap-loops-agree-for-homotopy D W (first a) (first b')
          (pointed-map-path-outside-homotopy a b' p') x y (second a) (second b')
          (pointed-map-path-outside-mark a b' p') ell)
      (rev (pointed-map-loop-action ell a = pointed-map-loop-action ell a)
        (conjugated-ap-loops-agree-for-homotopy D W (first a) (first a)
          (\ _ → refl) x y (second a) (second a) refl ell) refl
        (conjugated-ap-loops-agree-for-reflexive-homotopy D W (first a) x y (second a) ell))
      b p

#end term-action-of-pointed-map-path
```
