# Naturality of chosen loop nullhomotopies

The canonical zero maps from chosen loop objects to their targets
have the naturality square of Riehl–Shulman, Proposition 6.6.
Along a specified edge the chosen loop nullhomotopies give a path
of these zero-map families by extension extensionality. Its
naturality square gives the comparison of the two whiskered
nullhomotopies used with Cnossen, Definition 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def ap-eval-edge-family-ext-htpy
  ( D : (t : Δ¹) → U)
  ( f g : (t : Δ¹) → D t)
  ( p : f = g)
  ( t : 2 | Δ¹ t)
  : ap ((s : Δ¹) → D s) (D t) f g (\ h → h t) p =
      ext-htpy-eq 2 (\ s → Δ¹ s) (\ _ → ⊥) D (\ _ → recBOT) f g p t
  :=
    ind-path ((s : Δ¹) → D s) f
      (\ g' p' → ap ((s : Δ¹) → D s) (D t) f g' (\ h → h t) p' =
        ext-htpy-eq 2 (\ s → Δ¹ s) (\ _ → ⊥) D (\ _ → recBOT) f g' p' t)
      refl g p

#section chosen-loop-nullhomotopy-naturality

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-loop-zero-naturality-path uses (extext A seg-A z zero-z chosen-fibers)
  ( x y : A)
  ( k : hom A x y)
  : let loop-object := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers v) in
    let from-loop := \ (v : A) → zero-morphism A seg-A z zero-z (loop-object v) v in
    comp-is-segal A seg-A (loop-object x) (loop-object y) y
      (ap-hom A A loop-object x y k) (from-loop y) =
      comp-is-segal A seg-A (loop-object x) x y (from-loop x) k
  :=
    let loop-object := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers v) in
    let from-loop := \ (v : A) → zero-morphism A seg-A z zero-z (loop-object v) v in
    naturality-nat-trans-is-segal A A seg-A loop-object (identity A)
      (\ s v → from-loop v s) x y k

#def chosen-loop-nullhomotopy-naturality uses (extext A seg-A z zero-z chosen-fibers)
  ( x y : A)
  ( k : hom A x y)
  : let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let zy := zero-morphism A seg-A z zero-z oy y in
    let W := hom A ox y in
    let whisker-left := comp-is-segal A seg-A ox oy y (ap-hom A A O x y k) in
    let whisker-right := postcomp-is-segal A seg-A x y k ox in
    let lhs := whisker-left zy in
    let rhs := whisker-right zx in
    let square := chosen-loop-zero-naturality-path x y k in
    concat W lhs lhs rhs (ap (hom A oy y) W zy zy whisker-left (first (second (loop-square y)))) square =
      concat W lhs rhs rhs square (ap (hom A ox x) W zx zx whisker-right (first (second (loop-square x))))
  :=
    let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let W := hom A ox y in
    let D := \ (t : Δ¹) → hom A (O (k t)) (k t) in
    let E := (t : Δ¹) → D t in
    let zeros : E := \ t → zero-morphism A seg-A z zero-z (O (k t)) (k t) in
    let zero-paths := (t : Δ¹) → zeros t = zeros t in
    let nulls : zero-paths := \ t → first (second (loop-square (k t))) in
    let pointwise := ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D (\ _ → recBOT) zeros zeros in
    let (choose-path , section-law) := second (extext 2 (\ t → Δ¹ t) (\ _ → ⊥) D (\ _ → recBOT) zeros zeros) in
    let paths := choose-path nulls in
    let eval-path := \ (t : Δ¹) →
      concat (zeros t = zeros t)
        (ap E (D t) zeros zeros (\ h → h t) paths) (pointwise paths t) (nulls t)
        (ap-eval-edge-family-ext-htpy D zeros zeros paths t)
        (ap zero-paths (zeros t = zeros t) (pointwise paths) nulls (\ h → h t) (section-law nulls)) in
    let whisker-left := comp-is-segal A seg-A ox oy y (ap-hom A A O x y k) in
    let whisker-right := postcomp-is-segal A seg-A x y k ox in
    let L := \ (h : E) → whisker-left (h 1₂) in
    let R := \ (h : E) → whisker-right (h 0₂) in
    let K : (h : E) → L h = R h :=
      \ h → comp-eq-square-is-segal A seg-A (\ (s , t) → h t s) in
    let zx := zeros 0₂ in
    let zy := zeros 1₂ in
    let lhs := L zeros in
    let rhs := R zeros in
    let lhs-path := ap (D 1₂) W zy zy whisker-left (nulls 1₂) in
    let rhs-path := ap (D 0₂) W zx zx whisker-right (nulls 0₂) in
    let left-action := concat (lhs = lhs) (ap E W zeros zeros L paths)
      (ap (D 1₂) W zy zy whisker-left (ap E (D 1₂) zeros zeros (\ h → h 1₂) paths)) lhs-path
      (ap-comp E (D 1₂) W zeros zeros (\ h → h 1₂) whisker-left paths)
      (ap (zy = zy) (lhs = lhs) (ap E (D 1₂) zeros zeros (\ h → h 1₂) paths) (nulls 1₂)
        (ap (D 1₂) W zy zy whisker-left) (eval-path 1₂)) in
    let right-action := concat (rhs = rhs) (ap E W zeros zeros R paths)
      (ap (D 0₂) W zx zx whisker-right (ap E (D 0₂) zeros zeros (\ h → h 0₂) paths)) rhs-path
      (ap-comp E (D 0₂) W zeros zeros (\ h → h 0₂) whisker-right paths)
      (ap (zx = zx) (rhs = rhs) (ap E (D 0₂) zeros zeros (\ h → h 0₂) paths) (nulls 0₂)
        (ap (D 0₂) W zx zx whisker-right) (eval-path 0₂)) in
    naturality-of-homotopy-with-specified-path-actions E W L R K zeros zeros paths lhs-path rhs-path
      (rev (lhs = lhs) (ap E W zeros zeros L paths) lhs-path left-action) right-action

#end chosen-loop-nullhomotopy-naturality
```
