# Comparing actual square paths through marked source loops

A path between the decoded source loops determines a path between the
full actual test cones. To identify their marked identity data, the
two projected paths must also compose with the later markings to give
the earlier markings. These equations characterize whether the specified
cone path lifts to marked data. Decoding the markings recovers the
actual commutation paths. See Cnossen, Definition 1.3.13 and Theorem 4.2.2,
and HoTT Book, §§2.7 and 4.7.

```rzk
#lang rzk-1

#section marked-cone-equality

#variables C L R : U
#variable top-leg : C → L
#variable left-leg : C → R
#variable top : L
#variable left : R

#def cone-leg-markings uses (C L R top-leg left-leg top left)
  ( c : C)
  : U
  := product (top-leg c = top) (left-leg c = left)

#def cone-marking-coherences uses (C L R top-leg left-leg top left)
  ( c d : C)
  ( a : cone-leg-markings c)
  ( b : cone-leg-markings d)
  ( p : c = d)
  : U
  := product
    (concat L (top-leg c) (top-leg d) top (ap C L c d top-leg p) (first b) = first a)
    (concat R (left-leg c) (left-leg d) left (ap C R c d left-leg p) (second b) = second a)

#def lift-marked-cone-path-from-coherent-leg-projections uses (C L R top-leg left-leg top left)
  ( c d : C)
  ( a : cone-leg-markings c)
  ( b : cone-leg-markings d)
  ( p : c = d)
  ( markings : cone-marking-coherences c d a b p)
  : let M := cone-leg-markings in
    Σ (q : (c , a) =_{Σ (v : C) , M v} (d , b)) ,
      first-path-Σ C M (c , a) (d , b) q = p
  :=
    let M := cone-leg-markings in
    let Goal := \ (v : C) (q : c = v) →
      (m : M v) → (r : cone-marking-coherences c v a m q) →
      Σ (e : (c , a) =_{Σ (w : C) , M w} (v , m)) ,
        first-path-Σ C M (c , a) (v , m) e = q in
    let Base : (m : M c) → (r : cone-marking-coherences c c a m refl) →
      Σ (e : (c , a) =_{Σ (w : C) , M w} (c , m)) ,
        first-path-Σ C M (c , a) (c , m) e = refl :=
      \ m r →
      let L' := top-leg c = top in
      let R' := left-leg c = left in
      let u := concat L (top-leg c) (top-leg c) top refl (first m) in
      let v := concat R (left-leg c) (left-leg c) left refl (second m) in
      let at-top := concat L' (first a) u (first m)
        (rev L' u (first a) (first r)) (left-unit-concat L (top-leg c) top (first m)) in
      let at-left := concat R' (second a) v (second m)
        (rev R' v (second a) (second r)) (left-unit-concat R (left-leg c) left (second m)) in
      let e := path-product L' R' (first a) (first m) (second a) (second m) at-top at-left in
      ( eq-pair C M (c , a) (c , m) (refl , e)
      , first-path-Σ-eq-pair C M (c , a) (c , m) (refl , e)) in
    ind-path C c Goal Base d p b markings

#def coherent-leg-projections-from-lifted-marked-cone-path
  uses (C L R top-leg left-leg top left)
  ( c d : C)
  ( a : cone-leg-markings c)
  ( b : cone-leg-markings d)
  ( p : c = d)
  ( q : (c , a) =_{Σ (v : C) , cone-leg-markings v} (d , b))
  ( over : first-path-Σ C cone-leg-markings (c , a) (d , b) q = p)
  : cone-marking-coherences c d a b p
  :=
    let M := cone-leg-markings in
    let Total := Σ (v : C) , M v in
    let start : Total := (c , a) in
    let finish : Total := (d , b) in
    let Coast := \ (u : Total) (e : start = u) →
      cone-marking-coherences c (first u) a (second u) (first-path-Σ C M start u e) in
    let projected := ind-path Total start Coast
      (left-unit-concat L (top-leg c) top (first a) ,
        left-unit-concat R (left-leg c) left (second a)) finish q in
    transport (c = d) (cone-marking-coherences c d a b)
      (first-path-Σ C M start finish q) p over projected

#end marked-cone-equality

#section actual-loop-span-square-reflection

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def eq-loop-span-square-paths-from-marked-source-loops
  uses (extext A seg-A z zero-z fibers x y w f g)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let u := ap-hom A A O x y f in
    let v := ap-hom A A O x w g in
    let k := O x in
    let L := hom A k (O y) in
    let R := hom A k (O w) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw k in
    let P := comp-is-segal A seg-A k (O y) a u dy = comp-is-segal A seg-A k (O w) a v dw in
    let M := actual-marked-pullback-identity-cone extext A seg-A k (O y) (O w) a u v dy dw in
    let decoder := first (equiv-actual-loop-span-test-cones-to-source-loop extext A seg-A z zero-z fibers x y w f g k) in
    let reflect := eq-actual-loop-span-test-cones-of-eq-source-loop extext A seg-A z zero-z fibers x y w f g k in
    (p q : P) →
    (e : decoder (first (M p)) = decoder (first (M q))) →
    (marks : cone-marking-coherences Cone L R (\ c → first (second c)) (\ c → first c) u v
      (first (M p)) (first (M q)) (second (M p)) (second (M q))
      (reflect (first (M p)) (first (M q)) e)) →
    p = q
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let u := ap-hom A A O x y f in
    let v := ap-hom A A O x w g in
    let k := O x in
    let L := hom A k (O y) in
    let R := hom A k (O w) in
    let Cone := pullback-hom-cones A seg-A (O y) (O w) a dy dw k in
    let M := actual-marked-pullback-identity-cone extext A seg-A k (O y) (O w) a u v dy dw in
    let reflect := eq-actual-loop-span-test-cones-of-eq-source-loop extext A seg-A z zero-z fibers x y w f g k in
    \ p q e marks →
      let c := first (M p) in
      let d := first (M q) in
      let eq := first (lift-marked-cone-path-from-coherent-leg-projections Cone L R
        (\ l → first (second l)) (\ l → first l) u v c d
        (second (M p)) (second (M q)) (reflect c d e) marks) in
      eq-square-path-of-eq-actual-marked-pullback-identity-cones extext A seg-A k (O y) (O w) a u v dy dw p q eq

#end actual-loop-span-square-reflection
```
