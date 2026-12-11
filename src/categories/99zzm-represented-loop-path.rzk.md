# The represented path of a loop arrow

The universal property of a supplied loop square sends an arrow into
its loop object to a loop at the zero morphism. This loop is computed
by whiskering the specified nullhomotopy. The comparison at either end
uses the Segal associator and the same contraction of the hom type into
zero. This is the mapping-space description of loops in Cnossen,
Definition 4.1.6, Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def transport-both-ends-of-image-loop
  ( D W : U)
  ( H : D → W)
  ( c d : D)
  ( p : c = d)
  ( L : H d = H d)
  : let back := rev D c d p in
    let forward := ap D W c d H p in
    transport D (\ u → H u = H c) d c back
      (transport D (\ v → H d = H v) d c back L) =
    triple-concat W (H c) (H d) (H d) (H c)
      forward L (rev W (H c) (H d) forward)
  :=
    ind-path D c
      (\ d' p' →
        (L' : H d' = H d') →
        let back := rev D c d' p' in
        let forward := ap D W c d' H p' in
        transport D (\ u → H u = H c) d' c back
          (transport D (\ v → H d' = H v) d' c back L') =
        triple-concat W (H c) (H d') (H d') (H c)
          forward L' (rev W (H c) (H d') forward))
      (\ L' → rev (H c = H c) (concat W (H c) (H c) (H c) refl L') L'
        (left-unit-concat W (H c) (H c) L')) d p L

#section represented-loop-path

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables t y oy : A
#variable null : zero-morphism A seg-A z zero-z oy y = zero-morphism A seg-A z zero-z oy y

#def represented-path-in-loop-square uses (extext A seg-A z zero-z t y oy null)
  ( h : hom A t oy)
  : let base := zero-morphism A seg-A z zero-z t y in
    base = base
  :=
    let terminal := second zero-z t in
    let tc := first terminal in
    let oz := first (second zero-z oy) in
    let zy := first (first zero-z y) in
    let D := hom A t z in
    let W := hom A t y in
    let H := \ (v : D) → comp-is-segal A seg-A t z y v zy in
    let hc := comp-is-segal A seg-A t oy z h oz in
    let pasting := comp-is-segal A seg-A t oy y h (zero-morphism A seg-A z zero-z oy y) in
    let comparison := ap D W tc hc H (second terminal hc) in
    let assoc := associative-is-segal extext A seg-A t oy z y h oz zy in
    let whiskered := ap (hom A oy y) W (zero-morphism A seg-A z zero-z oy y)
      (zero-morphism A seg-A z zero-z oy y) (comp-is-segal A seg-A t oy y h) null in
    let unnormalized := triple-concat W (H hc) pasting pasting (H hc)
      assoc whiskered (rev W (H hc) pasting assoc) in
    triple-concat W (H tc) (H hc) (H hc) (H tc) comparison unnormalized (rev W (H tc) (H hc) comparison)

#variable universal : is-fiber-square-with-zero-object extext A seg-A oy z z y zero-z
  (first (second zero-z oy)) (first (first zero-z y)) null

#def represented-path-in-loop-square-computation uses (extext A seg-A z zero-z t y oy null universal)
  ( h : hom A t oy)
  : let D := hom A t z in
    let W := hom A t y in
    let H := \ (v : D) → comp-is-segal A seg-A t z y v (first (first zero-z y)) in
    let base := H (first (second zero-z t)) in
    let first-equiv := equiv-hom-fiber-is-fiber-square extext A seg-A oy z z y zero-z
      (first (second zero-z oy)) (first (first zero-z y)) null universal t in
    first (equiv-center-fiber-total-type-is-contr-base D (second zero-z t) (\ u → H u = base))
      (first first-equiv h) = represented-path-in-loop-square h
  :=
    let terminal := second zero-z t in
    let tc := first terminal in
    let oz := first (second zero-z oy) in
    let zy := first (first zero-z y) in
    let D := hom A t z in
    let W := hom A t y in
    let H := \ (v : D) → comp-is-segal A seg-A t z y v zy in
    let hc := comp-is-segal A seg-A t oy z h oz in
    let comparison := restrict-hom-to-pullback-cone extext A seg-A oy z z y
      oz oz zy zy null t h in
    let unnormalized := second (second comparison) in
    let back := rev D tc hc (second terminal hc) in
    let Fib := \ (v : D) → Σ (u : D) , H u = H v in
    let initial-fiber := equiv-hom-fiber-is-fiber-square extext A seg-A oy z z y zero-z
      oz zy null universal t in
    let collapse := first (equiv-center-fiber-total-type-is-contr-base D terminal (\ u → H u = H tc)) in
    let dependent-pair := \ (v : D) → \ (p : hc = v) → transport D Fib hc v p (hc , unnormalized) =
      (hc , transport D (\ q → H hc = H q) hc v p unnormalized) in
    let fiber-path := ind-path D hc dependent-pair refl tc back in
    concat (H tc = H tc) (collapse (first initial-fiber h))
      (collapse (hc , transport D (\ q → H hc = H q) hc tc back unnormalized))
      (represented-path-in-loop-square h)
      (ap (Fib tc) (H tc = H tc) (first initial-fiber h)
        (hc , transport D (\ q → H hc = H q) hc tc back unnormalized) collapse fiber-path)
      (transport-both-ends-of-image-loop D W H tc hc (second terminal hc) unnormalized)

#def is-equiv-represented-path-in-loop-square uses (extext A seg-A z zero-z t y oy null universal)
  : let base := zero-morphism A seg-A z zero-z t y in
    is-equiv (hom A t oy) (base = base) represented-path-in-loop-square
  :=
    let D := hom A t z in
    let W := hom A t y in
    let H := \ (v : D) → comp-is-segal A seg-A t z y v (first (first zero-z y)) in
    let base := H (first (second zero-z t)) in
    let first-equiv := equiv-hom-fiber-is-fiber-square extext A seg-A oy z z y zero-z
      (first (second zero-z oy)) (first (first zero-z y)) null universal t in
    let second-equiv := equiv-center-fiber-total-type-is-contr-base D (second zero-z t) (\ u → H u = base) in
    let composite := equiv-comp (hom A t oy) (Σ (u : D) , H u = base) (base = base) first-equiv second-equiv in
    is-equiv-rev-homotopy (hom A t oy) (base = base) (first composite) represented-path-in-loop-square
      represented-path-in-loop-square-computation (second composite)

#def eq-of-represented-paths-in-loop-square uses (extext A seg-A z zero-z t y oy null universal)
  ( h k : hom A t oy)
  ( e : represented-path-in-loop-square h = represented-path-in-loop-square k)
  : h = k
  :=
    let base := zero-morphism A seg-A z zero-z t y in
    let compare := represented-path-in-loop-square in
    let embed := is-emb-is-equiv (hom A t oy) (base = base) compare is-equiv-represented-path-in-loop-square in
    first (first (embed h k)) e

#end represented-loop-path
```
