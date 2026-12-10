# Naturality of representable pullback restriction

An ambient map between Segal types commutes with restriction to the
representable pullback cone. The path comparing the two restrictions
projects to the canonical composition comparisons on their legs. The
given square path is preserved through the associators and the
homotopy expressing compatibility with precomposition. This verifies
a naturality square for Cnossen, *Stable Homotopy Theory and Higher
Algebra*, Exercise 1.3.11 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def path-with-endpoint-comparisons
  ( H : U)
  ( a a' b' b : H)
  ( l : a = a')
  ( p : a' = b')
  ( r : b = b')
  : a = b
  := triple-concat H a a' b' b l p (rev H b b' r)

#def reverse-path-with-endpoint-comparisons
  ( H : U)
  ( a0 : H)
  ( a1 : H)
  ( p : a0 = a1)
  ( b0 : H)
  ( l : b0 = a0)
  ( b1 : H)
  ( r : b1 = a1)
  : rev H b0 b1 (path-with-endpoint-comparisons H b0 a0 a1 b1 l p r) =
      path-with-endpoint-comparisons H b1 a1 a0 b0 r (rev H a0 a1 p) l
  :=
    let goal :=
      \ (arg-a1 : H) (arg-p : a0 = arg-a1)
        (arg-b0 : H)
        (arg-l : arg-b0 = a0)
        (arg-b1 : H)
        (arg-r : arg-b1 = arg-a1)
        → rev H arg-b0 arg-b1 (path-with-endpoint-comparisons H arg-b0 a0 arg-a1 arg-b1 arg-l arg-p arg-r) =
            path-with-endpoint-comparisons H arg-b1 arg-a1 a0 arg-b0 arg-r (rev H a0 arg-a1 arg-p) arg-l in
    let step2 := \ (chosen-b1 : H) (chosen-r : chosen-b1 = a0) →
      ind-path-end H a0
      (\ b1' r' →
        goal a0 refl a0 refl b1' r')
      refl chosen-b1 chosen-r in
    let step1 := \ (chosen-b0 : H) (chosen-l : chosen-b0 = a0) →
      ind-path-end H a0
      (\ b0' l' →
        (next-b1 : H) → (next-r : next-b1 = a0) →
        goal a0 refl b0' l' next-b1 next-r)
      step2 chosen-b0 chosen-l in
    let step0 := ind-path H a0
      (\ a1' p' →
        (next-b0 : H) → (next-l : next-b0 = a0) →
        (next-b1 : H) → (next-r : next-b1 = a1') →
        goal a1' p' next-b0 next-l next-b1 next-r)
      step1 a1 p in
    step0 b0 l b1 r

#def concat-three-paths-with-endpoint-comparisons
  ( H : U)
  ( a0 : H)
  ( a1 : H)
  ( p1 : a0 = a1)
  ( a2 : H)
  ( p2 : a1 = a2)
  ( a3 : H)
  ( p3 : a2 = a3)
  ( b0 : H)
  ( l0 : b0 = a0)
  ( b1 : H)
  ( l1 : b1 = a1)
  ( b2 : H)
  ( l2 : b2 = a2)
  ( b3 : H)
  ( l3 : b3 = a3)
  : triple-concat H b0 b1 b2 b3
      (path-with-endpoint-comparisons H b0 a0 a1 b1 l0 p1 l1)
      (path-with-endpoint-comparisons H b1 a1 a2 b2 l1 p2 l2)
      (path-with-endpoint-comparisons H b2 a2 a3 b3 l2 p3 l3) =
    path-with-endpoint-comparisons H b0 a0 a3 b3 l0 (triple-concat H a0 a1 a2 a3 p1 p2 p3) l3
  :=
    let goal :=
      \ (arg-a1 : H) (arg-p1 : a0 = arg-a1)
        (arg-a2 : H)
        (arg-p2 : arg-a1 = arg-a2)
        (arg-a3 : H)
        (arg-p3 : arg-a2 = arg-a3)
        (arg-b0 : H)
        (arg-l0 : arg-b0 = a0)
        (arg-b1 : H)
        (arg-l1 : arg-b1 = arg-a1)
        (arg-b2 : H)
        (arg-l2 : arg-b2 = arg-a2)
        (arg-b3 : H)
        (arg-l3 : arg-b3 = arg-a3)
        → triple-concat H arg-b0 arg-b1 arg-b2 arg-b3
            (path-with-endpoint-comparisons H arg-b0 a0 arg-a1 arg-b1 arg-l0 arg-p1 arg-l1)
            (path-with-endpoint-comparisons H arg-b1 arg-a1 arg-a2 arg-b2 arg-l1 arg-p2 arg-l2)
            (path-with-endpoint-comparisons H arg-b2 arg-a2 arg-a3 arg-b3 arg-l2 arg-p3 arg-l3) =
          path-with-endpoint-comparisons H arg-b0 a0 arg-a3 arg-b3 arg-l0 (triple-concat H a0 arg-a1 arg-a2 arg-a3 arg-p1 arg-p2 arg-p3) arg-l3 in
    let step6 := \ (chosen-b3 : H) (chosen-l3 : chosen-b3 = a0) →
      ind-path-end H a0
      (\ b3' l3' →
        goal a0 refl a0 refl a0 refl a0 refl a0 refl a0 refl b3' l3')
      refl chosen-b3 chosen-l3 in
    let step5 := \ (chosen-b2 : H) (chosen-l2 : chosen-b2 = a0) →
      ind-path-end H a0
      (\ b2' l2' →
        (next-b3 : H) → (next-l3 : next-b3 = a0) →
        goal a0 refl a0 refl a0 refl a0 refl a0 refl b2' l2' next-b3 next-l3)
      step6 chosen-b2 chosen-l2 in
    let step4 := \ (chosen-b1 : H) (chosen-l1 : chosen-b1 = a0) →
      ind-path-end H a0
      (\ b1' l1' →
        (next-b2 : H) → (next-l2 : next-b2 = a0) →
        (next-b3 : H) → (next-l3 : next-b3 = a0) →
        goal a0 refl a0 refl a0 refl a0 refl b1' l1' next-b2 next-l2 next-b3 next-l3)
      step5 chosen-b1 chosen-l1 in
    let step3 := \ (chosen-b0 : H) (chosen-l0 : chosen-b0 = a0) →
      ind-path-end H a0
      (\ b0' l0' →
        (next-b1 : H) → (next-l1 : next-b1 = a0) →
        (next-b2 : H) → (next-l2 : next-b2 = a0) →
        (next-b3 : H) → (next-l3 : next-b3 = a0) →
        goal a0 refl a0 refl a0 refl b0' l0' next-b1 next-l1 next-b2 next-l2 next-b3 next-l3)
      step4 chosen-b0 chosen-l0 in
    let step2 := \ (chosen-a3 : H) (chosen-p3 : a0 = chosen-a3) →
      ind-path H a0
      (\ a3' p3' →
        (next-b0 : H) → (next-l0 : next-b0 = a0) →
        (next-b1 : H) → (next-l1 : next-b1 = a0) →
        (next-b2 : H) → (next-l2 : next-b2 = a0) →
        (next-b3 : H) → (next-l3 : next-b3 = a3') →
        goal a0 refl a0 refl a3' p3' next-b0 next-l0 next-b1 next-l1 next-b2 next-l2 next-b3 next-l3)
      step3 chosen-a3 chosen-p3 in
    let step1 := \ (chosen-a2 : H) (chosen-p2 : a0 = chosen-a2) →
      ind-path H a0
      (\ a2' p2' →
        (next-a3 : H) → (next-p3 : a2' = next-a3) →
        (next-b0 : H) → (next-l0 : next-b0 = a0) →
        (next-b1 : H) → (next-l1 : next-b1 = a0) →
        (next-b2 : H) → (next-l2 : next-b2 = a2') →
        (next-b3 : H) → (next-l3 : next-b3 = next-a3) →
        goal a0 refl a2' p2' next-a3 next-p3 next-b0 next-l0 next-b1 next-l1 next-b2 next-l2 next-b3 next-l3)
      step2 chosen-a2 chosen-p2 in
    let step0 := ind-path H a0
      (\ a1' p1' →
        (next-a2 : H) → (next-p2 : a1' = next-a2) →
        (next-a3 : H) → (next-p3 : next-a2 = next-a3) →
        (next-b0 : H) → (next-l0 : next-b0 = a0) →
        (next-b1 : H) → (next-l1 : next-b1 = a1') →
        (next-b2 : H) → (next-l2 : next-b2 = next-a2) →
        (next-b3 : H) → (next-l3 : next-b3 = next-a3) →
        goal a1' p1' next-a2 next-p2 next-a3 next-p3 next-b0 next-l0 next-b1 next-l1 next-b2 next-l2 next-b3 next-l3)
      step1 a1 p1 in
    step0 a2 p2 a3 p3 b0 l0 b1 l1 b2 l2 b3 l3

#def path-with-endpoint-comparisons-refl
  ( D : U)
  ( a : D)
  ( b : D)
  ( k : a = b)
  : let identity : a = a := refl in identity = path-with-endpoint-comparisons D a b b a
      (concat D a a b refl k) refl (concat D a a b refl k)
  :=
    let goal :=
      \ (arg-b : D) (arg-k : a = arg-b)
        → let identity : a = a := refl in identity = path-with-endpoint-comparisons D a arg-b arg-b a
            (concat D a a arg-b refl arg-k) refl (concat D a a arg-b refl arg-k) in
    let step0 := ind-path D a
      (\ b' k' →
        goal b' k')
      refl b k in
    step0

#def ap-path-with-endpoint-comparisons-htpy
  ( A : U)
  ( B : U)
  ( C : U)
  ( D : U)
  ( F : A → B)
  ( G : C → D)
  ( f : A → C)
  ( g : B → D)
  ( h : (u : A) → g (F u) = G (f u))
  ( a0 : A)
  ( a1 : A)
  ( p : a0 = a1)
  ( b0 : B)
  ( l : b0 = (F a0))
  ( b1 : B)
  ( r : b1 = (F a1))
  : ap B D b0 b1 g (path-with-endpoint-comparisons B b0 (F a0) (F a1) b1 l (ap A B a0 a1 F p) r) =
    path-with-endpoint-comparisons D (g b0) (G (f a0)) (G (f a1)) (g b1)
      (concat D (g b0) (g (F a0)) (G (f a0)) (ap B D b0 (F a0) g l) (h a0))
      (ap C D (f a0) (f a1) G (ap A C a0 a1 f p))
      (concat D (g b1) (g (F a1)) (G (f a1)) (ap B D b1 (F a1) g r) (h a1))
  :=
    let goal :=
      \ (arg-a1 : A) (arg-p : a0 = arg-a1)
        (arg-b0 : B)
        (arg-l : arg-b0 = (F a0))
        (arg-b1 : B)
        (arg-r : arg-b1 = (F arg-a1))
        → ap B D arg-b0 arg-b1 g (path-with-endpoint-comparisons B arg-b0 (F a0) (F arg-a1) arg-b1 arg-l (ap A B a0 arg-a1 F arg-p) arg-r) =
          path-with-endpoint-comparisons D (g arg-b0) (G (f a0)) (G (f arg-a1)) (g arg-b1)
            (concat D (g arg-b0) (g (F a0)) (G (f a0)) (ap B D arg-b0 (F a0) g arg-l) (h a0))
            (ap C D (f a0) (f arg-a1) G (ap A C a0 arg-a1 f arg-p))
            (concat D (g arg-b1) (g (F arg-a1)) (G (f arg-a1)) (ap B D arg-b1 (F arg-a1) g arg-r) (h arg-a1)) in
    let step2 := \ (chosen-b1 : B) (chosen-r : chosen-b1 = (F a0)) →
      ind-path-end B (F a0)
      (\ b1' r' →
        goal a0 refl (F a0) refl b1' r')
      (path-with-endpoint-comparisons-refl D (g (F a0)) (G (f a0)) (h a0)) chosen-b1 chosen-r in
    let step1 := \ (chosen-b0 : B) (chosen-l : chosen-b0 = (F a0)) →
      ind-path-end B (F a0)
      (\ b0' l' →
        (next-b1 : B) → (next-r : next-b1 = (F a0)) →
        goal a0 refl b0' l' next-b1 next-r)
      step2 chosen-b0 chosen-l in
    let step0 := ind-path A a0
      (\ a1' p' →
        (next-b0 : B) → (next-l : next-b0 = (F a0)) →
        (next-b1 : B) → (next-r : next-b1 = (F a1')) →
        goal a1' p' next-b0 next-l next-b1 next-r)
      step1 a1 p in
    step0 b0 l b1 r

#def factor-endpoint-comparisons
  ( H : U)
  ( a0 : H)
  ( a1 : H)
  ( p : a0 = a1)
  ( b0 : H)
  ( l : b0 = a0)
  ( b1 : H)
  ( r : b1 = a1)
  ( c0 : H)
  ( u : c0 = b0)
  ( c1 : H)
  ( v : c1 = b1)
  : concat H c0 c1 b1
      (path-with-endpoint-comparisons H c0 a0 a1 c1
        (concat H c0 b0 a0 u l) p (concat H c1 b1 a1 v r)) v =
    concat H c0 b0 b1 u (path-with-endpoint-comparisons H b0 a0 a1 b1 l p r)
  :=
    let goal :=
      \ (arg-a1 : H) (arg-p : a0 = arg-a1)
        (arg-b0 : H)
        (arg-l : arg-b0 = a0)
        (arg-b1 : H)
        (arg-r : arg-b1 = arg-a1)
        (arg-c0 : H)
        (arg-u : arg-c0 = arg-b0)
        (arg-c1 : H)
        (arg-v : arg-c1 = arg-b1)
        → concat H arg-c0 arg-c1 arg-b1
            (path-with-endpoint-comparisons H arg-c0 a0 arg-a1 arg-c1
              (concat H arg-c0 arg-b0 a0 arg-u arg-l) arg-p (concat H arg-c1 arg-b1 arg-a1 arg-v arg-r)) arg-v =
          concat H arg-c0 arg-b0 arg-b1 arg-u (path-with-endpoint-comparisons H arg-b0 a0 arg-a1 arg-b1 arg-l arg-p arg-r) in
    let step4 := \ (chosen-c1 : H) (chosen-v : chosen-c1 = a0) →
      ind-path-end H a0
      (\ c1' v' →
        goal a0 refl a0 refl a0 refl a0 refl c1' v')
      refl chosen-c1 chosen-v in
    let step3 := \ (chosen-c0 : H) (chosen-u : chosen-c0 = a0) →
      ind-path-end H a0
      (\ c0' u' →
        (next-c1 : H) → (next-v : next-c1 = a0) →
        goal a0 refl a0 refl a0 refl c0' u' next-c1 next-v)
      step4 chosen-c0 chosen-u in
    let step2 := \ (chosen-b1 : H) (chosen-r : chosen-b1 = a0) →
      ind-path-end H a0
      (\ b1' r' →
        (next-c0 : H) → (next-u : next-c0 = a0) →
        (next-c1 : H) → (next-v : next-c1 = b1') →
        goal a0 refl a0 refl b1' r' next-c0 next-u next-c1 next-v)
      step3 chosen-b1 chosen-r in
    let step1 := \ (chosen-b0 : H) (chosen-l : chosen-b0 = a0) →
      ind-path-end H a0
      (\ b0' l' →
        (next-b1 : H) → (next-r : next-b1 = a0) →
        (next-c0 : H) → (next-u : next-c0 = b0') →
        (next-c1 : H) → (next-v : next-c1 = next-b1) →
        goal a0 refl b0' l' next-b1 next-r next-c0 next-u next-c1 next-v)
      step2 chosen-b0 chosen-l in
    let step0 := ind-path H a0
      (\ a1' p' →
        (next-b0 : H) → (next-l : next-b0 = a0) →
        (next-b1 : H) → (next-r : next-b1 = a1') →
        (next-c0 : H) → (next-u : next-c0 = next-b0) →
        (next-c1 : H) → (next-v : next-c1 = next-b1) →
        goal a1' p' next-b0 next-l next-b1 next-r next-c0 next-u next-c1 next-v)
      step1 a1 p in
    step0 b0 l b1 r c0 u c1 v

#section pullback-restriction-naturality

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variables k x z y t : A
#variable top : hom A k x
#variable left : hom A k z
#variable right : hom A x y
#variable bottom : hom A z y
#variable commutes : comp-is-segal A seg-A k x y top right =
  comp-is-segal A seg-A k z y left bottom
#variable h : hom A t k

#def restrict-hom-to-pullback-cone-natural
  uses (extext A B seg-A seg-B F k x z y t top left right bottom commutes h)
  : let target-top := ap-hom A B F k x top in
    let target-left := ap-hom A B F k z left in
    let target-right := ap-hom A B F x y right in
    let target-bottom := ap-hom A B F z y bottom in
    let target-square := ap-hom-square-path A B seg-A seg-B F k x z y top left right bottom commutes in
    let target-cone := restrict-hom-to-pullback-cone extext B seg-B (F k) (F x) (F z) (F y)
      target-top target-left target-right target-bottom target-square (F t) (ap-hom A B F t k h) in
    let image-cone := ap-pullback-hom-cones A B seg-A seg-B F x z y right bottom t
      (restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom commutes t h) in
    homotopy-pullback-path-with-leg-paths
      (hom B (F t) (F x)) (hom B (F t) (F z)) (hom B (F t) (F y))
      (\ a → comp-is-segal B seg-B (F t) (F x) (F y) a target-right)
      (\ b → comp-is-segal B seg-B (F t) (F z) (F y) b target-bottom)
      (first (second target-cone)) (first target-cone) (second (second target-cone))
      (first (second image-cone)) (first image-cone)
      (ap-hom-pullback-cone-composition A B seg-A seg-B F t k x h top)
      (ap-hom-pullback-cone-composition A B seg-A seg-B F t k z h left)
      (second (second image-cone))
  :=
    let M := hom A t y in
    let H := hom B (F t) (F y) in
    let image-path-end := ap-hom A B F t y in
    let target-h := ap-hom A B F t k h in
    let target-top := ap-hom A B F k x top in
    let target-left := ap-hom A B F k z left in
    let target-right := ap-hom A B F x y right in
    let target-bottom := ap-hom A B F z y bottom in
    let top-composite := comp-is-segal A seg-A t k x h top in
    let left-composite := comp-is-segal A seg-A t k z h left in
    let top-right := comp-is-segal A seg-A k x y top right in
    let left-bottom := comp-is-segal A seg-A k z y left bottom in
    let target-top-right := comp-is-segal B seg-B (F k) (F x) (F y) target-top target-right in
    let target-left-bottom := comp-is-segal B seg-B (F k) (F z) (F y) target-left target-bottom in
    let target-first := comp-is-segal B seg-B (F t) (F k) (F x) target-h target-top in
    let target-second := comp-is-segal B seg-B (F t) (F k) (F z) target-h target-left in
    let image-first := ap-hom A B F t x top-composite in
    let image-second := ap-hom A B F t z left-composite in
    let left-leg-compare := ap-hom-pullback-cone-composition A B seg-A seg-B F t k x h top in
    let right-leg-compare := ap-hom-pullback-cone-composition A B seg-A seg-B F t k z h left in
    let image-top-post := \ (u : hom B (F t) (F x)) →
      comp-is-segal B seg-B (F t) (F x) (F y) u target-right in
    let image-left-post := \ (v : hom B (F t) (F z)) →
      comp-is-segal B seg-B (F t) (F z) (F y) v target-bottom in
    let source-pre := \ (a : hom A k y) → comp-is-segal A seg-A t k y h a in
    let target-pre := \ (b : hom B (F k) (F y)) → comp-is-segal B seg-B (F t) (F k) (F y) target-h b in
    let pre-compare := \ (a : hom A k y) →
      ap-hom-pullback-cone-composition A B seg-A seg-B F t k y h a in
    let source0 := comp-is-segal A seg-A t x y top-composite right in
    let source1 := source-pre top-right in
    let source2 := source-pre left-bottom in
    let source3 := comp-is-segal A seg-A t z y left-composite bottom in
    let image0 := image-path-end source0 in
    let image1 := image-path-end source1 in
    let image2 := image-path-end source2 in
    let image3 := image-path-end source3 in
    let base0 := image-top-post image-first in
    let base3 := image-left-post image-second in
    let target0 := image-top-post target-first in
    let target1 := target-pre target-top-right in
    let target2 := target-pre target-left-bottom in
    let target3 := image-left-post target-second in
    let base-compare0 := ap-hom-pullback-cone-composition A B seg-A seg-B F t x y top-composite right in
    let base-compare3 := ap-hom-pullback-cone-composition A B seg-A seg-B F t z y left-composite bottom in
    let post-first := ap (hom B (F t) (F x)) H target-first image-first image-top-post left-leg-compare in
    let post-second := ap (hom B (F t) (F z)) H target-second image-second image-left-post right-leg-compare in
    let side-compare0 := concat H target0 base0 image0 post-first base-compare0 in
    let side-compare3 := concat H target3 base3 image3 post-second base-compare3 in
    let top-right-compare := ap-hom-pullback-cone-composition A B seg-A seg-B F k x y top right in
    let left-bottom-compare := ap-hom-pullback-cone-composition A B seg-A seg-B F k z y left bottom in
    let side-compare1 := concat H target1 (target-pre (ap-hom A B F k y top-right)) image1
      (ap (hom B (F k) (F y)) H target-top-right (ap-hom A B F k y top-right) target-pre top-right-compare)
      (pre-compare top-right) in
    let side-compare2 := concat H target2 (target-pre (ap-hom A B F k y left-bottom)) image2
      (ap (hom B (F k) (F y)) H target-left-bottom (ap-hom A B F k y left-bottom) target-pre left-bottom-compare)
      (pre-compare left-bottom) in
    let source-left-assoc := associative-is-segal extext A seg-A t k x y h top right in
    let source-right-assoc := associative-is-segal extext A seg-A t k z y h left bottom in
    let source-pre-path := ap (hom A k y) M top-right left-bottom source-pre commutes in
    let source-restriction := triple-concat M source0 source1 source2 source3 source-left-assoc
      source-pre-path (rev M source3 source2 source-right-assoc) in
    let target-left-assoc := associative-is-segal extext B seg-B (F t) (F k) (F x) (F y)
      target-h target-top target-right in
    let target-right-assoc := associative-is-segal extext B seg-B (F t) (F k) (F z) (F y)
      target-h target-left target-bottom in
    let target-square := ap-hom-square-path A B seg-A seg-B F k x z y top left right bottom commutes in
    let target-pre-path := ap (hom B (F k) (F y)) H target-top-right target-left-bottom target-pre target-square in
    let target-restriction := triple-concat H target0 target1 target2 target3 target-left-assoc
      target-pre-path (rev H target3 target2 target-right-assoc) in
    let image-left-assoc := ap M H source0 source1 image-path-end source-left-assoc in
    let image-pre-path := ap M H source1 source2 image-path-end source-pre-path in
    let image-right-assoc := ap M H source3 source2 image-path-end source-right-assoc in
    let image-reverse-assoc := ap M H source2 source3 image-path-end (rev M source3 source2 source-right-assoc) in
    let normalized-left := path-with-endpoint-comparisons H target0 image0 image1 target1
      side-compare0 image-left-assoc side-compare1 in
    let normalized-middle := path-with-endpoint-comparisons H target1 image1 image2 target2
      side-compare1 image-pre-path side-compare2 in
    let normalize-right := \ (q : image2 = image3) →
      path-with-endpoint-comparisons H target2 image2 image3 target3 side-compare2 q side-compare3 in
    let normalized-right := normalize-right image-reverse-assoc in
    let left-equality : target-left-assoc = normalized-left :=
      segal-associator-naturality extext A B seg-A seg-B F t k x y h top right in
    let middle-equality : target-pre-path = normalized-middle :=
      ap-path-with-endpoint-comparisons-htpy
        (hom A k y) (hom B (F k) (F y)) M H (ap-hom A B F k y) image-path-end
        source-pre target-pre pre-compare top-right left-bottom commutes
        target-top-right top-right-compare target-left-bottom left-bottom-compare in
    let normalized-forward := path-with-endpoint-comparisons H target3 image3 image2 target2
      side-compare3 image-right-assoc side-compare2 in
    let reverse-image := rev H image3 image2 image-right-assoc in
    let right-equality : rev H target3 target2 target-right-assoc = normalized-right :=
      triple-concat (target2 = target3)
        (rev H target3 target2 target-right-assoc) (rev H target3 target2 normalized-forward)
        (normalize-right reverse-image) normalized-right
        (ap (target3 = target2) (target2 = target3) target-right-assoc normalized-forward
          (rev H target3 target2) (segal-associator-naturality extext A B seg-A seg-B F t k z y h left bottom))
        (reverse-path-with-endpoint-comparisons H image3 image2 image-right-assoc
          target3 side-compare3 target2 side-compare2)
        (ap (image2 = image3) (target2 = target3) reverse-image image-reverse-assoc normalize-right
          (rev (image2 = image3) image-reverse-assoc reverse-image
            (ap-rev M H source3 source2 image-path-end source-right-assoc))) in
    let normalized-target := triple-concat H target0 target1 target2 target3
      normalized-left normalized-middle normalized-right in
    let target-normalized : target-restriction = normalized-target :=
      triple-concat (target0 = target3) target-restriction
        (triple-concat H target0 target1 target2 target3
          normalized-left target-pre-path (rev H target3 target2 target-right-assoc))
        (triple-concat H target0 target1 target2 target3
          normalized-left normalized-middle (rev H target3 target2 target-right-assoc))
        normalized-target
        (triple-concat-eq-first H target0 target1 target2 target3 target-left-assoc normalized-left
          target-pre-path (rev H target3 target2 target-right-assoc) left-equality)
        (triple-concat-eq-second H target0 target1 target2 target3 normalized-left
          target-pre-path normalized-middle (rev H target3 target2 target-right-assoc) middle-equality)
        (ap (target2 = target3) (target0 = target3) (rev H target3 target2 target-right-assoc) normalized-right
          (triple-concat H target0 target1 target2 target3 normalized-left normalized-middle) right-equality) in
    let image-triple := triple-concat H image0 image1 image2 image3
      image-left-assoc image-pre-path image-reverse-assoc in
    let image-restriction := ap M H source0 source3 image-path-end source-restriction in
    let compare-restriction := \ (q : image0 = image3) →
      path-with-endpoint-comparisons H target0 image0 image3 target3 side-compare0 q side-compare3 in
    let target-comparison : target-restriction = compare-restriction image-restriction :=
      triple-concat (target0 = target3) target-restriction normalized-target
        (compare-restriction image-triple) (compare-restriction image-restriction)
        target-normalized
        (concat-three-paths-with-endpoint-comparisons H
          image0 image1 image-left-assoc image2 image-pre-path image3 image-reverse-assoc
          target0 side-compare0 target1 side-compare1 target2 side-compare2 target3 side-compare3)
        (ap (image0 = image3) (target0 = target3) image-triple image-restriction compare-restriction
          (rev (image0 = image3) image-restriction image-triple
            (ap-triple-concat M H source0 source1 source2 source3 image-path-end
              source-left-assoc source-pre-path (rev M source3 source2 source-right-assoc)))) in
    let image-cone-path := path-with-endpoint-comparisons H base0 image0 image3 base3
      base-compare0 image-restriction base-compare3 in
    let compatible : concat H target0 target3 base3 target-restriction post-second =
      concat H target0 base0 base3 post-first image-cone-path :=
      concat (target0 = base3)
        (concat H target0 target3 base3 target-restriction post-second)
        (concat H target0 target3 base3 (compare-restriction image-restriction) post-second)
        (concat H target0 base0 base3 post-first image-cone-path)
        (ap (target0 = target3) (target0 = base3) target-restriction (compare-restriction image-restriction)
          (\ q → concat H target0 target3 base3 q post-second) target-comparison)
        (factor-endpoint-comparisons H image0 image3 image-restriction
          base0 base-compare0 base3 base-compare3 target0 post-first target3 post-second) in
    construct-homotopy-pullback-path-with-leg-paths
      (hom B (F t) (F x)) (hom B (F t) (F z)) H image-top-post image-left-post
      target-first target-second target-restriction image-first image-second
      left-leg-compare right-leg-compare image-cone-path compatible

#end pullback-restriction-naturality

```
