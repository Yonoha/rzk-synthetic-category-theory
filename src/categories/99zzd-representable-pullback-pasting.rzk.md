# Horizontal pasting of representable pullback squares

Pasting the two specified square paths uses the chosen Segal
associators. The comparison with the composite representable
restriction comes from the pentagon and naturality of those
associators in the square paths. This is the horizontal pasting
law of Cnossen, Exercise 1.7.17 and Lemma 1.3.15, used in
Theorem 4.2.2.

```rzk
#lang rzk-1

#def paste-two-path-squares
  ( H : U)
  ( a b c d e f : H)
  ( p : a = b)
  ( q : b = c)
  ( r : d = e)
  ( s : e = f)
  ( u : a = d)
  ( v : b = e)
  ( w : c = f)
  ( first-square : concat H a b e p v = concat H a d e u r)
  ( second-square : concat H b c f q w = concat H b e f v s)
  : concat H a c f (concat H a b c p q) w = concat H a d f u (concat H d e f r s)
  :=
    let left := concat H a c f (concat H a b c p q) w in
    let first-normal := concat H a b f p (concat H b c f q w) in
    let second-normal := concat H a b f p (concat H b e f v s) in
    let third-normal := concat H a e f (concat H a b e p v) s in
    let fourth-normal := concat H a e f (concat H a d e u r) s in
    let right := concat H a d f u (concat H d e f r s) in
    quintuple-concat (a = f) left first-normal second-normal third-normal fourth-normal right
      (associative-concat H a b c f p q w)
      (concat-eq-right H a b f p (concat H b c f q w) (concat H b e f v s) second-square)
      (rev-associative-concat H a b e f p v s)
      (concat-eq-left H a e f (concat H a b e p v) (concat H a d e u r) first-square s)
      (associative-concat H a d e f u r s)

#def rotate-left-pentagon-paths
  ( H : U)
  ( a b c d e : H)
  ( p : a = b)
  ( q : b = d)
  ( r : a = c)
  ( s : c = e)
  ( t : e = d)
  ( pentagon : concat H a b d p q = triple-concat H a c e d r s t)
  : concat H b c e (concat H b a c (rev H a b p) r) s =
      concat H b d e q (rev H e d t)
  :=
    let goal := \ (b' e' : H) (p' : a = b') (t' : e' = d) (q' : b' = d) (s' : c = e') →
      (concat H a b' d p' q' = triple-concat H a c e' d r s' t') →
      concat H b' c e' (concat H b' a c (rev H a b' p') r) s' =
        concat H b' d e' q' (rev H e' d t') in
    let base : (q' : a = d) → (s' : c = d) → goal a d refl refl q' s' :=
      \ q' s' h →
        triple-concat (a = d)
          (concat H a c d (concat H a a c refl r) s')
          (concat H a c d r s') (concat H a a d refl q') q'
          (concat-eq-left H a c d (concat H a a c refl r) r (left-unit-concat H a c r) s')
          (rev (a = d) (concat H a a d refl q') (concat H a c d r s') h)
          (left-unit-concat H a d q') in
    let vary-t := \ (e' : H) (t' : e' = d) →
      ind-path-end H d (\ i j → (q' : a = d) → (s' : c = i) → goal a i refl j q' s')
        base e' t' in
    ind-path H a (\ i j → (e' : H) → (t' : e' = d) → (q' : i = d) → (s' : c = e') →
      goal i e' j t' q' s') vary-t b p e t q s pentagon

#def rotate-right-pentagon-paths
  ( H : U)
  ( a b c d e : H)
  ( p : a = b)
  ( q : b = c)
  ( r : c = d)
  ( s : a = e)
  ( t : e = d)
  ( pentagon : concat H a e d s t = triple-concat H a b c d p q r)
  : concat H b a e (rev H a b p) s = triple-concat H b c d e q r (rev H e d t)
  :=
    let goal := \ (b' e' : H) (p' : a = b') (t' : e' = d) (q' : b' = c) (s' : a = e') →
      (concat H a e' d s' t' = triple-concat H a b' c d p' q' r) →
      concat H b' a e' (rev H a b' p') s' = triple-concat H b' c d e' q' r (rev H e' d t') in
    let base : (q' : a = c) → (s' : a = d) → goal a d refl refl q' s' :=
      \ q' s' h →
        triple-concat (a = d) (concat H a a d refl s') s'
          (concat H a a d refl (concat H a c d q' r)) (concat H a c d q' r)
          (left-unit-concat H a d s') h (left-unit-concat H a d (concat H a c d q' r)) in
    let vary-t := \ (e' : H) (t' : e' = d) →
      ind-path-end H d (\ i j → (q' : a = c) → (s' : a = i) → goal a i refl j q' s')
        base e' t' in
    ind-path H a (\ i j → (e' : H) → (t' : e' = d) → (q' : i = c) → (s' : a = e') →
      goal i e' j t' q' s') vary-t b p e t q s pentagon

#def naturality-of-homotopy-with-specified-path-actions
  ( E H : U)
  ( f g : E → H)
  ( K : (v : E) → f v = g v)
  ( a b : E)
  ( p : a = b)
  ( r : f a = f b)
  ( s : g a = g b)
  ( r-eq : r = ap E H a b f p)
  ( s-eq : ap E H a b g p = s)
  : concat H (f a) (f b) (g b) r (K b) =
      concat H (f a) (g a) (g b) (K a) s
  :=
    triple-concat (f a = g b)
      (concat H (f a) (f b) (g b) r (K b))
      (concat H (f a) (f b) (g b) (ap E H a b f p) (K b))
      (concat H (f a) (g a) (g b) (K a) (ap E H a b g p))
      (concat H (f a) (g a) (g b) (K a) s)
      (concat-eq-left H (f a) (f b) (g b) r (ap E H a b f p) r-eq (K b))
      (nat-htpy E H f g K a b p)
      (concat-eq-right H (f a) (g a) (g b) (K a) (ap E H a b g p) s s-eq)

#def equal-quintuple-paths-from-commuting-squares
  ( H : U)
  ( a b c d e f b' c' d' e' : H)
  ( p1 : a = b)
  ( p2 : b = c)
  ( p3 : c = d)
  ( p4 : d = e)
  ( p5 : e = f)
  ( q1 : a = b')
  ( q2 : b' = c')
  ( q3 : c' = d')
  ( q4 : d' = e')
  ( q5 : e' = f)
  ( v1 : b = b')
  ( v2 : c = c')
  ( v3 : d = d')
  ( v4 : e = e')
  ( h1 : concat H a b b' p1 v1 = q1)
  ( h2 : concat H b c c' p2 v2 = concat H b b' c' v1 q2)
  ( h3 : concat H c d d' p3 v3 = concat H c c' d' v2 q3)
  ( h4 : concat H d e e' p4 v4 = concat H d d' e' v3 q4)
  ( h5 : p5 = concat H e e' f v4 q5)
  : quintuple-concat H a b c d e f p1 p2 p3 p4 p5 =
      quintuple-concat H a b' c' d' e' f q1 q2 q3 q4 q5
  :=
    let last-two := paste-two-path-squares H d e f d' e' f p4 p5 q4 q5 v3 v4 refl h4 h5 in
    let last-three := paste-two-path-squares H c d f c' d' f
      p3 (concat H d e f p4 p5) q3 (concat H d' e' f q4 q5) v2 v3 refl h3 last-two in
    let last-four := paste-two-path-squares H b c f b' c' f
      p2 (triple-concat H c d e f p3 p4 p5) q2 (triple-concat H c' d' e' f q3 q4 q5)
      v1 v2 refl h2 last-three in
    let all-five := paste-two-path-squares H a b f a b' f
      p1 (quadruple-concat H b c d e f p2 p3 p4 p5)
      q1 (quadruple-concat H b' c' d' e' f q2 q3 q4 q5) refl v1 refl
      (concat (a = b') (concat H a b b' p1 v1) q1 (concat H a a b' refl q1) h1
        (rev (a = b') (concat H a a b' refl q1) q1 (left-unit-concat H a b' q1)))
      last-four in
    concat (a = f) (quintuple-concat H a b c d e f p1 p2 p3 p4 p5)
      (concat H a a f refl (quintuple-concat H a b' c' d' e' f q1 q2 q3 q4 q5))
      (quintuple-concat H a b' c' d' e' f q1 q2 q3 q4 q5)
      all-five (left-unit-concat H a f (quintuple-concat H a b' c' d' e' f q1 q2 q3 q4 q5))

#def ap-quintuple-concat
  ( H K : U)
  ( a b c d e f : H)
  ( F : H → K)
  ( p : a = b)
  ( q : b = c)
  ( r : c = d)
  ( s : d = e)
  ( t : e = f)
  : ap H K a f F (quintuple-concat H a b c d e f p q r s t) =
      quintuple-concat K (F a) (F b) (F c) (F d) (F e) (F f)
        (ap H K a b F p) (ap H K b c F q) (ap H K c d F r) (ap H K d e F s) (ap H K e f F t)
  :=
    let tail := triple-concat H c d e f r s t in
    let ap-tail := ap H K c f F tail in
    let image-tail := triple-concat K (F c) (F d) (F e) (F f)
      (ap H K c d F r) (ap H K d e F s) (ap H K e f F t) in
    let glue := triple-concat K (F a) (F b) (F c) (F f) (ap H K a b F p) (ap H K b c F q) in
    concat (F a = F f) (ap H K a f F (quintuple-concat H a b c d e f p q r s t))
      (glue ap-tail) (glue image-tail)
      (ap-triple-concat H K a b c f F p q tail)
      (ap (F c = F f) (F a = F f) ap-tail image-tail glue (ap-triple-concat H K c d e f F r s t))

#def reassociate-triple-with-tail
  ( H : U)
  ( a b c d e : H)
  ( p : a = b)
  ( q : b = c)
  ( r : c = d)
  ( s : d = e)
  : concat H a d e (triple-concat H a b c d p q r) s = quadruple-concat H a b c d e p q r s
  :=
    let rs := concat H c d e r s in
    let qr := concat H b c d q r in
    let move := \ (tail : b = e) → concat H a b e p tail in
    concat (a = e)
      (concat H a d e (triple-concat H a b c d p q r) s)
      (move (concat H b d e qr s))
      (move (concat H b c e q rs))
      (associative-concat H a b d e p qr s)
      (ap (b = e) (a = e) (concat H b d e qr s) (concat H b c e q rs) move
        (associative-concat H b c d e q r s))

#def reassociate-pasted-restriction-path
  ( H : U)
  ( a b c d e f g h : H)
  ( p1 : a = b)
  ( p2 : b = c)
  ( p3 : c = d)
  ( p4 : d = e)
  ( p5 : e = f)
  ( p6 : f = g)
  ( p7 : g = h)
  : concat H a g h
      (concat H a d g (triple-concat H a b c d p1 p2 p3) (triple-concat H d e f g p4 p5 p6)) p7
    = quintuple-concat H a b c e f h p1 p2 (concat H c d e p3 p4) p5 (concat H f g h p6 p7)
  :=
    let last := concat H f g h p6 p7 in
    let suffix := triple-concat H d e f h p4 p5 last in
    let old-suffix := concat H d g h (triple-concat H d e f g p4 p5 p6) p7 in
    let prefix := triple-concat H a b c d p1 p2 p3 in
    let second-triple := triple-concat H d e f g p4 p5 p6 in
    let extend-prefix := concat H a d h prefix in
    let extend-pair := triple-concat H a b c h p1 p2 in
    let final-two := concat H e f h p5 last in
    quadruple-concat (a = h) (concat H a g h (concat H a d g prefix second-triple) p7)
      (extend-prefix old-suffix) (extend-prefix suffix)
      (extend-pair (concat H c d h p3 suffix))
      (extend-pair (concat H c e h (concat H c d e p3 p4) final-two))
      (associative-concat H a d g h prefix second-triple p7)
      (ap (d = h) (a = h) old-suffix suffix extend-prefix
        (reassociate-triple-with-tail H d e f g h p4 p5 p6 p7))
      (reassociate-triple-with-tail H a b c d h p1 p2 p3 suffix)
      (ap (c = h) (a = h) (concat H c d h p3 suffix)
        (concat H c e h (concat H c d e p3 p4) final-two) extend-pair
        (rev-associative-concat H c d e h p3 p4 final-two))

#def reassociate-outer-restriction-path
  ( H : U)
  ( a b c d e f g h j : H)
  ( p1 : a = b)
  ( p2 : b = c)
  ( p3 : c = d)
  ( p4 : d = e)
  ( p5 : e = f)
  ( p6 : f = g)
  ( p7 : g = h)
  ( p8 : h = j)
  : concat H a b j p1 (triple-concat H b c h j p2
      (quintuple-concat H c d e f g h p3 p4 p5 p6 p7) p8)
    = quintuple-concat H a d e f g j (triple-concat H a b c d p1 p2 p3)
      p4 p5 p6 (concat H g h j p7 p8)
  :=
    let end3 := triple-concat H e f g h p5 p6 p7 in
    let new-end3 := quadruple-concat H e f g h j p5 p6 p7 p8 in
    let end5 := triple-concat H c d e h p3 p4 end3 in
    let new-end5 := triple-concat H c d e j p3 p4 new-end3 in
    let extend-start := triple-concat H a b c j p1 p2 in
    let extend-middle := triple-concat H c d e j p3 p4 in
    let front := triple-concat H a b c d p1 p2 p3 in
    let tail := concat H d e j p4 new-end3 in
    triple-concat (a = j)
      (extend-start (concat H c h j end5 p8))
      (extend-start (extend-middle (concat H e h j end3 p8)))
      (extend-start new-end5) (concat H a d j front tail)
      (ap (c = j) (a = j) (concat H c h j end5 p8)
        (extend-middle (concat H e h j end3 p8)) extend-start
        (reassociate-triple-with-tail H c d e h j p3 p4 end3 p8))
      (ap (e = j) (a = j) (concat H e h j end3 p8) new-end3
        (\ u → extend-start (extend-middle u))
        (reassociate-triple-with-tail H e f g h j p5 p6 p7 p8))
      (rev (a = j) (concat H a d j front tail) (extend-start new-end5)
        (reassociate-triple-with-tail H a b c d j p1 p2 p3 tail))

#section representable-pullback-pasting

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables a b c d e w : A
#variable f : hom A a b
#variable g : hom A b c
#variable l : hom A a d
#variable m : hom A b e
#variable r : hom A c w
#variable h : hom A d e
#variable i : hom A e w
#variable p : comp-is-segal A seg-A a b e f m = comp-is-segal A seg-A a d e l h
#variable q : comp-is-segal A seg-A b c w g r = comp-is-segal A seg-A b e w m i

#def horizontal-pasting-square-path
  uses (extext A seg-A a b c d e w f g l m r h i p q)
  : comp-is-segal A seg-A a c w (comp-is-segal A seg-A a b c f g) r =
    comp-is-segal A seg-A a d w l (comp-is-segal A seg-A d e w h i)
  :=
    let W := hom A a w in
    let gr := comp-is-segal A seg-A b c w g r in
    let mi := comp-is-segal A seg-A b e w m i in
    let fm := comp-is-segal A seg-A a b e f m in
    let lh := comp-is-segal A seg-A a d e l h in
    let pre-f := comp-is-segal A seg-A a b w f in
    let post-i := postcomp-is-segal A seg-A e w i a in
    quintuple-concat W
      (spine-left-bracketing A seg-A a b c w f g r) (pre-f gr) (pre-f mi)
      (post-i fm) (post-i lh) (spine-right-bracketing A seg-A a d e w l h i)
      (associative-is-segal extext A seg-A a b c w f g r)
      (ap (hom A b w) W gr mi pre-f q)
      (rev-associative-is-segal extext A seg-A a b e w f m i)
      (ap (hom A a e) W fm lh post-i p)
      (associative-is-segal extext A seg-A a d e w l h i)

#def horizontal-pasting-left-restriction
  uses (extext A seg-A a b d e f l m h p)
  ( t : A)
  ( u : hom A t a)
  : pullback-hom-cones A seg-A b d e m h t
  := restrict-hom-to-pullback-cone extext A seg-A a b d e f l m h p t u

#def horizontal-pasting-composite-restriction
  uses (extext A seg-A a b c d e w f g l m r h i p q)
  ( t : A)
  ( u : hom A t a)
  : pullback-hom-cones A seg-A c d w r (comp-is-segal A seg-A d e w h i) t
  := map-left-to-outer-pasting-cones extext A seg-A b c d e w g m r h i q t (horizontal-pasting-left-restriction t u)

#def horizontal-pasting-outer-restriction
  uses (extext A seg-A a b c d e w f g l m r h i p q)
  ( t : A)
  ( u : hom A t a)
  : pullback-hom-cones A seg-A c d w r (comp-is-segal A seg-A d e w h i) t
  := restrict-hom-to-pullback-cone extext A seg-A a c d w
      (comp-is-segal A seg-A a b c f g) l r (comp-is-segal A seg-A d e w h i)
      horizontal-pasting-square-path t u

#def horizontal-pasting-restriction-path
  uses (extext A seg-A a b c d e w f g l m r h i p q)
  ( t : A)
  ( u : hom A t a)
  : let C := hom A t c in
    let W := hom A t w in
    let (lower , (upper0 , path0)) := (horizontal-pasting-composite-restriction t u) in
    let (_ , (upper1 , path1)) := (horizontal-pasting-outer-restriction t u) in
    let post-r := postcomp-is-segal A seg-A c w r t in
    let post-hi := postcomp-is-segal A seg-A d w (comp-is-segal A seg-A d e w h i) t in
    path0 = concat W (post-r upper0) (post-r upper1) (post-hi lower)
      (ap C W upper0 upper1 post-r (associative-is-segal extext A seg-A t a b c u f g)) path1
  :=
    let W := hom A t w in
    let C := hom A t c in
    let E := hom A t e in
    let Wb := hom A b w in
    let Wa := hom A a w in
    let Ea := hom A a e in
    let uf := comp-is-segal A seg-A t a b u f in
    let ul := comp-is-segal A seg-A t a d u l in
    let fg := comp-is-segal A seg-A a b c f g in
    let fm := comp-is-segal A seg-A a b e f m in
    let lh := comp-is-segal A seg-A a d e l h in
    let gr := comp-is-segal A seg-A b c w g r in
    let mi := comp-is-segal A seg-A b e w m i in
    let hi := comp-is-segal A seg-A d e w h i in
    let pre-u := comp-is-segal A seg-A t a w u in
    let pre-u-e := comp-is-segal A seg-A t a e u in
    let pre-f := comp-is-segal A seg-A a b w f in
    let pre-uf := comp-is-segal A seg-A t b w uf in
    let post-r := postcomp-is-segal A seg-A c w r t in
    let post-i := postcomp-is-segal A seg-A e w i t in
    let post-i-a := postcomp-is-segal A seg-A e w i a in
    let source := post-r (comp-is-segal A seg-A t b c uf g) in
    let target := comp-is-segal A seg-A t d w ul hi in

    -- The composite of the representable restrictions follows the upper row.
    let a1 := pre-uf gr in
    let a2 := pre-uf mi in
    let a3 := post-i (pre-u-e fm) in
    let a4 := post-i (pre-u-e lh) in
    let mid := comp-is-segal A seg-A t b e uf m in
    let end := comp-is-segal A seg-A t d e ul h in
    let a1-path := associative-is-segal extext A seg-A t b c w uf g r in
    let a2-path := ap Wb W gr mi pre-uf q in
    let reverse-at-uf := rev-associative-is-segal extext A seg-A t b e w uf m i in
    let left-assoc := associative-is-segal extext A seg-A t a b e u f m in
    let left-path := ap Ea E fm lh pre-u-e p in
    let lower-assoc := associative-is-segal extext A seg-A t a d e u l h in
    let reverse-lower := rev-associative-is-segal extext A seg-A t a d e u l h in
    let post-left-assoc := ap E W mid (pre-u-e fm) post-i left-assoc in
    let post-left-path := ap E W (pre-u-e fm) (pre-u-e lh) post-i left-path in
    let post-reverse-lower := ap E W (pre-u-e lh) end post-i reverse-lower in
    let lower-last := associative-is-segal extext A seg-A t d e w ul h i in
    let a3-path := concat W a2 (post-i mid) a3 reverse-at-uf post-left-assoc in
    let a5-path := concat W a4 (post-i end) target post-reverse-lower lower-last in
    let upper-normal := quintuple-concat W source a1 a2 a3 a4 target
      a1-path a2-path a3-path post-left-path a5-path in

    -- Restriction to the outer square, preceded by the comparison on its upper leg.
    let b1 := pre-u (pre-f gr) in
    let b2 := pre-u (pre-f mi) in
    let b3 := pre-u (post-i-a fm) in
    let b4 := pre-u (post-i-a lh) in
    let left-bracket := spine-left-bracketing A seg-A a b c w f g r in
    let right-bracket := spine-right-bracketing A seg-A a d e w l h i in
    let bridge := post-r (comp-is-segal A seg-A t a c u fg) in
    let upper-leg := associative-is-segal extext A seg-A t a b c u f g in
    let bridge-path := ap C W (comp-is-segal A seg-A t b c uf g)
      (comp-is-segal A seg-A t a c u fg) post-r upper-leg in
    let next-path := associative-is-segal extext A seg-A t a c w u fg r in
    let first-paste := associative-is-segal extext A seg-A a b c w f g r in
    let second-paste := ap Wb Wa gr mi pre-f q in
    let third-paste-forward := associative-is-segal extext A seg-A a b e w f m i in
    let third-paste := rev-associative-is-segal extext A seg-A a b e w f m i in
    let fourth-paste := ap Ea Wa fm lh post-i-a p in
    let fifth-paste := associative-is-segal extext A seg-A a d e w l h i in
    let first-image := ap Wa W left-bracket (pre-f gr) pre-u first-paste in
    let b1-path := segal-pentagon-long-path extext A seg-A t a b c w u f g r in
    let b2-path := ap Wa W (pre-f gr) (pre-f mi) pre-u second-paste in
    let b3-path := ap Wa W (pre-f mi) (post-i-a fm) pre-u third-paste in
    let b4-path := ap Wa W (post-i-a fm) (post-i-a lh) pre-u fourth-paste in
    let fifth-image := ap Wa W (post-i-a lh) right-bracket pre-u fifth-paste in
    let tail-forward := associative-is-segal extext A seg-A t a d w u l hi in
    let tail := rev-associative-is-segal extext A seg-A t a d w u l hi in
    let b5-path := concat W b4 (pre-u right-bracket) target fifth-image tail in
    let lower-normal := quintuple-concat W source b1 b2 b3 b4 target
      b1-path b2-path b3-path b4-path b5-path in

    -- The four comparisons between the rows are themselves chosen associators.
    let v1 := associative-is-segal extext A seg-A t a b w u f gr in
    let v2 := associative-is-segal extext A seg-A t a b w u f mi in
    let v3 := associative-is-segal extext A seg-A t a e w u fm i in
    let v4 := associative-is-segal extext A seg-A t a e w u lh i in
    let first-square := segal-associator-pentagon extext A seg-A t a b c w u f g r in
    let second-square := naturality-of-homotopy-with-specified-path-actions Wb W
      pre-uf (\ v → pre-u (pre-f v)) (\ v → associative-is-segal extext A seg-A t a b w u f v)
      gr mi q a2-path b2-path refl (ap-comp Wb Wa W gr mi pre-f pre-u q) in
    let forward-at-uf := associative-is-segal extext A seg-A t b e w uf m i in
    let forward-at-a := ap Wa W (post-i-a fm) (pre-f mi) pre-u third-paste-forward in
    let inverse-at-a := rev W b3 b2 forward-at-a in
    let middle-rotated := rotate-left-pentagon-paths W (post-i mid) a2 a3 b2 b3
      forward-at-uf v2 post-left-assoc v3 forward-at-a
      (segal-associator-pentagon extext A seg-A t a b e w u f m i) in
    let third-square := concat (a2 = b3) (concat W a2 a3 b3 a3-path v3)
      (concat W a2 b2 b3 v2 inverse-at-a) (concat W a2 b2 b3 v2 b3-path)
      middle-rotated
      (concat-eq-right W a2 b2 b3 v2 inverse-at-a b3-path
        (rev (b2 = b3) b3-path inverse-at-a
          (ap-rev Wa W (post-i-a fm) (pre-f mi) pre-u third-paste-forward))) in
    let fourth-square := naturality-of-homotopy-with-specified-path-actions Ea W
      (\ v → post-i (pre-u-e v)) (\ v → pre-u (post-i-a v))
      (\ v → associative-is-segal extext A seg-A t a e w u v i)
      fm lh p post-left-path b4-path
      (rev (a3 = a4) (ap Ea W fm lh (\ v → post-i (pre-u-e v)) p) post-left-path
        (ap-comp Ea E W fm lh pre-u-e post-i p))
      (ap-comp Ea Wa W fm lh post-i-a pre-u p) in
    let inverse-then-post := rev W (post-i end) a4
      (ap E W end (pre-u-e lh) post-i lower-assoc) in
    let lower-pentagon := rotate-right-pentagon-paths W (post-i end) a4 b4 (pre-u right-bracket) target
      (ap E W end (pre-u-e lh) post-i lower-assoc) v4 fifth-image lower-last tail-forward
      (segal-associator-pentagon extext A seg-A t a d e w u l h i) in
    let fifth-square := concat (a4 = target) a5-path (concat W a4 (post-i end) target inverse-then-post lower-last)
      (concat W a4 b4 target v4 b5-path)
      (concat-eq-left W a4 (post-i end) target post-reverse-lower inverse-then-post
        (ap-rev E W end (pre-u-e lh) post-i lower-assoc) lower-last)
      lower-pentagon in
    let rows-equal : upper-normal = lower-normal := equal-quintuple-paths-from-commuting-squares
      W source a1 a2 a3 a4 target b1 b2 b3 b4
      a1-path a2-path a3-path post-left-path a5-path b1-path b2-path b3-path b4-path b5-path
      v1 v2 v3 v4 first-square second-square third-square fourth-square fifth-square in

    -- Expand the two actual restriction paths, applying functoriality of ap before reassociating.
    let original-left := second (second (horizontal-pasting-left-restriction t u)) in
    let right-at-uf := right-pasting-restriction-path extext A seg-A b c e w g m r i q t uf in
    let lift-left := \ (k : post-i mid = post-i end) →
      concat W source (post-i end) target
        (concat W source (post-i mid) (post-i end) right-at-uf k) lower-last in
    let expanded-left := lift-left (triple-concat W (post-i mid) a3 a4 (post-i end)
      post-left-assoc post-left-path post-reverse-lower) in
    let left-from-ap := ap (post-i mid = post-i end) (source = target)
      (ap E W mid end post-i original-left)
      (triple-concat W (post-i mid) a3 a4 (post-i end) post-left-assoc post-left-path post-reverse-lower)
      lift-left
      (ap-triple-concat E W mid (pre-u-e fm) (pre-u-e lh) end post-i left-assoc left-path reverse-lower) in
    let left-as-row := reassociate-pasted-restriction-path W source a1 a2 (post-i mid) a3 a4 (post-i end) target
      a1-path a2-path reverse-at-uf post-left-assoc post-left-path post-reverse-lower lower-last in
    let original-right := second (second (horizontal-pasting-outer-restriction t u)) in
    let lift-outer := \ (k : pre-u left-bracket = pre-u right-bracket) →
      concat W source bridge target bridge-path
        (triple-concat W bridge (pre-u left-bracket) (pre-u right-bracket) target next-path k tail) in
    let expanded-middle := quintuple-concat W (pre-u left-bracket) b1 b2 b3 b4 (pre-u right-bracket)
      first-image b2-path b3-path b4-path fifth-image in
    let right-from-ap := ap (pre-u left-bracket = pre-u right-bracket) (source = target)
      (ap Wa W left-bracket right-bracket pre-u horizontal-pasting-square-path) expanded-middle lift-outer
      (ap-quintuple-concat Wa W left-bracket (pre-f gr) (pre-f mi) (post-i-a fm) (post-i-a lh) right-bracket
        pre-u first-paste second-paste third-paste fourth-paste fifth-paste) in
    let right-as-row := reassociate-outer-restriction-path W source bridge (pre-u left-bracket) b1 b2 b3 b4
      (pre-u right-bracket) target bridge-path next-path first-image b2-path b3-path b4-path fifth-image tail in
    quintuple-concat (source = target) (second (second (horizontal-pasting-composite-restriction t u)))
      expanded-left upper-normal lower-normal (lift-outer expanded-middle)
      (concat W source bridge target bridge-path original-right)
      left-from-ap left-as-row rows-equal
      (rev (source = target) (lift-outer expanded-middle) lower-normal right-as-row)
      (rev (source = target) (concat W source bridge target bridge-path original-right)
        (lift-outer expanded-middle) right-from-ap)

#def horizontal-pasting-restrictions-with-leg-paths
  uses (extext A seg-A a b c d e w f g l m r h i p q)
  ( t : A)
  ( u : hom A t a)
  : let (lower , (upper0 , path0)) := (horizontal-pasting-composite-restriction t u) in
    let (_ , (upper1 , path1)) := (horizontal-pasting-outer-restriction t u) in
    homotopy-pullback-path-with-leg-paths (hom A t c) (hom A t d) (hom A t w)
      (postcomp-is-segal A seg-A c w r t)
      (postcomp-is-segal A seg-A d w (comp-is-segal A seg-A d e w h i) t)
      upper0 lower path0 upper1 lower
      (associative-is-segal extext A seg-A t a b c u f g) refl path1
  :=
    let (lower , (upper0 , path0)) := (horizontal-pasting-composite-restriction t u) in
    let (_ , (upper1 , path1)) := (horizontal-pasting-outer-restriction t u) in
    construct-homotopy-pullback-path-with-leg-paths (hom A t c) (hom A t d) (hom A t w)
      (postcomp-is-segal A seg-A c w r t)
      (postcomp-is-segal A seg-A d w (comp-is-segal A seg-A d e w h i) t)
      upper0 lower path0 upper1 lower
      (associative-is-segal extext A seg-A t a b c u f g) refl path1
      (horizontal-pasting-restriction-path t u)

#def iff-left-outer-representable-pullbacks
  uses (extext A seg-A a b c d e w f g l m r h i p q)
  ( right-pullback : has-pullback-hom-mapping-property extext A seg-A b c e w g m r i q)
  : let left-property := has-pullback-hom-mapping-property extext A seg-A a b d e f l m h p in
    let outer-property := has-pullback-hom-mapping-property extext A seg-A a c d w
      (comp-is-segal A seg-A a b c f g) l r (comp-is-segal A seg-A d e w h i)
      horizontal-pasting-square-path in
    product (left-property → outer-property) (outer-property → left-property)
  :=
    let hi := comp-is-segal A seg-A d e w h i in
    let fg := comp-is-segal A seg-A a b c f g in
    let origin := \ (t' : A) → hom A t' a in
    let left-cones := pullback-hom-cones A seg-A b d e m h in
    let outer-cones := pullback-hom-cones A seg-A c d w r hi in
    let restrict-left := restrict-hom-to-pullback-cone extext A seg-A a b d e f l m h p in
    let restrict-outer := restrict-hom-to-pullback-cone extext A seg-A a c d w fg l r hi horizontal-pasting-square-path in
    let compare := map-left-to-outer-pasting-cones extext A seg-A b c d e w g m r h i q in
    let compare-equiv := \ (t' : A) →
      is-equiv-map-left-to-outer-pasting-cones extext A seg-A b c d e w g m r h i q t' right-pullback in
    let compare-restrictions := \ (t' : A) (u' : origin t') → first
      (horizontal-pasting-restrictions-with-leg-paths t' u') in
    ( (\ left-pullback t' →
        let composite := comp (origin t') (left-cones t') (outer-cones t') (compare t') (restrict-left t') in
        is-equiv-homotopy (origin t') (outer-cones t') (restrict-outer t') composite
          (\ u' → rev (outer-cones t') (composite u') (restrict-outer t' u') (compare-restrictions t' u'))
          (is-equiv-comp (origin t') (left-cones t') (outer-cones t')
            (restrict-left t') (left-pullback t') (compare t') (compare-equiv t')))
    , (\ outer-pullback t' →
        let composite := comp (origin t') (left-cones t') (outer-cones t') (compare t') (restrict-left t') in
        is-equiv-right-factor (origin t') (left-cones t') (outer-cones t')
          (restrict-left t') (compare t') (compare-equiv t')
          (is-equiv-homotopy (origin t') (outer-cones t') composite (restrict-outer t')
            (compare-restrictions t') (outer-pullback t'))))

#end representable-pullback-pasting
```
