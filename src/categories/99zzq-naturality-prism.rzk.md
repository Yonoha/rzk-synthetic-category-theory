# Pasting the actual naturality squares of a triangular prism

A specified prism has three tetrahedra, according to the position of
its interval coordinate. The two tetrahedra beside an internal
triangle have the same face comparison. The three identities for
the long diagonal identify the outer square with the pasted two
squares, including the comparisons at the initial and final triangle.
See Riehl–Shulman, Propositions 5.9 and 6.6.

```rzk
#lang rzk-1

#def zig-zag-for-comparison-path
  ( W : U)
  ( a b d : W)
  ( p : a = d)
  ( q : b = d)
  ( f : a = b)
  ( h : concat W a b d f q = p)
  : f = zig-zag-concat W a d b p q
  :=
    let fq := concat W a b d f q in
    concat (a = b) f (zig-zag-concat W a d b fq q) (zig-zag-concat W a d b p q)
      (rev (a = b) (zig-zag-concat W a d b fq q) f (retraction-postconcat W a b d q f))
      (ap (a = d) (a = b) fq p (\ k → zig-zag-concat W a d b k q) h)

#def rev-zig-zag-concat
  ( W : U)
  ( a b d : W)
  ( p : a = d)
  ( q : b = d)
  : rev W a b (zig-zag-concat W a d b p q) = zig-zag-concat W b d a q p
  :=
    ind-path-end W d
      (\ a' p' → (b' : W) → (q' : b' = d) →
        rev W a' b' (zig-zag-concat W a' d b' p' q') = zig-zag-concat W b' d a' q' p')
      (\ b' q' → ind-path-end W d
        (\ b'' q'' → rev W d b'' (zig-zag-concat W d d b'' refl q'') =
          zig-zag-concat W b'' d d q'' refl) refl b' q') a p b q

#def zig-zag-for-reverse-comparison-path
  ( W : U)
  ( a b d : W)
  ( p : a = d)
  ( q : b = d)
  ( f : a = b)
  ( h : concat W a b d f q = p)
  : rev W a b f = zig-zag-concat W b d a q p
  :=
    let z := zig-zag-concat W a d b p q in
    concat (b = a) (rev W a b f) (rev W a b z) (zig-zag-concat W b d a q p)
      (ap (a = b) (b = a) f z (rev W a b) (zig-zag-for-comparison-path W a b d p q f h))
      (rev-zig-zag-concat W a b d p q)

#def whisker-zig-zag-with-common-suffix
  ( W H : U)
  ( F : W → H)
  ( a b d : W)
  ( p : a = d)
  ( q : b = d)
  ( e : H)
  ( s : F d = e)
  : ap W H a b F (zig-zag-concat W a d b p q) =
      zig-zag-concat H (F a) e (F b)
        (concat H (F a) (F d) e (ap W H a d F p) s)
        (concat H (F b) (F d) e (ap W H b d F q) s)
  :=
    ind-path H (F d)
      (\ e' s' → ap W H a b F (zig-zag-concat W a d b p q) =
        zig-zag-concat H (F a) e' (F b)
          (concat H (F a) (F d) e' (ap W H a d F p) s')
          (concat H (F b) (F d) e' (ap W H b d F q) s'))
      (ap-zig-zag-concat W H a d b F p q) e s

#def compose-comparisons-to-common-endpoint
  ( W : U)
  ( a b c d : W)
  ( p : a = d)
  ( q : b = d)
  ( r : c = d)
  ( f : a = b)
  ( g : b = c)
  ( hf : f = zig-zag-concat W a d b p q)
  ( hg : g = zig-zag-concat W b d c q r)
  : concat W a b c f g = zig-zag-concat W a d c p r
  :=
    let f' := zig-zag-concat W a d b p q in
    let g' := zig-zag-concat W b d c q r in
    triple-concat (a = c) (concat W a b c f g) (concat W a b c f' g) (concat W a b c f' g')
      (zig-zag-concat W a d c p r)
      (ap (a = b) (a = c) f f' (\ t → concat W a b c t g) hf)
      (ap (b = c) (a = c) g g' (concat W a b c f') hg)
      (concat-zig-zags-through-common-target W a b c d p q r)

#section triangular-prism-pasting

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable P : Δ²×Δ¹ → A

#def prism-start-0 uses (A P) : A := P ((0₂ , 0₂) , 0₂)
#def prism-start-1 uses (A P) : A := P ((1₂ , 0₂) , 0₂)
#def prism-start-2 uses (A P) : A := P ((1₂ , 1₂) , 0₂)
#def prism-end-0 uses (A P) : A := P ((0₂ , 0₂) , 1₂)
#def prism-end-1 uses (A P) : A := P ((1₂ , 0₂) , 1₂)
#def prism-end-2 uses (A P) : A := P ((1₂ , 1₂) , 1₂)

#def prism-start-edge-01 uses (A P) : hom A prism-start-0 prism-start-1 := \ t → P ((t , 0₂) , 0₂)
#def prism-start-edge-12 uses (A P) : hom A prism-start-1 prism-start-2 := \ t → P ((1₂ , t) , 0₂)
#def prism-start-edge-02 uses (A P) : hom A prism-start-0 prism-start-2 := \ t → P ((t , t) , 0₂)
#def prism-end-edge-01 uses (A P) : hom A prism-end-0 prism-end-1 := \ t → P ((t , 0₂) , 1₂)
#def prism-end-edge-12 uses (A P) : hom A prism-end-1 prism-end-2 := \ t → P ((1₂ , t) , 1₂)
#def prism-end-edge-02 uses (A P) : hom A prism-end-0 prism-end-2 := \ t → P ((t , t) , 1₂)
#def prism-transverse-0 uses (A P) : hom A prism-start-0 prism-end-0 := \ t → P ((0₂ , 0₂) , t)
#def prism-transverse-1 uses (A P) : hom A prism-start-1 prism-end-1 := \ t → P ((1₂ , 0₂) , t)
#def prism-transverse-2 uses (A P) : hom A prism-start-2 prism-end-2 := \ t → P ((1₂ , 1₂) , t)

#def prism-tetrahedron-start uses (A P)
  : tetrahedra-on-spine A prism-start-0 prism-start-1 prism-start-2 prism-end-2
    prism-start-edge-01 prism-start-edge-12 prism-transverse-2
  := \ ((t , s) , r) → P ((t , s) , r)

#def prism-tetrahedron-middle uses (A P)
  : tetrahedra-on-spine A prism-start-0 prism-start-1 prism-end-1 prism-end-2
    prism-start-edge-01 prism-transverse-1 prism-end-edge-12
  := \ ((t , s) , r) → P ((t , r) , s)

#def prism-tetrahedron-end uses (A P)
  : tetrahedra-on-spine A prism-start-0 prism-end-0 prism-end-1 prism-end-2
    prism-transverse-0 prism-end-edge-01 prism-end-edge-12
  := \ ((t , s) , r) → P ((s , r) , t)

#def prism-square-path-01 uses (A seg-A P)
  : comp-is-segal A seg-A prism-start-0 prism-end-0 prism-end-1 prism-transverse-0 prism-end-edge-01 =
      comp-is-segal A seg-A prism-start-0 prism-start-1 prism-end-1 prism-start-edge-01 prism-transverse-1
  := comp-eq-square-is-segal A seg-A (\ (s , t) → P ((s , 0₂) , t))

#def prism-square-path-12 uses (A seg-A P)
  : comp-is-segal A seg-A prism-start-1 prism-end-1 prism-end-2 prism-transverse-1 prism-end-edge-12 =
      comp-is-segal A seg-A prism-start-1 prism-start-2 prism-end-2 prism-start-edge-12 prism-transverse-2
  := comp-eq-square-is-segal A seg-A (\ (s , t) → P ((1₂ , s) , t))

#def prism-square-path-02 uses (A seg-A P)
  : comp-is-segal A seg-A prism-start-0 prism-end-0 prism-end-2 prism-transverse-0 prism-end-edge-02 =
      comp-is-segal A seg-A prism-start-0 prism-start-2 prism-end-2 prism-start-edge-02 prism-transverse-2
  := comp-eq-square-is-segal A seg-A (\ (s , t) → P ((s , s) , t))

#def prism-start-triangle-path uses (A seg-A P)
  : comp-is-segal A seg-A prism-start-0 prism-start-1 prism-start-2 prism-start-edge-01 prism-start-edge-12 =
      prism-start-edge-02
  := uniqueness-comp-is-segal A seg-A prism-start-0 prism-start-1 prism-start-2
      prism-start-edge-01 prism-start-edge-12 prism-start-edge-02 (\ (t , s) → P ((t , s) , 0₂))

#def prism-end-triangle-path uses (A seg-A P)
  : comp-is-segal A seg-A prism-end-0 prism-end-1 prism-end-2 prism-end-edge-01 prism-end-edge-12 =
      prism-end-edge-02
  := uniqueness-comp-is-segal A seg-A prism-end-0 prism-end-1 prism-end-2
      prism-end-edge-01 prism-end-edge-12 prism-end-edge-02 (\ (t , s) → P ((t , s) , 1₂))

#def prism-pasting-path-with-face-paths uses (extext A seg-A P)
  ( start-path : comp-is-segal A seg-A prism-start-0 prism-start-1 prism-start-2
      prism-start-edge-01 prism-start-edge-12 = prism-start-edge-02)
  ( end-path : comp-is-segal A seg-A prism-end-0 prism-end-1 prism-end-2
      prism-end-edge-01 prism-end-edge-12 = prism-end-edge-02)
  ( path-01 : comp-is-segal A seg-A prism-start-0 prism-end-0 prism-end-1
      prism-transverse-0 prism-end-edge-01 =
    comp-is-segal A seg-A prism-start-0 prism-start-1 prism-end-1 prism-start-edge-01 prism-transverse-1)
  ( path-12 : comp-is-segal A seg-A prism-start-1 prism-end-1 prism-end-2
      prism-transverse-1 prism-end-edge-12 =
    comp-is-segal A seg-A prism-start-1 prism-start-2 prism-end-2 prism-start-edge-12 prism-transverse-2)
  : comp-is-segal A seg-A prism-start-0 prism-end-0 prism-end-2 prism-transverse-0 prism-end-edge-02 =
      comp-is-segal A seg-A prism-start-0 prism-start-2 prism-end-2 prism-start-edge-02 prism-transverse-2
  :=
    let a := prism-start-0 in
    let b := prism-start-1 in
    let c := prism-start-2 in
    let d := prism-end-0 in
    let e := prism-end-1 in
    let f := prism-end-2 in
    let u := prism-start-edge-01 in
    let v := prism-start-edge-12 in
    let u' := prism-end-edge-01 in
    let v' := prism-end-edge-12 in
    let l := prism-transverse-0 in
    let m := prism-transverse-1 in
    let r := prism-transverse-2 in
    let W := hom A a f in
    let end-composite := comp-is-segal A seg-A d e f u' v' in
    let start-composite := comp-is-segal A seg-A a b c u v in
    let prepend-l := comp-is-segal A seg-A a d f l in
    let append-r := postcomp-is-segal A seg-A c f r a in
    let append-v' := postcomp-is-segal A seg-A e f v' a in
    let prepend-u := comp-is-segal A seg-A a b f u in
    let from-end := prepend-l prism-end-edge-02 in
    let to-start := append-r prism-start-edge-02 in
    let end-right := prepend-l end-composite in
    let end-left := append-v' (comp-is-segal A seg-A a d e l u') in
    let middle-left := append-v' (comp-is-segal A seg-A a b e u m) in
    let middle-right := prepend-u (comp-is-segal A seg-A b e f m v') in
    let start-right := prepend-u (comp-is-segal A seg-A b c f v r) in
    let start-left := append-r start-composite in
    let first-step := rev W end-right from-end
      (ap (hom A d f) W end-composite prism-end-edge-02 prepend-l end-path) in
    let step-2 := rev-associative-is-segal extext A seg-A a d e f l u' v' in
    let step-3 := ap (hom A a e) W (comp-is-segal A seg-A a d e l u')
      (comp-is-segal A seg-A a b e u m) append-v' path-01 in
    let step-4 := associative-is-segal extext A seg-A a b e f u m v' in
    let step-5 := ap (hom A b f) W (comp-is-segal A seg-A b e f m v')
      (comp-is-segal A seg-A b c f v r) prepend-u path-12 in
    let step-6 := rev-associative-is-segal extext A seg-A a b c f u v r in
    let last-step := ap (hom A a c) W start-composite prism-start-edge-02 append-r start-path in
    quintuple-concat W from-end end-right end-left middle-left middle-right to-start
      first-step step-2 step-3 step-4
      (triple-concat W middle-right start-right start-left to-start step-5 step-6 last-step)

#def prism-pasting-path uses (extext A seg-A P)
  : comp-is-segal A seg-A prism-start-0 prism-end-0 prism-end-2 prism-transverse-0 prism-end-edge-02 =
      comp-is-segal A seg-A prism-start-0 prism-start-2 prism-end-2 prism-start-edge-02 prism-transverse-2
  := prism-pasting-path-with-face-paths prism-start-triangle-path prism-end-triangle-path
    prism-square-path-01 prism-square-path-12

#def prism-square-path-agrees-with-pasting uses (extext A seg-A P)
  : prism-pasting-path = prism-square-path-02
  :=
    let a := prism-start-0 in
    let b := prism-start-1 in
    let c := prism-start-2 in
    let d := prism-end-0 in
    let e := prism-end-1 in
    let f := prism-end-2 in
    let u := prism-start-edge-01 in
    let v := prism-start-edge-12 in
    let u' := prism-end-edge-01 in
    let v' := prism-end-edge-12 in
    let l := prism-transverse-0 in
    let m := prism-transverse-1 in
    let r := prism-transverse-2 in
    let W := hom A a f in
    let end-composite := comp-is-segal A seg-A d e f u' v' in
    let start-composite := comp-is-segal A seg-A a b c u v in
    let prepend-l := comp-is-segal A seg-A a d f l in
    let append-r := postcomp-is-segal A seg-A c f r a in
    let append-v' := postcomp-is-segal A seg-A e f v' a in
    let prepend-u := comp-is-segal A seg-A a b f u in
    let from-end := prepend-l prism-end-edge-02 in
    let to-start := append-r prism-start-edge-02 in
    let end-right := prepend-l end-composite in
    let end-left := append-v' (comp-is-segal A seg-A a d e l u') in
    let middle-left := append-v' (comp-is-segal A seg-A a b e u m) in
    let middle-right := prepend-u (comp-is-segal A seg-A b e f m v') in
    let start-right := prepend-u (comp-is-segal A seg-A b c f v r) in
    let start-left := append-r start-composite in
    let diagonal : W := \ t → P ((t , t) , t) in
    let end-comparison := uniqueness-comp-is-segal A seg-A a d f l prism-end-edge-02 diagonal
      (\ (t , s) → P ((s , s) , t)) in
    let start-comparison := uniqueness-comp-is-segal A seg-A a c f prism-start-edge-02 r diagonal
      (\ (t , s) → P ((t , t) , s)) in
    let end-right-comparison := tetrahedron-right-comparison-to-long-diagonal A seg-A a d e f l u' v'
      prism-tetrahedron-end in
    let end-left-comparison := tetrahedron-left-comparison-to-long-diagonal A seg-A a d e f l u' v'
      prism-tetrahedron-end in
    let middle-left-comparison := tetrahedron-left-comparison-to-long-diagonal A seg-A a b e f u m v'
      prism-tetrahedron-middle in
    let middle-right-comparison := tetrahedron-right-comparison-to-long-diagonal A seg-A a b e f u m v'
      prism-tetrahedron-middle in
    let start-right-comparison := tetrahedron-right-comparison-to-long-diagonal A seg-A a b c f u v r
      prism-tetrahedron-start in
    let start-left-comparison := tetrahedron-left-comparison-to-long-diagonal A seg-A a b c f u v r
      prism-tetrahedron-start in
    let end-whisker := ap (hom A d f) W end-composite prism-end-edge-02 prepend-l prism-end-triangle-path in
    let start-whisker := ap (hom A a c) W start-composite prism-start-edge-02 append-r prism-start-triangle-path in
    let end-assoc := associative-is-segal extext A seg-A a d e f l u' v' in
    let middle-assoc := associative-is-segal extext A seg-A a b e f u m v' in
    let start-assoc := associative-is-segal extext A seg-A a b c f u v r in
    let step-1 := rev W end-right from-end end-whisker in
    let step-2 := rev W end-left end-right end-assoc in
    let step-3 := ap (hom A a e) W (comp-is-segal A seg-A a d e l u')
      (comp-is-segal A seg-A a b e u m) append-v' prism-square-path-01 in
    let step-4 := middle-assoc in
    let step-5 := ap (hom A b f) W (comp-is-segal A seg-A b e f m v')
      (comp-is-segal A seg-A b c f v r) prepend-u prism-square-path-12 in
    let step-6 := rev W start-left start-right start-assoc in
    let step-7 := start-whisker in
    let comp-1 := zig-zag-for-reverse-comparison-path W end-right from-end diagonal
      end-right-comparison end-comparison end-whisker refl in
    let comp-2 := zig-zag-for-reverse-comparison-path W end-left end-right diagonal
      end-left-comparison end-right-comparison end-assoc
      (tetrahedron-comparisons-agree-along-associator extext A seg-A a d e f l u' v' prism-tetrahedron-end) in
    let short-01-left := comp-is-segal A seg-A a d e l u' in
    let short-01-right := comp-is-segal A seg-A a b e u m in
    let diag-01 : hom A a e := \ t → P ((t , 0₂) , t) in
    let face-01-left := uniqueness-comp-is-segal A seg-A a d e l u' diag-01
      (\ (t , s) → P ((s , 0₂) , t)) in
    let face-01-right := uniqueness-comp-is-segal A seg-A a b e u m diag-01
      (\ (t , s) → P ((t , 0₂) , s)) in
    let face-01-common := uniqueness-comp-is-segal A seg-A a e f diag-01 v' diagonal
      (\ (t , s) → P ((t , s) , t)) in
    let comp-3 := whisker-zig-zag-with-common-suffix (hom A a e) W append-v'
      short-01-left short-01-right diag-01 face-01-left face-01-right diagonal face-01-common in
    let comp-4 := zig-zag-for-comparison-path W middle-left middle-right diagonal
      middle-left-comparison middle-right-comparison middle-assoc
      (tetrahedron-comparisons-agree-along-associator extext A seg-A a b e f u m v' prism-tetrahedron-middle) in
    let short-12-left := comp-is-segal A seg-A b e f m v' in
    let short-12-right := comp-is-segal A seg-A b c f v r in
    let diag-12 : hom A b f := \ t → P ((1₂ , t) , t) in
    let face-12-left := uniqueness-comp-is-segal A seg-A b e f m v' diag-12
      (\ (t , s) → P ((1₂ , s) , t)) in
    let face-12-right := uniqueness-comp-is-segal A seg-A b c f v r diag-12
      (\ (t , s) → P ((1₂ , t) , s)) in
    let face-12-common := uniqueness-comp-is-segal A seg-A a b f u diag-12 diagonal
      (\ (t , s) → P ((t , s) , s)) in
    let comp-5 := whisker-zig-zag-with-common-suffix (hom A b f) W prepend-u
      short-12-left short-12-right diag-12 face-12-left face-12-right diagonal face-12-common in
    let comp-6 := zig-zag-for-reverse-comparison-path W start-left start-right diagonal
      start-left-comparison start-right-comparison start-assoc
      (tetrahedron-comparisons-agree-along-associator extext A seg-A a b c f u v r prism-tetrahedron-start) in
    let comp-7 := zig-zag-for-comparison-path W start-left to-start diagonal
      start-left-comparison start-comparison start-whisker refl in
    let combine := \ (x y z : W) → compose-comparisons-to-common-endpoint W x y z diagonal in
    let tail-6 := concat W start-right start-left to-start step-6 step-7 in
    let tail-5 := concat W middle-right start-right to-start step-5 tail-6 in
    let tail-4 := concat W middle-left middle-right to-start step-4 tail-5 in
    let tail-3 := concat W end-left middle-left to-start step-3 tail-4 in
    let tail-2 := concat W end-right end-left to-start step-2 tail-3 in
    let compare-6 := combine start-right start-left to-start start-right-comparison
      start-left-comparison start-comparison step-6 step-7 comp-6 comp-7 in
    let compare-5 := combine middle-right start-right to-start middle-right-comparison
      start-right-comparison start-comparison step-5 tail-6 comp-5 compare-6 in
    let compare-4 := combine middle-left middle-right to-start middle-left-comparison
      middle-right-comparison start-comparison step-4 tail-5 comp-4 compare-5 in
    let compare-3 := combine end-left middle-left to-start end-left-comparison
      middle-left-comparison start-comparison step-3 tail-4 comp-3 compare-4 in
    let compare-2 := combine end-right end-left to-start end-right-comparison
      end-left-comparison start-comparison step-2 tail-3 comp-2 compare-3 in
    combine from-end end-right to-start end-comparison end-right-comparison
      start-comparison step-1 tail-2 comp-1 compare-2

#end triangular-prism-pasting
```
