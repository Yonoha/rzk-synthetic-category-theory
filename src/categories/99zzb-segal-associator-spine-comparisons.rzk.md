# Associators with specified spine comparisons

An actual triangle compares the composite of its spine arrows to its
long edge. Paths from other arrows to the spine arrows extend this
comparison by whiskering the two paths. For an actual tetrahedron,
the paths from the two bracketings to its long edge determine the
chosen associator for the original arrows.

This refines Riehl–Shulman's tetrahedron construction in Proposition
5.9 for use in the associativity calculation for horizontal pasting
in Cnossen, Exercise 1.7.17.

```rzk
#lang rzk-1

#def compare-composite-with-triangle
  ( A : U)
  ( seg-A : is-segal A)
  ( a b c : A)
  ( f : hom A a b)
  ( g : hom A b c)
  ( f' : hom A a b)
  ( g' : hom A b c)
  ( p : f = f')
  ( q : g = g')
  ( long-edge : hom A a c)
  ( face : hom2 A a b c f' g' long-edge)
  : comp-is-segal A seg-A a b c f g = long-edge
  :=
    let H := hom A a c in
    let original := comp-is-segal A seg-A a b c f g in
    let changed-first := comp-is-segal A seg-A a b c f' g in
    let changed-both := comp-is-segal A seg-A a b c f' g' in
    concat' H original changed-first long-edge
      (ap (hom A a b) H f f' (\ u → comp-is-segal A seg-A a b c u g) p)
      (concat' H changed-first changed-both long-edge
        (ap (hom A b c) H g g' (comp-is-segal A seg-A a b c f') q)
        (uniqueness-comp-is-segal A seg-A a b c f' g' long-edge face))

#def zig-zag-with-comparison-prefixes
  ( H : U)
  ( a b c d e : H)
  ( l : a = b)
  ( p : b = c)
  ( q : d = c)
  ( r : e = d)
  : triple-concat H a b d e l (zig-zag-concat H b c d p q) (rev H e d r) =
      zig-zag-concat H a c e (concat' H a b c l p) (concat' H e d c r q)
  :=
    let lp := concat H a b c l p in
    let rq := concat H e d c r q in
    let new-lp := concat' H a b c l p in
    let new-rq := concat' H e d c r q in
    let from-zig-zag := zig-zag-concat-with-input-comparisons H a b c d e l p q r in
    triple-concat (a = e)
      (triple-concat H a b d e l (zig-zag-concat H b c d p q) (rev H e d r))
      (zig-zag-concat H a c e lp rq)
      (zig-zag-concat H a c e new-lp rq)
      (zig-zag-concat H a c e new-lp new-rq)
      (rev (a = e) (zig-zag-concat H a c e lp rq)
        (triple-concat H a b d e l (zig-zag-concat H b c d p q) (rev H e d r)) from-zig-zag)
      (ap (a = c) (a = e) lp new-lp (\ u → zig-zag-concat H a c e u rq)
        (concat-concat' H a b c l p))
      (ap (e = c) (a = e) rq new-rq (zig-zag-concat H a c e new-lp)
        (concat-concat' H e d c r q))

#section associator-spine-comparisons

#variable A : U
#variable seg-A : is-segal A
#variables w x y z : A
#variable f : hom A w x
#variable g : hom A x y
#variable h : hom A y z
#variable T : tetrahedra-on-spine A w x y z f g h

#def tetrahedron-long-edge uses (A w x y z f g h T)
  : hom A w z
  := \ t → T ((t , t) , t)

#def compare-left-bracketing-to-tetrahedron
  uses (A seg-A w x y z f g h T)
  ( f0 : hom A w x)
  ( g0 : hom A x y)
  ( h0 : hom A y z)
  ( pf : f0 = f)
  ( pg : g0 = g)
  ( ph : h0 = h)
  : spine-left-bracketing A seg-A w x y z f0 g0 h0 = tetrahedron-long-edge
  :=
    let e02 : hom A w y := \ t → T ((t , t) , 0₂) in
    let inner := compare-composite-with-triangle A seg-A w x y f0 g0 f g pf pg e02
      (\ (t , s) → T ((t , s) , 0₂)) in
    compare-composite-with-triangle A seg-A w y z
      (comp-is-segal A seg-A w x y f0 g0) h0 e02 h inner ph tetrahedron-long-edge
      (\ (t , s) → T ((t , t) , s))

#def compare-right-bracketing-to-tetrahedron
  uses (A seg-A w x y z f g h T)
  ( f0 : hom A w x)
  ( g0 : hom A x y)
  ( h0 : hom A y z)
  ( pf : f0 = f)
  ( pg : g0 = g)
  ( ph : h0 = h)
  : spine-right-bracketing A seg-A w x y z f0 g0 h0 = tetrahedron-long-edge
  :=
    let e13 : hom A x z := \ t → T ((1₂ , t) , t) in
    let inner := compare-composite-with-triangle A seg-A x y z g0 h0 g h pg ph e13
      (\ (t , s) → T ((1₂ , t) , s)) in
    compare-composite-with-triangle A seg-A w x z
      f0 (comp-is-segal A seg-A x y z g0 h0) f e13 pf inner tetrahedron-long-edge
      (\ (t , s) → T ((t , s) , s))

#variable extext : ExtExt

#def associator-via-tetrahedron-with-spine-comparisons
  uses (A seg-A w x y z f g h T extext)
  ( f0 : hom A w x)
  ( g0 : hom A x y)
  ( h0 : hom A y z)
  ( pf : f0 = f)
  ( pg : g0 = g)
  ( ph : h0 = h)
  : associative-is-segal extext A seg-A w x y z f0 g0 h0 =
    zig-zag-concat (hom A w z)
      (spine-left-bracketing A seg-A w x y z f0 g0 h0)
      tetrahedron-long-edge
      (spine-right-bracketing A seg-A w x y z f0 g0 h0)
      (compare-left-bracketing-to-tetrahedron f0 g0 h0 pf pg ph)
      (compare-right-bracketing-to-tetrahedron f0 g0 h0 pf pg ph)
  :=
    let H := hom A w z in
    let goal := \ (f' : hom A w x) (g' : hom A x y) (h' : hom A y z)
      (p : f' = f) (q : g' = g) (r : h' = h) →
      associative-is-segal extext A seg-A w x y z f' g' h' =
        zig-zag-concat H
          (spine-left-bracketing A seg-A w x y z f' g' h') tetrahedron-long-edge
          (spine-right-bracketing A seg-A w x y z f' g' h')
          (compare-left-bracketing-to-tetrahedron f' g' h' p q r)
          (compare-right-bracketing-to-tetrahedron f' g' h' p q r) in
    let fixed : goal f g h refl refl refl :=
      let e02 : hom A w y := \ a → T ((a , a) , 0₂) in
      let e13 : hom A x z := \ a → T ((1₂ , a) , a) in
      let fg := comp-is-segal A seg-A w x y f g in
      let gh := comp-is-segal A seg-A x y z g h in
      let post-h := \ (u : hom A w y) → comp-is-segal A seg-A w y z u h in
      let pre-f := comp-is-segal A seg-A w x z f in
      let a := post-h fg in
      let b := post-h e02 in
      let c := tetrahedron-long-edge in
      let d := pre-f e13 in
      let e := pre-f gh in
      let p02 := uniqueness-comp-is-segal A seg-A w x y f g e02 (\ (a0 , a1) → T ((a0 , a1) , 0₂)) in
      let p13 := uniqueness-comp-is-segal A seg-A x y z g h e13 (\ (a0 , a1) → T ((1₂ , a0) , a1)) in
      let p := uniqueness-comp-is-segal A seg-A w y z e02 h c (\ (a0 , a1) → T ((a0 , a0) , a1)) in
      let q := uniqueness-comp-is-segal A seg-A w x z f e13 c (\ (a0 , a1) → T ((a0 , a1) , a1)) in
      let l := ap (hom A w y) H fg e02 post-h p02 in
      let r := ap (hom A x z) H gh e13 pre-f p13 in
      let reverse-r := ap (hom A x z) H e13 gh pre-f (rev (hom A x z) gh e13 p13) in
      let assoc := associative-is-segal extext A seg-A w x y z f g h in
      let from-T := associativity-path-from-tetrahedron A seg-A w x y z f g h T in
      let normalized := triple-concat H a b d e l (zig-zag-concat H b c d p q) (rev H e d r) in
      triple-concat (a = e) assoc from-T normalized
        (zig-zag-concat H a c e (compare-left-bracketing-to-tetrahedron f g h refl refl refl)
          (compare-right-bracketing-to-tetrahedron f g h refl refl refl))
        (rev (a = e) from-T assoc (eq-associativity-path-from-tetrahedron A seg-A w x y z f g h extext T))
        (ap (d = e) (a = e) reverse-r (rev H e d r)
          (triple-concat H a b d e l (zig-zag-concat H b c d p q))
          (ap-rev (hom A x z) H gh e13 pre-f p13))
        (zig-zag-with-comparison-prefixes H a b c d e l p q r) in
    let vary-h := \ (h' : hom A y z) (r : h' = h) →
      ind-path-end (hom A y z) h (\ v q → goal f g v refl refl q) fixed h' r in
    let vary-g := \ (g' : hom A x y) (q : g' = g) →
      ind-path-end (hom A x y) g
        (\ u p → (v : hom A y z) → (r : v = h) → goal f u v refl p r)
        vary-h g' q in
    ind-path-end (hom A w x) f
      (\ u p → (v : hom A x y) → (q : v = g) → (a : hom A y z) → (r : a = h) → goal u v a p q r)
      vary-g f0 pf g0 pg h0 ph

#end associator-spine-comparisons
```
