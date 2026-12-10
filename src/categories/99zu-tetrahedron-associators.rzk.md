# The Segal associator from a tetrahedron

The four faces of a tetrahedron on a fixed spine give a path between
the two chosen bracketings of the three spine edges. The two end
comparisons account for the tetrahedron's internal diagonals. The
two middle faces compare the bracketings to the long diagonal.
Contractibility on the fixed spine identifies this path with the
Segal associator of Riehl–Shulman, Proposition 5.9. This comparison is
used with the pullback cone maps in Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Exercise 1.3.11 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section tetrahedron-associators

#variable A : U
#variable seg-A : is-segal A

#def uniqueness-comp-is-segal-chosen-is-refl uses (A seg-A)
  ( a b c : A)
  ( u : hom A a b)
  ( v : hom A b c)
  : uniqueness-comp-is-segal A seg-A a b c u v
      (comp-is-segal A seg-A a b c u v) (witness-comp-is-segal A seg-A a b c u v) = refl
  :=
    let arrows := hom A a c in
    let triangles := hom2 A a b c u v in
    let composites := total-type arrows triangles in
    let composite := comp-is-segal A seg-A a b c u v in
    let chosen : composites := (composite , witness-comp-is-segal A seg-A a b c u v) in
    let contraction := seg-A a b c u v in
    let loop := homotopy-contraction composites contraction chosen in
    ap (chosen = chosen) (composite = composite) loop refl
      (first-path-Σ arrows triangles chosen chosen)
      (all-paths-equal-is-contr composites contraction chosen chosen loop refl)

#variables w x y z : A
#variable f : hom A w x
#variable g : hom A x y
#variable h : hom A y z

#def spine-left-bracketing uses (A seg-A w x y z f g h)
  : hom A w z
  := comp-is-segal A seg-A w y z (comp-is-segal A seg-A w x y f g) h

#def spine-right-bracketing uses (A seg-A w x y z f g h)
  : hom A w z
  := comp-is-segal A seg-A w x z f (comp-is-segal A seg-A x y z g h)

#def associativity-path-from-tetrahedron uses (A seg-A w x y z f g h)
  ( T : tetrahedra-on-spine A w x y z f g h)
  : spine-left-bracketing = spine-right-bracketing
  :=
    let e02 : hom A w y := \ t → T ((t , t) , 0₂) in
    let e13 : hom A x z := \ t → T ((1₂ , t) , t) in
    let e03 : hom A w z := \ t → T ((t , t) , t) in
    let fg := comp-is-segal A seg-A w x y f g in
    let gh := comp-is-segal A seg-A x y z g h in
    let left-comp := comp-is-segal A seg-A w y z e02 h in
    let right-comp := comp-is-segal A seg-A w x z f e13 in
    let p02 := uniqueness-comp-is-segal A seg-A w x y f g e02 (\ (t , s) → T ((t , s) , 0₂)) in
    let p13 := uniqueness-comp-is-segal A seg-A x y z g h e13 (\ (t , s) → T ((1₂ , t) , s)) in
    let p023 := uniqueness-comp-is-segal A seg-A w y z e02 h e03 (\ (t , s) → T ((t , t) , s)) in
    let p013 := uniqueness-comp-is-segal A seg-A w x z f e13 e03 (\ (t , s) → T ((t , s) , s)) in
    triple-concat (hom A w z) spine-left-bracketing left-comp right-comp spine-right-bracketing
      (ap (hom A w y) (hom A w z) fg e02 (\ u → comp-is-segal A seg-A w y z u h) p02)
      (zig-zag-concat (hom A w z) left-comp e03 right-comp p023 p013)
      (ap (hom A x z) (hom A w z) e13 gh (\ u → comp-is-segal A seg-A w x z f u)
        (rev (hom A x z) gh e13 p13))

#variable extext : ExtExt

#def eq-associativity-path-from-tetrahedron uses (A seg-A w x y z f g h extext)
  ( T : tetrahedra-on-spine A w x y z f g h)
  : associativity-path-from-tetrahedron T = associative-is-segal extext A seg-A w x y z f g h
  :=
    let spine := tetrahedra-on-spine A w x y z f g h in
    let canonical : spine := \ p → tetrahedron-associative-is-segal extext A seg-A w x y z f g h p in
    let H := hom A w z in
    let P := spine-left-bracketing = spine-right-bracketing in
    let assoc := associative-is-segal extext A seg-A w x y z f g h in
    let fg := comp-is-segal A seg-A w x y f g in
    let gh := comp-is-segal A seg-A x y z g h in
    let p02 := uniqueness-comp-is-segal A seg-A w x y f g fg (witness-comp-is-segal A seg-A w x y f g) in
    let p13 := uniqueness-comp-is-segal A seg-A x y z g h gh (witness-comp-is-segal A seg-A x y z g h) in
    let realign : (fg = fg) → (gh = gh) → P := \ left-loop right-loop →
      triple-concat H spine-left-bracketing spine-left-bracketing spine-right-bracketing spine-right-bracketing
        (ap (hom A w y) H fg fg (\ u → comp-is-segal A seg-A w y z u h) left-loop)
        assoc
        (ap (hom A x z) H gh gh (\ u → comp-is-segal A seg-A w x z f u)
          (rev (hom A x z) gh gh right-loop)) in
    let from-canonical : associativity-path-from-tetrahedron canonical = assoc :=
      triple-concat P (realign p02 p13) (realign refl p13) (realign refl refl) assoc
        (ap (fg = fg) P p02 refl (\ u → realign u p13)
          (uniqueness-comp-is-segal-chosen-is-refl w x y f g))
        (ap (gh = gh) P p13 refl (realign refl)
          (uniqueness-comp-is-segal-chosen-is-refl x y z g h))
        (left-unit-concat H spine-left-bracketing spine-right-bracketing assoc) in
    concat P (associativity-path-from-tetrahedron T) (associativity-path-from-tetrahedron canonical) assoc
      (ap spine P T canonical associativity-path-from-tetrahedron
        (all-elements-equal-is-contr spine (is-contr-tetrahedra-on-spine extext A seg-A w x y z f g h)
          T canonical))
      from-canonical

#end tetrahedron-associators
```
