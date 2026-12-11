# The two composite paths to a tetrahedron's long diagonal

The faces of a specified tetrahedron on a spine give two comparisons
to its actual long diagonal. The comparison from the left bracketing
agrees with the chosen Segal associator followed by the comparison
from the right bracketing. This form of Riehl–Shulman, Proposition 5.9,
can be pasted across the tetrahedra in the naturality prism behind
Proposition 6.6 and Cnossen, Theorem 4.2.2.

```rzk
#lang rzk-1

#def zig-zag-with-end-whiskers-to-common-endpoint
  ( W D : U)
  ( F : D → W)
  ( a a' : W)
  ( m n : D)
  ( d : W)
  ( left : a = a')
  ( up : a' = d)
  ( right : m = n)
  ( down : F n = d)
  : concat W a (F m) d
      (triple-concat W a a' (F n) (F m) left
        (zig-zag-concat W a' d (F n) up down)
        (ap D W n m F (rev D m n right)))
      (concat W (F m) (F n) d (ap D W m n F right) down) =
    concat W a a' d left up
  :=
    ind-path D m
      (\ n' right' → (d' : W) → (up' : a' = d') → (down' : F n' = d') →
        concat W a (F m) d'
          (triple-concat W a a' (F n') (F m) left
            (zig-zag-concat W a' d' (F n') up' down')
            (ap D W n' m F (rev D m n' right')))
          (concat W (F m) (F n') d' (ap D W m n' F right') down') =
        concat W a a' d' left up')
      (\ d' up' down' →
        ind-path W (F m)
          (\ d'' down'' → (up'' : a' = d'') →
            concat W a (F m) d''
              (concat W a a' (F m) left (zig-zag-concat W a' d'' (F m) up'' down''))
              (concat W (F m) (F m) d'' refl down'') =
            concat W a a' d'' left up'')
          (\ _ → refl) d' down' up') n right d up down

#section tetrahedron-long-diagonal

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables w x y z : A
#variable f : hom A w x
#variable g : hom A x y
#variable h : hom A y z

#def tetrahedron-left-comparison-to-long-diagonal uses (A seg-A w x y z f g h)
  ( T : tetrahedra-on-spine A w x y z f g h)
  : spine-left-bracketing A seg-A w x y z f g h = (\ t → T ((t , t) , t))
  :=
    let e02 : hom A w y := \ t → T ((t , t) , 0₂) in
    let e03 : hom A w z := \ t → T ((t , t) , t) in
    let fg := comp-is-segal A seg-A w x y f g in
    let post := postcomp-is-segal A seg-A y z h w in
    let p02 := uniqueness-comp-is-segal A seg-A w x y f g e02 (\ (t , s) → T ((t , s) , 0₂)) in
    let p023 := uniqueness-comp-is-segal A seg-A w y z e02 h e03 (\ (t , s) → T ((t , t) , s)) in
    concat (hom A w z) (post fg) (post e02) e03 (ap (hom A w y) (hom A w z) fg e02 post p02) p023

#def tetrahedron-right-comparison-to-long-diagonal uses (A seg-A w x y z f g h)
  ( T : tetrahedra-on-spine A w x y z f g h)
  : spine-right-bracketing A seg-A w x y z f g h = (\ t → T ((t , t) , t))
  :=
    let e13 : hom A x z := \ t → T ((1₂ , t) , t) in
    let e03 : hom A w z := \ t → T ((t , t) , t) in
    let gh := comp-is-segal A seg-A x y z g h in
    let pre := comp-is-segal A seg-A w x z f in
    let p13 := uniqueness-comp-is-segal A seg-A x y z g h e13 (\ (t , s) → T ((1₂ , t) , s)) in
    let p013 := uniqueness-comp-is-segal A seg-A w x z f e13 e03 (\ (t , s) → T ((t , s) , s)) in
    concat (hom A w z) (pre gh) (pre e13) e03 (ap (hom A x z) (hom A w z) gh e13 pre p13) p013

#def tetrahedron-comparisons-agree-along-associator uses (extext A seg-A w x y z f g h)
  ( T : tetrahedra-on-spine A w x y z f g h)
  : let l := spine-left-bracketing A seg-A w x y z f g h in
    let r := spine-right-bracketing A seg-A w x y z f g h in
    let d : hom A w z := \ t → T ((t , t) , t) in
    concat (hom A w z) l r d (associative-is-segal extext A seg-A w x y z f g h)
      (tetrahedron-right-comparison-to-long-diagonal T) = tetrahedron-left-comparison-to-long-diagonal T
  :=
    let e02 : hom A w y := \ t → T ((t , t) , 0₂) in
    let e13 : hom A x z := \ t → T ((1₂ , t) , t) in
    let e03 : hom A w z := \ t → T ((t , t) , t) in
    let fg := comp-is-segal A seg-A w x y f g in
    let gh := comp-is-segal A seg-A x y z g h in
    let post := postcomp-is-segal A seg-A y z h w in
    let pre := comp-is-segal A seg-A w x z f in
    let p02 := uniqueness-comp-is-segal A seg-A w x y f g e02 (\ (t , s) → T ((t , s) , 0₂)) in
    let p13 := uniqueness-comp-is-segal A seg-A x y z g h e13 (\ (t , s) → T ((1₂ , t) , s)) in
    let p023 := uniqueness-comp-is-segal A seg-A w y z e02 h e03 (\ (t , s) → T ((t , t) , s)) in
    let p013 := uniqueness-comp-is-segal A seg-A w x z f e13 e03 (\ (t , s) → T ((t , s) , s)) in
    let W := hom A w z in
    let l := post fg in
    let r := pre gh in
    let assoc := associative-is-segal extext A seg-A w x y z f g h in
    let from-T := associativity-path-from-tetrahedron A seg-A w x y z f g h T in
    let compare := \ (p : l = r) → concat W l r e03 p (tetrahedron-right-comparison-to-long-diagonal T) in
    concat (l = e03) (compare assoc) (compare from-T) (tetrahedron-left-comparison-to-long-diagonal T)
      (ap (l = r) (l = e03) assoc from-T compare
        (rev (l = r) from-T assoc (eq-associativity-path-from-tetrahedron A seg-A w x y z f g h extext T)))
      (zig-zag-with-end-whiskers-to-common-endpoint W (hom A x z) pre l (post e02) gh e13 e03
        (ap (hom A w y) W fg e02 post p02) p023 p13 p013)

#end tetrahedron-long-diagonal
```
