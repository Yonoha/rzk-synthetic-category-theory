# Representing a specified square path by its actual two triangles

```rzk
#lang rzk-1

#def comparison-of-transported-composition-witness
  ( A : U)
  ( seg-A : is-segal A)
  ( x y v : A)
  ( f : hom A x y)
  ( g : hom A y v)
  ( h : hom A x v)
  ( p : comp-is-segal A seg-A x y v f g = h)
  : uniqueness-comp-is-segal A seg-A x y v f g h
      (transport (hom A x v) (hom2 A x y v f g)
        (comp-is-segal A seg-A x y v f g) h p (witness-comp-is-segal A seg-A x y v f g)) = p
  :=
    let H := hom A x v in
    let k := comp-is-segal A seg-A x y v f g in
    let w := witness-comp-is-segal A seg-A x y v f g in
    ind-path H k
      (\ h' p' → uniqueness-comp-is-segal A seg-A x y v f g h'
        (transport H (hom2 A x y v f g) k h' p' w) = p')
      (uniqueness-comp-is-segal-chosen-is-refl A seg-A x y v f g) h p

#section square-from-supplied-composite-path

#variable A : U
#variable seg-A : is-segal A
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s

#def actual-square-from-composite-path uses (A seg-A x y w v f g r s p)
  : arrow-square-with-boundary A x w y v g r f s
  :=
    let H := hom A x v in
    let a := comp-is-segal A seg-A x y v f r in
    let b := comp-is-segal A seg-A x w v g s in
    let right := transport H (hom2 A x w v g s) b a (rev H a b p)
      (witness-comp-is-segal A seg-A x w v g s) in
    hom2-pushout-to-square A x y w v f r g s
      (a , (witness-comp-is-segal A seg-A x y v f r , right))

#def read-actual-square-from-composite-path uses (A seg-A x y w v f g r s p)
  : comp-eq-square-is-segal A seg-A actual-square-from-composite-path = p
  :=
    let H := hom A x v in
    let a := comp-is-segal A seg-A x y v f r in
    let b := comp-is-segal A seg-A x w v g s in
    let first-path := uniqueness-comp-is-segal A seg-A x y v f r a
      (witness-comp-is-segal A seg-A x y v f r) in
    let second-path := uniqueness-comp-is-segal A seg-A x w v g s a
      (transport H (hom2 A x w v g s) b a (rev H a b p) (witness-comp-is-segal A seg-A x w v g s)) in
    let normalized := zig-zag-concat H a a b refl (rev H a b p) in
    let moved := zig-zag-concat H a a b refl second-path in
    let read := comp-eq-square-is-segal A seg-A actual-square-from-composite-path in
    quadruple-concat (a = b) read moved normalized (rev H b a (rev H a b p)) p
      (ap (a = a) (a = b) first-path refl (\ h → zig-zag-concat H a a b h second-path)
        (uniqueness-comp-is-segal-chosen-is-refl A seg-A x y v f r))
      (ap (b = a) (a = b) second-path (rev H a b p) (zig-zag-concat H a a b refl)
        (comparison-of-transported-composition-witness A seg-A x w v g s a (rev H a b p)))
      (left-unit-concat H a b (rev H b a (rev H a b p)))
      (rev-rev H a b p)

#end square-from-supplied-composite-path
```
