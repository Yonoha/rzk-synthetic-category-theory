# Recovering the specified square path at the marked identity

The identity test of the actual representable classifier, marked by the
two Segal left-unit paths, recovers the supplied square path. A marked
identity cone includes both coordinate paths. Equality of such data
therefore compares the actual square paths with the appropriate
dependent endpoint changes. See Cnossen, Definition 1.3.13 and Theorem
4.2.2, Riehl–Shulman, Propositions 5.8–5.9, and HoTT Book, §2.7.

```rzk
#lang rzk-1

#section marked-pullback-identity

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable top : hom A k x
#variable left : hom A k z
#variable right : hom A x y
#variable bottom : hom A z y

#def marked-pullback-identity-cone uses (A seg-A k x z y top left right bottom)
  : U
  := Σ (d : pullback-hom-cones A seg-A x z y right bottom k) ,
      product (first (second d) = top) (first d = left)

#def square-path-of-marked-pullback-identity-cone uses (A seg-A k x z y top left right bottom)
  ( marked : marked-pullback-identity-cone)
  : comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom
  :=
    let (data , (at-top , at-left)) := marked in
    let u := first (second data) in
    let v := first data in
    let W := hom A k y in
    let post := postcomp-is-segal A seg-A x y right k in
    let target := postcomp-is-segal A seg-A z y bottom k in
    let R := ap (hom A k x) W u top post at-top in
    let L := ap (hom A k z) W v left target at-left in
    concat W (post top) (post u) (target left) (rev W (post u) (post top) R)
      (concat W (post u) (target v) (target left) (second (second data)) L)

#def pullback-test-equivalence-square-path-is-marked-identity-path
  uses (A seg-A k x z y top left right bottom)
  ( E : (t : A) → Equiv (hom A t k) (pullback-hom-cones A seg-A x z y right bottom t))
  ( at-top : first (second (first (E k) (id-hom A k))) = top)
  ( at-left : first (first (E k) (id-hom A k)) = left)
  : first (pullback-test-equivalence-identity-data A seg-A k x z y top left right bottom E at-top at-left) =
    square-path-of-marked-pullback-identity-cone (first (E k) (id-hom A k) , (at-top , at-left))
  := refl

#def actual-marked-pullback-identity-cone uses (extext A seg-A k x z y top left right bottom)
  ( square : comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom)
  : marked-pullback-identity-cone
  :=
    ( restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom square k (id-hom A k)
    , (id-comp-is-segal A seg-A k x top , id-comp-is-segal A seg-A k z left))

#def square-path-of-actual-marked-pullback-identity-cone
  uses (extext A seg-A k x z y top left right bottom)
  ( square : comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom)
  : square-path-of-marked-pullback-identity-cone (actual-marked-pullback-identity-cone square) = square
  :=
    let W := hom A k y in
    let post := postcomp-is-segal A seg-A x y right k in
    let target := postcomp-is-segal A seg-A z y bottom k in
    let (data , (at-top , at-left)) := actual-marked-pullback-identity-cone square in
    let u := first (second data) in
    let v := first data in
    let R := ap (hom A k x) W u top post at-top in
    let L := ap (hom A k z) W v left target at-left in
    let raw := second (second data) in
    let eq := restrict-hom-to-pullback-cone-at-identity-commutes extext A seg-A k x z y top left right bottom square in
    rev (post top = target left) square
      (square-path-of-marked-pullback-identity-cone (actual-marked-pullback-identity-cone square))
      (eq-top-cancel-commutative-square W (post top) (post u) (target v) (target left)
        (rev W (post u) (post top) R) R raw square L
        (rev (post u = target left)
          (concat W (post u) (target v) (target left) raw L)
          (concat W (post u) (post top) (target left) R square) eq)
        (left-inverse-concat W (post u) (post top) R))

#def eq-square-path-of-eq-actual-marked-pullback-identity-cones
  uses (extext A seg-A k x z y top left right bottom)
  ( p q : comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom)
  ( eq : actual-marked-pullback-identity-cone p = actual-marked-pullback-identity-cone q)
  : p = q
  :=
    let P := comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom in
    let start := square-path-of-marked-pullback-identity-cone (actual-marked-pullback-identity-cone p) in
    let finish := square-path-of-marked-pullback-identity-cone (actual-marked-pullback-identity-cone q) in
    triple-concat P p start finish q
      (rev P start p (square-path-of-actual-marked-pullback-identity-cone p))
      (ap marked-pullback-identity-cone P
        (actual-marked-pullback-identity-cone p) (actual-marked-pullback-identity-cone q)
        square-path-of-marked-pullback-identity-cone eq)
      (square-path-of-actual-marked-pullback-identity-cone q)

#end marked-pullback-identity
```
