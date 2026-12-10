# Representable cone comparison for horizontal pasting

The right pullback square in a horizontal pasting diagram induces an
equivalence of the left and outer cone types at every test object.
The comparison keeps the common leg and postcomposes the other leg.
The path uses the actual right-square restriction, the image of the
given cone path, and the associator at the bottom composite.
This is the cone-type comparison for Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Exercise 1.7.17 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section pasting-representable-cones

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables b c d e w : A
#variable top : hom A b c
#variable middle : hom A b e
#variable right : hom A c w
#variable lower-left : hom A d e
#variable lower-right : hom A e w
#variable sq : comp-is-segal A seg-A b c w top right =
  comp-is-segal A seg-A b e w middle lower-right
#variable t : A

#def right-pasting-restriction-path
  uses (extext A seg-A b c e w top middle right lower-right sq t)
  ( u : hom A t b)
  : comp-is-segal A seg-A t c w (comp-is-segal A seg-A t b c u top) right =
    comp-is-segal A seg-A t e w (comp-is-segal A seg-A t b e u middle) lower-right
  :=
    second (second (restrict-hom-to-pullback-cone extext A seg-A b c e w top middle right lower-right sq t u))

#def outer-pasting-composed-cone-type
  uses (A seg-A c d e w right lower-left lower-right t)
  : U
  :=
    outer-pasting-homotopy-pullback
      (hom A t c) (hom A t d) (hom A t e) (hom A t w)
      (postcomp-is-segal A seg-A c w right t)
      (postcomp-is-segal A seg-A d e lower-left t)
      (postcomp-is-segal A seg-A e w lower-right t)

#def reassociate-outer-pasting-cone
  uses (extext A seg-A c d e w right lower-left lower-right t)
  ( (v , (u , p)) : outer-pasting-composed-cone-type)
  : pullback-hom-cones A seg-A c d w right
      (comp-is-segal A seg-A d e w lower-left lower-right) t
  :=
    (v , (u , concat (hom A t w)
      (comp-is-segal A seg-A t c w u right)
      (comp-is-segal A seg-A t e w (comp-is-segal A seg-A t d e v lower-left) lower-right)
      (comp-is-segal A seg-A t d w v (comp-is-segal A seg-A d e w lower-left lower-right))
      p (associative-is-segal extext A seg-A t d e w v lower-left lower-right)))

#def map-left-to-outer-pasting-cones
  uses (extext A seg-A b c d e w top middle right lower-left lower-right sq t)
  ( input-cone : pullback-hom-cones A seg-A b d e middle lower-left t)
  : pullback-hom-cones A seg-A c d w right
      (comp-is-segal A seg-A d e w lower-left lower-right) t
  :=
    reassociate-outer-pasting-cone
      (change-right-pasting-homotopy-pullback
        (hom A t b) (hom A t c) (hom A t d) (hom A t e) (hom A t w)
        (postcomp-is-segal A seg-A b c top t)
        (postcomp-is-segal A seg-A b e middle t)
        (postcomp-is-segal A seg-A c w right t)
        (postcomp-is-segal A seg-A d e lower-left t)
        (postcomp-is-segal A seg-A e w lower-right t)
        right-pasting-restriction-path input-cone)

#def is-equiv-map-left-to-outer-pasting-cones
  uses (extext A seg-A b c d e w top middle right lower-left lower-right sq t)
  ( is-right-pullback : has-pullback-hom-mapping-property extext A seg-A b c e w
      top middle right lower-right sq)
  : is-equiv
      (pullback-hom-cones A seg-A b d e middle lower-left t)
      (pullback-hom-cones A seg-A c d w right (comp-is-segal A seg-A d e w lower-left lower-right) t)
      map-left-to-outer-pasting-cones
  :=
    let B := hom A t b in
    let C := hom A t c in
    let D := hom A t d in
    let E := hom A t e in
    let W := hom A t w in
    let top-map := postcomp-is-segal A seg-A b c top t in
    let middle-map := postcomp-is-segal A seg-A b e middle t in
    let right-map := postcomp-is-segal A seg-A c w right t in
    let lower-left-map := postcomp-is-segal A seg-A d e lower-left t in
    let lower-right-map := postcomp-is-segal A seg-A e w lower-right t in
    let outer-bottom := postcomp-is-segal A seg-A d w (comp-is-segal A seg-A d e w lower-left lower-right) t in
    let nested := pullback-hom-cones A seg-A c e w right lower-right t in
    let grouped := relative-product W C right-map E lower-right-map in
    let regroup : nested → grouped := \ (v , (u , p)) → ((u , v) , p) in
    let ungroup : grouped → nested := \ ((u , v) , p) → (v , (u , p)) in
    let regroup-equiv : is-equiv nested grouped regroup :=
      ((ungroup , \ (v , (u , p)) → refl) , (ungroup , \ ((u , v) , p) → refl)) in
    let restrict-right := restrict-hom-to-pullback-cone extext A seg-A b c e w top middle right lower-right sq t in
    let cartesian := is-equiv-comp B nested grouped restrict-right (is-right-pullback t) regroup regroup-equiv in
    let move-right := change-right-pasting-homotopy-pullback B C D E W top-map middle-map right-map
      lower-left-map lower-right-map right-pasting-restriction-path in
    let move-right-equiv :=
      is-equiv-change-right-pasting-homotopy-pullback B C D E W top-map middle-map right-map
        lower-left-map lower-right-map right-pasting-restriction-path cartesian in
    let old-target := \ (v : D) → lower-right-map (lower-left-map v) in
    let append-associator := \ (v : D) (u : C) (p : right-map u = old-target v) → concat W (right-map u) (old-target v) (outer-bottom v) p
      (associative-is-segal extext A seg-A t d e w v lower-left lower-right) in
    let assoc-equiv :=
      is-equiv-total-is-equiv-fiberwise D
        (\ v → fib C W right-map (old-target v))
        (\ v → fib C W right-map (outer-bottom v))
        (\ v (u , p) → (u , append-associator v u p))
        (\ v →
          is-equiv-total-is-equiv-fiberwise C
            (\ u → right-map u = old-target v)
            (\ u → right-map u = outer-bottom v)
            (append-associator v)
            (\ u → second (equiv-postconcat W (right-map u) (old-target v) (outer-bottom v)
              (associative-is-segal extext A seg-A t d e w v lower-left lower-right)))) in
    is-equiv-comp (pullback-hom-cones A seg-A b d e middle lower-left t)
      outer-pasting-composed-cone-type
      (pullback-hom-cones A seg-A c d w right (comp-is-segal A seg-A d e w lower-left lower-right) t)
      move-right move-right-equiv reassociate-outer-pasting-cone assoc-equiv

#end pasting-representable-cones
```
