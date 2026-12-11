# The chosen fibers of a map and a composite

The chosen fiber of a composite maps to the chosen fiber of its second
arrow. The resulting square over the first arrow is a representable
pullback. Pasting it with the second arrow's fiber square recovers the
zero leg and nullhomotopy of the original composite fiber as a pair.
This is the fiber comparison used in Cnossen, Theorem 4.2.2, via
Exercise 1.7.17 and Lemma 1.3.15.

```rzk
#lang rzk-1

#section transpose-representable-pullback-square

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables a b c d : A
#variable top : hom A a b
#variable left : hom A a c
#variable right : hom A b d
#variable bottom : hom A c d
#variable commutes : comp-is-segal A seg-A a b d top right = comp-is-segal A seg-A a c d left bottom

#def transpose-representable-pullback-square uses (extext A seg-A a b c d top left right bottom commutes)
  ( pullback-property : has-pullback-hom-mapping-property extext A seg-A a b c d top left right bottom commutes)
  : has-pullback-hom-mapping-property extext A seg-A a c b d left top bottom right
      (rev (hom A a d) (comp-is-segal A seg-A a b d top right) (comp-is-segal A seg-A a c d left bottom) commutes)
  :=
    \ t →
      let W := hom A t d in
      let T := hom A t a in
      let f := postcomp-is-segal A seg-A b d right t in
      let g := postcomp-is-segal A seg-A c d bottom t in
      let before := pullback-hom-cones A seg-A b c d right bottom t in
      let after := pullback-hom-cones A seg-A c b d bottom right t in
      let swap : before → after := \ (v , (u , p)) → (u , (v , rev W (f u) (g v) p)) in
      let unswap : after → before := \ (u , (v , p)) → (v , (u , rev W (g v) (f u) p)) in
      let swap-equiv : is-equiv before after swap :=
        ( (unswap , \ (v , (u , p)) →
            ap (f u = g v) before (rev W (g v) (f u) (rev W (f u) (g v) p)) p
              (\ q → (v , (u , q))) (rev-rev W (f u) (g v) p))
        , (unswap , \ (u , (v , p)) →
            ap (g v = f u) after (rev W (f u) (g v) (rev W (g v) (f u) p)) p
              (\ q → (u , (v , q))) (rev-rev W (g v) (f u) p))) in
      let face0 := comp-is-segal A seg-A a b d top right in
      let face1 := comp-is-segal A seg-A a c d left bottom in
      let reversed := rev (hom A a d) face0 face1 commutes in
      let old-restriction := restrict-hom-to-pullback-cone extext A seg-A a b c d top left right bottom commutes t in
      let new-restriction := restrict-hom-to-pullback-cone extext A seg-A a c b d left top bottom right reversed t in
      let flipped := comp T before after swap old-restriction in
      let commute : (k : T) → flipped k = new-restriction k := \ k →
        let u := comp-is-segal A seg-A t a b k top in
        let v := comp-is-segal A seg-A t a c k left in
        let pre := comp-is-segal A seg-A t a d k in
        let path-left := associative-is-segal extext A seg-A t a b d k top right in
        let path-right := associative-is-segal extext A seg-A t a c d k left bottom in
        let path-middle := ap (hom A a d) W face0 face1 pre commutes in
        let old-path := path-with-endpoint-comparisons W (f u) (pre face0) (pre face1) (g v) path-left path-middle path-right in
        let reverse-middle := rev W (pre face0) (pre face1) path-middle in
        let apply-reverse := ap (hom A a d) W face1 face0 pre reversed in
        let sandwich := \ (p : pre face1 = pre face0) →
          path-with-endpoint-comparisons W (g v) (pre face1) (pre face0) (f u) path-right p path-left in
        let same-path := concat (g v = f u) (rev W (f u) (g v) old-path)
          (sandwich reverse-middle) (sandwich apply-reverse)
          (reverse-path-with-endpoint-comparisons W (pre face0) (pre face1) path-middle
            (f u) path-left (g v) path-right)
          (ap (pre face1 = pre face0) (g v = f u) reverse-middle apply-reverse sandwich
            (rev (pre face1 = pre face0) apply-reverse reverse-middle
              (ap-rev (hom A a d) W face0 face1 pre commutes))) in
        ap (g v = f u) after (rev W (f u) (g v) old-path) (sandwich apply-reverse)
          (\ p → (u , (v , p))) same-path in
      is-equiv-rev-homotopy T after flipped new-restriction commute
        (is-equiv-comp T before after old-restriction (pullback-property t) swap swap-equiv)

#end transpose-representable-pullback-square

#section fibers-of-composites

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-fibers-of-composite-pullback uses (extext A seg-A z zero-z chosen-fibers)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A y w)
  : let (fiber-last , (leg-last , (path-last , _))) := chosen-fibers y w g in
    let fg := comp-is-segal A seg-A x y w f g in
    let (fiber-composite , (leg-composite , (path-composite , _))) := chosen-fibers x w fg in
    let from-zero := first (first zero-z w) in
    let last-to-zero := first (second zero-z fiber-last) in
    let composite-to-zero := first (second zero-z fiber-composite) in
    let W := hom A fiber-composite w in
    let last-null := rev (hom A fiber-last w) (comp-is-segal A seg-A fiber-last y w leg-last g)
      (comp-is-segal A seg-A fiber-last z w last-to-zero from-zero) path-last in
    let outer-top := comp-is-segal A seg-A fiber-composite x w leg-composite fg in
    let outer-zero := postcomp-is-segal A seg-A z w from-zero fiber-composite in
    let outer-data := outer-pasting-data-over-leg A seg-A fiber-composite z x y w leg-composite from-zero f g in
    let original-data := Σ (v : hom A fiber-composite z) , outer-top = outer-zero v in
    let restore : outer-data → original-data := \ (v , p) → (v , rev W (outer-zero v) outer-top p) in
    Σ ( data : left-pasting-data-over-leg A seg-A fiber-composite fiber-last x y leg-composite leg-last f) ,
      product
        (has-pullback-hom-mapping-property extext A seg-A fiber-composite fiber-last x y
          (first data) leg-composite leg-last f (second data))
        (restore (paste-left-data-over-leg extext A seg-A fiber-composite fiber-last z x y w
          last-to-zero leg-composite leg-last from-zero f g last-null data) = (composite-to-zero , path-composite))
  :=
    let (fiber-last , (leg-last , (path-last , last-pullback))) := chosen-fibers y w g in
    let fg := comp-is-segal A seg-A x y w f g in
    let (fiber-composite , (leg-composite , (path-composite , composite-pullback))) := chosen-fibers x w fg in
    let from-zero := first (first zero-z w) in
    let last-to-zero := first (second zero-z fiber-last) in
    let composite-to-zero := first (second zero-z fiber-composite) in
    let W := hom A fiber-composite w in
    let last-null := rev (hom A fiber-last w) (comp-is-segal A seg-A fiber-last y w leg-last g)
      (comp-is-segal A seg-A fiber-last z w last-to-zero from-zero) path-last in
    let outer-top := comp-is-segal A seg-A fiber-composite x w leg-composite fg in
    let outer-zero := postcomp-is-segal A seg-A z w from-zero fiber-composite in
    let outer-null := rev W outer-top (outer-zero composite-to-zero) path-composite in
    let last-transposed := transpose-representable-pullback-square extext A seg-A fiber-last y z w
      leg-last last-to-zero g from-zero path-last last-pullback in
    let outer-transposed := transpose-representable-pullback-square extext A seg-A fiber-composite x z w
      leg-composite composite-to-zero fg from-zero path-composite composite-pullback in
    let (data , (left-pullback , reconstruction)) :=
      recover-left-representable-pullback extext A seg-A fiber-composite fiber-last z x y w
        last-to-zero leg-composite leg-last from-zero f g last-null last-transposed
        (composite-to-zero , outer-null) outer-transposed in
    let outer-data := outer-pasting-data-over-leg A seg-A fiber-composite z x y w leg-composite from-zero f g in
    let original-data := Σ (v : hom A fiber-composite z) , outer-top = outer-zero v in
    let restore : outer-data → original-data := \ (v , p) → (v , rev W (outer-zero v) outer-top p) in
    let pasted := paste-left-data-over-leg extext A seg-A fiber-composite fiber-last z x y w
      last-to-zero leg-composite leg-last from-zero f g last-null data in
    let original-path := concat original-data (restore pasted) (restore (composite-to-zero , outer-null))
      (composite-to-zero , path-composite)
      (ap outer-data original-data pasted (composite-to-zero , outer-null) restore reconstruction)
      (ap (outer-top = outer-zero composite-to-zero) original-data
        (rev W (outer-zero composite-to-zero) outer-top outer-null) path-composite (\ p → (composite-to-zero , p))
        (rev-rev W outer-top (outer-zero composite-to-zero) path-composite)) in
    (data , (left-pullback , original-path))

#end fibers-of-composites
```
