# The pentagon for the chosen Segal associator

Each bracketing of a fourfold composite has a comparison path to the
long edge of an actual four-simplex. The three unwhiskered associators
compare the pairs of paths given by tetrahedral faces. The other two
use the same face comparison followed by whiskering. Both routes
compose to the path through the common long edge.

The proof uses the tetrahedron construction of Riehl–Shulman,
Proposition 5.9, and supplies the associativity coherence needed for
horizontal pasting in Cnossen, Exercise 1.7.17 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def concat-zig-zags-through-common-target
  ( H : U)
  ( a b c d : H)
  ( p : a = d)
  ( q : b = d)
  ( r : c = d)
  : concat H a b c (zig-zag-concat H a d b p q) (zig-zag-concat H b d c q r) =
      zig-zag-concat H a d c p r
  :=
    let goal := \ (b' c' : H) (q' : b' = d) (r' : c' = d) →
      concat H a b' c' (zig-zag-concat H a d b' p q') (zig-zag-concat H b' d c' q' r') =
        zig-zag-concat H a d c' p r' in
    let at-refl := ind-path-end H d (\ b' q' → goal b' d q' refl) refl b q in
    ind-path-end H d (\ c' r' → goal b c' q r') at-refl c r

#def zig-zag-with-shared-suffix
  ( H : U)
  ( a b c d : H)
  ( p : a = c)
  ( q : b = c)
  ( s : c = d)
  : zig-zag-concat H a d b (concat' H a c d p s) (concat' H b c d q s) =
      zig-zag-concat H a c b p q
  :=
    let goal := \ (a' b' : H) (p' : a' = c) (q' : b' = c) →
      zig-zag-concat H a' d b' (concat' H a' c d p' s) (concat' H b' c d q' s) =
        zig-zag-concat H a' c b' p' q' in
    let at-refl := \ (v : H) (qv : v = c) →
      ind-path-end H c (\ b' q' → goal c b' refl q')
        (right-inverse-concat H c d s) v qv in
    ind-path-end H c (\ a' p' → (v : H) → (qv : v = c) → goal a' v p' qv) at-refl a p b q

#def ap-zig-zag-with-shared-suffix
  ( H K : U)
  ( a b c : H)
  ( F : H → K)
  ( p : a = c)
  ( q : b = c)
  ( d : K)
  ( s : F c = d)
  : ap H K a b F (zig-zag-concat H a c b p q) =
      zig-zag-concat K (F a) d (F b)
        (concat' K (F a) (F c) d (ap H K a c F p) s)
        (concat' K (F b) (F c) d (ap H K b c F q) s)
  :=
    let fp := ap H K a c F p in
    let fq := ap H K b c F q in
    let initial := zig-zag-concat K (F a) (F c) (F b) fp fq in
    let with-suffix := zig-zag-concat K (F a) d (F b)
      (concat' K (F a) (F c) d fp s) (concat' K (F b) (F c) d fq s) in
    concat (F a = F b) (ap H K a b F (zig-zag-concat H a c b p q)) initial with-suffix
      (ap-zig-zag-concat H K a c b F p q)
      (rev (F a = F b) with-suffix initial
        (zig-zag-with-shared-suffix K (F a) (F b) (F c) d fp fq s))

#section segal-associator-pentagon

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables a b c d e : A
#variable f : hom A a b
#variable g : hom A b c
#variable h : hom A c d
#variable k : hom A d e

#def fourfold-left-association uses (A seg-A a b c d e f g h k)
  : hom A a e
  := comp-is-segal A seg-A a d e (spine-left-bracketing A seg-A a b c d f g h) k

#def fourfold-right-association uses (A seg-A a b c d e f g h k)
  : hom A a e
  := comp-is-segal A seg-A a b e f (spine-right-bracketing A seg-A b c d e g h k)

#def segal-pentagon-short-path uses (extext A seg-A a b c d e f g h k)
  : fourfold-left-association = fourfold-right-association
  :=
    let fg := comp-is-segal A seg-A a b c f g in
    let hk := comp-is-segal A seg-A c d e h k in
    let paired := comp-is-segal A seg-A a c e fg hk in
    concat (hom A a e) fourfold-left-association paired fourfold-right-association
      (associative-is-segal extext A seg-A a c d e fg h k)
      (associative-is-segal extext A seg-A a b c e f g hk)

#def segal-pentagon-long-path uses (extext A seg-A a b c d e f g h k)
  : fourfold-left-association = fourfold-right-association
  :=
    let H := hom A a e in
    let gh := comp-is-segal A seg-A b c d g h in
    let post-k := \ (u : hom A a d) → comp-is-segal A seg-A a d e u k in
    let pre-f := comp-is-segal A seg-A a b e f in
    let p := spine-left-bracketing A seg-A a b c d f g h in
    let q := spine-right-bracketing A seg-A a b c d f g h in
    let r := spine-left-bracketing A seg-A b c d e g h k in
    let s := spine-right-bracketing A seg-A b c d e g h k in
    triple-concat H fourfold-left-association (post-k q) (pre-f r) fourfold-right-association
      (ap (hom A a d) H p q post-k (associative-is-segal extext A seg-A a b c d f g h))
      (associative-is-segal extext A seg-A a b d e f gh k)
      (ap (hom A b e) H r s pre-f (associative-is-segal extext A seg-A b c d e g h k))

#def segal-associator-pentagon uses (extext A seg-A a b c d e f g h k)
  : segal-pentagon-short-path = segal-pentagon-long-path
  :=
    let T := four-simplex-on-spine-is-segal extext A seg-A a b c d e f g h k in
    let H := hom A a e in
    let e02 : hom A a c := \ t → T (((t , t) , 0₂) , 0₂) in
    let e13 : hom A b d := \ t → T (((1₂ , t) , t) , 0₂) in
    let e24 : hom A c e := \ t → T (((1₂ , 1₂) , t) , t) in
    let e03 : hom A a d := \ t → T (((t , t) , t) , 0₂) in
    let e14 : hom A b e := \ t → T (((1₂ , t) , t) , t) in
    let e04 : H := \ t → T (((t , t) , t) , t) in
    let T0123 : tetrahedra-on-spine A a b c d f g h := \ ((t , s) , r) → T (((t , s) , r) , 0₂) in
    let T1234 : tetrahedra-on-spine A b c d e g h k := \ ((t , s) , r) → T (((1₂ , t) , s) , r) in
    let T0134 : tetrahedra-on-spine A a b d e f e13 k := \ ((t , s) , r) → T (((t , s) , s) , r) in
    let T0234 : tetrahedra-on-spine A a c d e e02 h k := \ ((t , s) , r) → T (((t , t) , s) , r) in
    let T0124 : tetrahedra-on-spine A a b c e f g e24 := \ ((t , s) , r) → T (((t , s) , r) , r) in
    let fg := comp-is-segal A seg-A a b c f g in
    let gh := comp-is-segal A seg-A b c d g h in
    let hk := comp-is-segal A seg-A c d e h k in
    let pfg := compare-composite-with-triangle A seg-A a b c f g f g refl refl e02
      (\ (t , s) → T (((t , s) , 0₂) , 0₂)) in
    let pgh := compare-composite-with-triangle A seg-A b c d g h g h refl refl e13
      (\ (t , s) → T (((1₂ , t) , s) , 0₂)) in
    let phk := compare-composite-with-triangle A seg-A c d e h k h k refl refl e24
      (\ (t , s) → T (((1₂ , 1₂) , t) , s)) in
    let fg-h := spine-left-bracketing A seg-A a b c d f g h in
    let f-gh := spine-right-bracketing A seg-A a b c d f g h in
    let gh-k := spine-left-bracketing A seg-A b c d e g h k in
    let g-hk := spine-right-bracketing A seg-A b c d e g h k in
    let c-fg-h := compare-left-bracketing-to-tetrahedron A seg-A a b c d f g h T0123 f g h refl refl refl in
    let c-f-gh := compare-right-bracketing-to-tetrahedron A seg-A a b c d f g h T0123 f g h refl refl refl in
    let c-gh-k := compare-left-bracketing-to-tetrahedron A seg-A b c d e g h k T1234 g h k refl refl refl in
    let c-g-hk := compare-right-bracketing-to-tetrahedron A seg-A b c d e g h k T1234 g h k refl refl refl in
    let post-k := \ (u : hom A a d) → comp-is-segal A seg-A a d e u k in
    let pre-f := comp-is-segal A seg-A a b e f in
    let leftmost := fourfold-left-association in
    let paired := comp-is-segal A seg-A a c e fg hk in
    let rightmost := fourfold-right-association in
    let mid-left := post-k f-gh in
    let mid-right := pre-f gh-k in
    let face034 : hom2 A a d e e03 k e04 := \ (t , s) → T (((t , t) , t) , s) in
    let face014 : hom2 A a b e f e14 e04 := \ (t , s) → T (((t , s) , s) , s) in
    let cmp-left :=
      compare-composite-with-triangle A seg-A a d e fg-h k e03 k c-fg-h refl e04 face034 in
    let cmp-paired :=
      compare-composite-with-triangle A seg-A a c e fg hk e02 e24 pfg phk e04
        (\ (t , s) → T (((t , t) , s) , s)) in
    let cmp-right :=
      compare-composite-with-triangle A seg-A a b e f g-hk f e14 refl c-g-hk e04 face014 in
    let cmp-mid-left :=
      compare-composite-with-triangle A seg-A a d e f-gh k e03 k c-f-gh refl e04 face034 in
    let cmp-mid-right :=
      compare-composite-with-triangle A seg-A a b e f gh-k f e14 refl c-gh-k e04 face014 in
    let short-first := associative-is-segal extext A seg-A a c d e fg h k in
    let short-second := associative-is-segal extext A seg-A a b c e f g hk in
    let long-first := ap (hom A a d) H fg-h f-gh post-k (associative-is-segal extext A seg-A a b c d f g h) in
    let long-second := associative-is-segal extext A seg-A a b d e f gh k in
    let long-third := ap (hom A b e) H gh-k g-hk pre-f (associative-is-segal extext A seg-A b c d e g h k) in
    let short-first-zig := zig-zag-concat H leftmost e04 paired cmp-left cmp-paired in
    let short-second-zig := zig-zag-concat H paired e04 rightmost cmp-paired cmp-right in
    let long-first-zig := zig-zag-concat H leftmost e04 mid-left cmp-left cmp-mid-left in
    let long-second-zig := zig-zag-concat H mid-left e04 mid-right cmp-mid-left cmp-mid-right in
    let long-third-zig := zig-zag-concat H mid-right e04 rightmost cmp-mid-right cmp-right in
    let short-first-eq : short-first = short-first-zig :=
      associator-via-tetrahedron-with-spine-comparisons A seg-A a c d e e02 h k T0234 extext fg h k pfg refl refl in
    let short-second-eq : short-second = short-second-zig :=
      associator-via-tetrahedron-with-spine-comparisons A seg-A a b c e f g e24 T0124 extext f g hk refl refl phk in
    let long-second-eq : long-second = long-second-zig :=
      associator-via-tetrahedron-with-spine-comparisons A seg-A a b d e f e13 k T0134 extext f gh k refl pgh refl in
    let long-first-eq : long-first = long-first-zig :=
      let trace := zig-zag-concat (hom A a d) fg-h e03 f-gh c-fg-h c-f-gh in
      let assoc := associative-is-segal extext A seg-A a b c d f g h in
      concat (leftmost = mid-left) long-first (ap (hom A a d) H fg-h f-gh post-k trace) long-first-zig
        (ap (fg-h = f-gh) (leftmost = mid-left) assoc trace (ap (hom A a d) H fg-h f-gh post-k)
          (associator-via-tetrahedron-with-spine-comparisons A seg-A a b c d f g h T0123 extext f g h refl refl refl))
        (ap-zig-zag-with-shared-suffix (hom A a d) H fg-h f-gh e03 post-k c-fg-h c-f-gh e04
          (uniqueness-comp-is-segal A seg-A a d e e03 k e04 face034)) in
    let long-third-eq : long-third = long-third-zig :=
      let trace := zig-zag-concat (hom A b e) gh-k e14 g-hk c-gh-k c-g-hk in
      let assoc := associative-is-segal extext A seg-A b c d e g h k in
      concat (mid-right = rightmost) long-third (ap (hom A b e) H gh-k g-hk pre-f trace) long-third-zig
        (ap (gh-k = g-hk) (mid-right = rightmost) assoc trace (ap (hom A b e) H gh-k g-hk pre-f)
          (associator-via-tetrahedron-with-spine-comparisons A seg-A b c d e g h k T1234 extext g h k refl refl refl))
        (ap-zig-zag-with-shared-suffix (hom A b e) H gh-k g-hk e14 pre-f c-gh-k c-g-hk e04
          (uniqueness-comp-is-segal A seg-A a b e f e14 e04 face014)) in
    let through-long-edge := zig-zag-concat H leftmost e04 rightmost cmp-left cmp-right in
    let short-via-diagonal : segal-pentagon-short-path = through-long-edge :=
      triple-concat (leftmost = rightmost) segal-pentagon-short-path
        (concat H leftmost paired rightmost short-first-zig short-second)
        (concat H leftmost paired rightmost short-first-zig short-second-zig) through-long-edge
        (concat-eq-left H leftmost paired rightmost short-first short-first-zig short-first-eq short-second)
        (concat-eq-right H leftmost paired rightmost short-first-zig short-second short-second-zig short-second-eq)
        (concat-zig-zags-through-common-target H leftmost paired rightmost e04 cmp-left cmp-paired cmp-right) in
    let long-with-zig-zags := triple-concat H leftmost mid-left mid-right rightmost
      long-first-zig long-second-zig long-third-zig in
    let long-normalized : segal-pentagon-long-path = long-with-zig-zags :=
      triple-concat (leftmost = rightmost) segal-pentagon-long-path
        (triple-concat H leftmost mid-left mid-right rightmost long-first-zig long-second long-third)
        (triple-concat H leftmost mid-left mid-right rightmost long-first-zig long-second-zig long-third)
        long-with-zig-zags
        (triple-concat-eq-first H leftmost mid-left mid-right rightmost long-first long-first-zig
          long-second long-third long-first-eq)
        (triple-concat-eq-second H leftmost mid-left mid-right rightmost long-first-zig
          long-second long-second-zig long-third long-second-eq)
        (ap (mid-right = rightmost) (leftmost = rightmost) long-third long-third-zig
          (triple-concat H leftmost mid-left mid-right rightmost long-first-zig long-second-zig) long-third-eq) in
    let end-zig := zig-zag-concat H mid-left e04 rightmost cmp-mid-left cmp-right in
    let long-via-diagonal : segal-pentagon-long-path = through-long-edge :=
      triple-concat (leftmost = rightmost) segal-pentagon-long-path long-with-zig-zags
        (concat H leftmost mid-left rightmost long-first-zig end-zig) through-long-edge
        long-normalized
        (concat-eq-right H leftmost mid-left rightmost long-first-zig
          (concat H mid-left mid-right rightmost long-second-zig long-third-zig) end-zig
          (concat-zig-zags-through-common-target H mid-left mid-right rightmost e04 cmp-mid-left cmp-mid-right cmp-right))
        (concat-zig-zags-through-common-target H leftmost mid-left rightmost e04 cmp-left cmp-mid-left cmp-right) in
    zig-zag-concat (leftmost = rightmost) segal-pentagon-short-path through-long-edge
      segal-pentagon-long-path short-via-diagonal long-via-diagonal

#end segal-associator-pentagon
```
