# Recovering the left representable pullback square

A right pullback identifies the two types of cone data over a fixed
lower leg. Inverting that comparison recovers a left square from an
outer one, with its original upper arrow and commutativity path as
the pasted result. Horizontal cancellation gives the left pullback
property. This is the construction used with fibers in Cnossen,
Theorem 4.2.2, via Exercise 1.7.17 and Lemma 1.3.15.

```rzk
#lang rzk-1

#section recover-left-pullback-square

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables a b c d e w : A
#variable g : hom A b c
#variable l : hom A a d
#variable m : hom A b e
#variable r : hom A c w
#variable h : hom A d e
#variable i : hom A e w
#variable q : comp-is-segal A seg-A b c w g r = comp-is-segal A seg-A b e w m i

#def left-pasting-data-over-leg uses (A seg-A a b d e l m h)
  : U
  := fib (hom A a b) (hom A a e) (postcomp-is-segal A seg-A b e m a)
      (comp-is-segal A seg-A a d e l h)

#def outer-pasting-data-over-leg uses (A seg-A a c d e w l r h i)
  : U
  := fib (hom A a c) (hom A a w) (postcomp-is-segal A seg-A c w r a)
      (comp-is-segal A seg-A a d w l (comp-is-segal A seg-A d e w h i))

#def map-left-pasting-data-over-leg uses (extext A seg-A a b c d e w g l m r h i q)
  ( left-data : left-pasting-data-over-leg)
  : outer-pasting-data-over-leg
  := second (map-left-to-outer-pasting-cones extext A seg-A b c d e w g m r h i q a (l , left-data))

#def is-equiv-map-left-pasting-data-over-leg uses (extext A seg-A a b c d e w g l m r h i q)
  ( right-pullback : has-pullback-hom-mapping-property extext A seg-A b c e w g m r i q)
  : is-equiv left-pasting-data-over-leg outer-pasting-data-over-leg map-left-pasting-data-over-leg
  :=
    let D := hom A a d in
    let before := \ (v : D) → fib (hom A a b) (hom A a e) (postcomp-is-segal A seg-A b e m a)
      (comp-is-segal A seg-A a d e v h) in
    let after := \ (v : D) → fib (hom A a c) (hom A a w) (postcomp-is-segal A seg-A c w r a)
      (comp-is-segal A seg-A a d w v (comp-is-segal A seg-A d e w h i)) in
    let compare := map-left-to-outer-pasting-cones extext A seg-A b c d e w g m r h i q a in
    is-equiv-fiberwise-is-equiv-total D before after
      (\ v data → second (compare (v , data)))
      (is-equiv-map-left-to-outer-pasting-cones extext A seg-A b c d e w g m r h i q a right-pullback) l

#def paste-left-data-over-leg uses (extext A seg-A a b c d e w g l m r h i q)
  ( (f , p) : left-pasting-data-over-leg)
  : outer-pasting-data-over-leg
  :=
    (comp-is-segal A seg-A a b c f g , horizontal-pasting-square-path extext A seg-A a b c d e w f g l m r h i p q)

#def paste-left-data-agrees-with-cone-comparison uses (extext A seg-A a b c d e w g l m r h i q)
  ( (f , p) : left-pasting-data-over-leg)
  : paste-left-data-over-leg (f , p) = map-left-pasting-data-over-leg (f , p)
  :=
    let W := hom A a w in
    let E := hom A a e in
    let Wb := hom A b w in
    let fg := comp-is-segal A seg-A a b c f g in
    let gr := comp-is-segal A seg-A b c w g r in
    let mi := comp-is-segal A seg-A b e w m i in
    let fm := comp-is-segal A seg-A a b e f m in
    let lh := comp-is-segal A seg-A a d e l h in
    let pre-f := comp-is-segal A seg-A a b w f in
    let post-i := postcomp-is-segal A seg-A e w i a in
    let start := postcomp-is-segal A seg-A c w r a fg in
    let finish := comp-is-segal A seg-A a d w l (comp-is-segal A seg-A d e w h i) in
    let k1 := associative-is-segal extext A seg-A a b c w f g r in
    let k2 := ap Wb W gr mi pre-f q in
    let k3 := rev-associative-is-segal extext A seg-A a b e w f m i in
    let k4 := ap E W fm lh post-i p in
    let k5 := associative-is-segal extext A seg-A a d e w l h i in
    let prefix := triple-concat W start (pre-f gr) (pre-f mi) (post-i fm) k1 k2 k3 in
    let suffix := concat W (post-i fm) (post-i lh) finish k4 k5 in
    let pasted := quintuple-concat W start (pre-f gr) (pre-f mi) (post-i fm) (post-i lh) finish k1 k2 k3 k4 k5 in
    let grouped := concat W start (post-i fm) finish prefix suffix in
    let mapped := concat W start (post-i lh) finish
      (concat W start (post-i fm) (post-i lh) prefix k4) k5 in
    let same-path := concat (start = finish) pasted grouped mapped
      (rev (start = finish) grouped pasted
        (reassociate-triple-with-tail W start (pre-f gr) (pre-f mi) (post-i fm) finish k1 k2 k3 suffix))
      (rev-associative-concat W start (post-i fm) (post-i lh) finish prefix k4 k5) in
    ap (start = finish) outer-pasting-data-over-leg pasted mapped (\ path → (fg , path)) same-path

#def is-outer-representable-pullback-data uses (extext A seg-A a c d e w l r h i)
  ( (outer-arrow , outer-path) : outer-pasting-data-over-leg)
  : U
  := has-pullback-hom-mapping-property extext A seg-A a c d w outer-arrow l r
      (comp-is-segal A seg-A d e w h i) outer-path

#def recover-left-representable-pullback uses (extext A seg-A a b c d e w g l m r h i q)
  ( right-pullback : has-pullback-hom-mapping-property extext A seg-A b c e w g m r i q)
  ( outer-data : outer-pasting-data-over-leg)
  ( outer-pullback : is-outer-representable-pullback-data outer-data)
  : Σ ( left-data : left-pasting-data-over-leg) ,
      product
        (has-pullback-hom-mapping-property extext A seg-A a b d e (first left-data) l m h (second left-data))
        (paste-left-data-over-leg left-data = outer-data)
  :=
    let (choose , section-law) := has-section-is-equiv left-pasting-data-over-leg outer-pasting-data-over-leg
      map-left-pasting-data-over-leg (is-equiv-map-left-pasting-data-over-leg right-pullback) in
    let left-data := choose outer-data in
    let reconstruction := concat outer-pasting-data-over-leg
      (paste-left-data-over-leg left-data) (map-left-pasting-data-over-leg left-data) outer-data
      (paste-left-data-agrees-with-cone-comparison left-data) (section-law outer-data) in
    let reconstructed-outer-pullback := transport outer-pasting-data-over-leg is-outer-representable-pullback-data
      outer-data (paste-left-data-over-leg left-data)
      (rev outer-pasting-data-over-leg (paste-left-data-over-leg left-data) outer-data reconstruction) outer-pullback in
    let cancel := second (iff-left-outer-representable-pullbacks extext A seg-A a b c d e w
      (first left-data) g l m r h i (second left-data) q right-pullback) in
    (left-data , (cancel reconstructed-outer-pullback , reconstruction))

#end recover-left-pullback-square
```
