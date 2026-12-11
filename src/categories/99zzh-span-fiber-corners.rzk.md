# Chosen fiber corners of a span

For a span with two chosen fibers, form the chosen fiber of the
composite of the first fiber inclusion with the second arrow. The
same map from this object to the second fiber gives a pullback over
the span apex and exhibits a fiber of the composite from the second
fiber along the first arrow. This is the fiber corner in Cnossen,
Theorem 4.2.2, using Exercise 1.7.17 and Lemma 1.3.15.

```rzk
#lang rzk-1

#section span-fiber-corners

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-span-fiber-corners uses (extext A seg-A z zero-z chosen-fibers)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  : let (b , (b-leg , _)) := chosen-fibers x y f in
    let (c , (c-leg , _)) := chosen-fibers x w g in
    let (a , (a-leg , _)) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let c-to-y := comp-is-segal A seg-A c x y c-leg f in
    Σ ( compare : hom A a c) ,
      Σ ( compare-path : comp-is-segal A seg-A a c x compare c-leg = comp-is-segal A seg-A a b x a-leg b-leg) ,
        product
          (has-pullback-hom-mapping-property extext A seg-A a c b x compare a-leg c-leg b-leg compare-path)
          (Σ ( fiber-path : comp-is-segal A seg-A a c y compare c-to-y = zero-morphism A seg-A z zero-z a y) ,
            is-fiber-square-with-zero-object extext A seg-A a c z y zero-z compare c-to-y fiber-path)
  :=
    let (b , (b-leg , (b-path , b-pullback))) := chosen-fibers x y f in
    let (c , (c-leg , _)) := chosen-fibers x w g in
    let (a , (a-leg , _)) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let ((compare , compare-path) , (middle-pullback , _)) :=
      chosen-fibers-of-composite-pullback extext A seg-A z zero-z chosen-fibers b x w b-leg g in
    let b-to-zero := first (second zero-z b) in
    let zero-to-y := first (first zero-z y) in
    let c-to-y := comp-is-segal A seg-A c x y c-leg f in
    let a-to-zero := comp-is-segal A seg-A a b z a-leg b-to-zero in
    let swapped-middle-path := rev (hom A a x) (comp-is-segal A seg-A a c x compare c-leg)
      (comp-is-segal A seg-A a b x a-leg b-leg) compare-path in
    let b-zero-path := comp-is-segal A seg-A b z y b-to-zero zero-to-y in
    let swapped-b-path := rev (hom A b y) (comp-is-segal A seg-A b x y b-leg f) b-zero-path b-path in
    let middle-swapped := transpose-representable-pullback-square extext A seg-A a c b x
      compare a-leg c-leg b-leg compare-path middle-pullback in
    let b-swapped := transpose-representable-pullback-square extext A seg-A b x z y
      b-leg b-to-zero f zero-to-y b-path b-pullback in
    let pasted-path := horizontal-pasting-square-path extext A seg-A a b z c x y
      a-leg b-to-zero compare b-leg zero-to-y c-leg f swapped-middle-path swapped-b-path in
    let pasted-pullback := first (iff-left-outer-representable-pullbacks extext A seg-A a b z c x y
      a-leg b-to-zero compare b-leg zero-to-y c-leg f swapped-middle-path swapped-b-path b-swapped)
      middle-swapped in
    let oriented := transpose-representable-pullback-square extext A seg-A a z c y
      a-to-zero compare zero-to-y c-to-y pasted-path pasted-pullback in
    let oriented-path := rev (hom A a y) (comp-is-segal A seg-A a z y a-to-zero zero-to-y)
      (comp-is-segal A seg-A a c y compare c-to-y) pasted-path in
    let over-zero-leg := \ (k : hom A a z) →
      Σ ( path : comp-is-segal A seg-A a c y compare c-to-y = comp-is-segal A seg-A a z y k zero-to-y) ,
        has-pullback-hom-mapping-property extext A seg-A a c z y compare k c-to-y zero-to-y path in
    let canonical-leg := first (second zero-z a) in
    let choose-path := all-elements-equal-is-contr (hom A a z) (second zero-z a) a-to-zero canonical-leg in
    let fiber-over-other-side := transport (hom A a z) over-zero-leg a-to-zero canonical-leg
      choose-path (oriented-path , oriented) in
    (compare , (compare-path , (middle-pullback , fiber-over-other-side)))

#end span-fiber-corners
```
