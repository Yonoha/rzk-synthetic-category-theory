# A chosen loop as a fiber of a fiber inclusion

For a specified fiber of a map, the chosen loop of its target forms a
fiber of the supplied inclusion. This uses the two actual pullbacks
for the map and the composite from zero, transporting along the
initial and terminal arrows at the zero object. The case of a chosen
fiber follows by specialization. See Cnossen, Definitions 4.1.5 and
4.1.6 and the proof of Theorem 4.2.2.

```rzk
#lang rzk-1

#section loop-of-fiber-inclusion

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-loop-is-fiber-of-supplied-fiber-inclusion uses (extext A seg-A z zero-z chosen-fibers)
  ( fiber-object x y : A)
  ( g : hom A x y)
  ( fiber-leg : hom A fiber-object x)
  ( given-path : comp-is-segal A seg-A fiber-object x y fiber-leg g =
      zero-morphism A seg-A z zero-z fiber-object y)
  ( given-pullback : is-fiber-square-with-zero-object extext A seg-A fiber-object x z y
      zero-z fiber-leg g given-path)
  : let loop-object := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    Σ ( loop-to-fiber : hom A loop-object fiber-object) ,
      Σ ( null : comp-is-segal A seg-A loop-object fiber-object x loop-to-fiber fiber-leg =
          zero-morphism A seg-A z zero-z loop-object x) ,
        is-fiber-square-with-zero-object extext A seg-A loop-object fiber-object z x
          zero-z loop-to-fiber fiber-leg null
  :=
    let zero-to-source : hom A z x := first (first zero-z x) in
    let zero-to-target : hom A z y := first (first zero-z y) in
    let composite := comp-is-segal A seg-A z x y zero-to-source g in
    let (v , (v-to-zero , (v-path , v-pullback))) := chosen-fibers z y composite in
    let fiber-zero-leg := first (second zero-z fiber-object) in
    let composite-zero-leg := first (second zero-z v) in
    let right-swapped := transpose-representable-pullback-square extext A seg-A fiber-object x z y
      fiber-leg fiber-zero-leg g zero-to-target given-path given-pullback in
    let outer-swapped := transpose-representable-pullback-square extext A seg-A v z z y
      v-to-zero composite-zero-leg composite zero-to-target v-path v-pullback in
    let right-path := rev (hom A fiber-object y) (comp-is-segal A seg-A fiber-object x y fiber-leg g)
      (zero-morphism A seg-A z zero-z fiber-object y) given-path in
    let outer-path := rev (hom A v y) (comp-is-segal A seg-A v z y v-to-zero composite)
      (zero-morphism A seg-A z zero-z v y) v-path in
    let over-leg := \ (v : A) (v-to-zero : hom A v z) →
      Σ ( lift : hom A v fiber-object) ,
        Σ ( path : comp-is-segal A seg-A v fiber-object x lift fiber-leg =
            comp-is-segal A seg-A v z x v-to-zero zero-to-source) ,
          has-pullback-hom-mapping-property extext A seg-A v fiber-object z x
            lift v-to-zero fiber-leg zero-to-source path in
    let over-arrow := \ (h : hom A z y) →
      let (v , (v-to-zero , _)) := chosen-fibers z y h in
      over-leg v v-to-zero in
    let ((lift , path) , (is-pullback , _)) :=
      recover-left-representable-pullback extext A seg-A v fiber-object z z x y
        fiber-zero-leg v-to-zero fiber-leg zero-to-target zero-to-source g right-path right-swapped
        (composite-zero-leg , outer-path) outer-swapped in
    let from-composite : over-arrow composite := (lift , (path , is-pullback)) in
    let arrow-path := all-elements-equal-is-contr (hom A z y) (first zero-z y) composite zero-to-target in
    let loop-data := transport (hom A z y) over-arrow composite zero-to-target arrow-path from-composite in
    let (loop-object , (chosen-to-zero , _)) := chosen-fibers z y zero-to-target in
    let canonical-to-zero := first (second zero-z loop-object) in
    let leg-path := all-elements-equal-is-contr (hom A loop-object z) (second zero-z loop-object)
      chosen-to-zero canonical-to-zero in
    transport (hom A loop-object z) (over-leg loop-object)
      chosen-to-zero canonical-to-zero leg-path loop-data

#def chosen-loop-is-fiber-of-fiber-inclusion uses (extext A seg-A z zero-z chosen-fibers)
  ( x y : A)
  ( g : hom A x y)
  : let (fiber-object , (fiber-leg , _)) := chosen-fibers x y g in
    let loop-object := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    Σ ( loop-to-fiber : hom A loop-object fiber-object) ,
      Σ ( null : comp-is-segal A seg-A loop-object fiber-object x loop-to-fiber fiber-leg =
          zero-morphism A seg-A z zero-z loop-object x) ,
        is-fiber-square-with-zero-object extext A seg-A loop-object fiber-object z x
          zero-z loop-to-fiber fiber-leg null
  :=
    let (fiber-object , (fiber-leg , (fiber-path , fiber-property))) := chosen-fibers x y g in
    chosen-loop-is-fiber-of-supplied-fiber-inclusion fiber-object x y g fiber-leg fiber-path fiber-property

#end loop-of-fiber-inclusion
```
