# A chosen loop as a fiber of a fiber inclusion

For a chosen fiber of a map, the chosen loop of its target forms a
fiber of the resulting inclusion. This uses the comparison for the
composite from zero, transporting along the specified initial and
terminal arrows at the zero object. See Cnossen, Definitions 4.1.5
and 4.1.6 and the proof of Theorem 4.2.2.

```rzk
#lang rzk-1

#section loop-of-fiber-inclusion

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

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
    let (fiber-object , (fiber-leg , _)) := chosen-fibers x y g in
    let zero-to-source : hom A z x := first (first zero-z x) in
    let zero-to-target : hom A z y := first (first zero-z y) in
    let composite := comp-is-segal A seg-A z x y zero-to-source g in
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
      chosen-fibers-of-composite-pullback extext A seg-A z zero-z chosen-fibers z x y zero-to-source g in
    let from-composite : over-arrow composite := (lift , (path , is-pullback)) in
    let arrow-path := all-elements-equal-is-contr (hom A z y) (first zero-z y) composite zero-to-target in
    let loop-data := transport (hom A z y) over-arrow composite zero-to-target arrow-path from-composite in
    let (loop-object , (chosen-to-zero , _)) := chosen-fibers z y zero-to-target in
    let canonical-to-zero := first (second zero-z loop-object) in
    let leg-path := all-elements-equal-is-contr (hom A loop-object z) (second zero-z loop-object)
      chosen-to-zero canonical-to-zero in
    transport (hom A loop-object z) (over-leg loop-object)
      chosen-to-zero canonical-to-zero leg-path loop-data

#end loop-of-fiber-inclusion
```
