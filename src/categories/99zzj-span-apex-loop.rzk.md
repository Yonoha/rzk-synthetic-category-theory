# The left loop corners of the span construction

Pasting the loop corner over the second selected fiber with the
middle pullback exhibits the resulting composite as a fiber of
the first fiber inclusion. The chosen loop square of the span
apex then gives a fiber of this same composite. This uses the
actual paste and the fixed-leg inverse in Cnossen's Theorem 4.2.2
argument, via Exercise 1.7.17 and Lemma 1.3.15.

```rzk
#lang rzk-1

#section span-apex-loop-corner

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-span-apex-loop-corner uses (extext A seg-A z zero-z chosen-fibers)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  : let (b , (b-leg , _)) := chosen-fibers x y f in
    let (a , (a-leg , _)) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let (_ , (_ , (_ , (_ , (y-to-a , _))))) :=
      chosen-span-loop-corners extext A seg-A z zero-z chosen-fibers x y w f g in
    let loop-of-x := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers x) in
    let loop-of-y := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    let y-to-b := comp-is-segal A seg-A loop-of-y a b y-to-a a-leg in
    Σ ( y-path : comp-is-segal A seg-A loop-of-y b x y-to-b b-leg =
        zero-morphism A seg-A z zero-z loop-of-y x) ,
      product (is-fiber-square-with-zero-object extext A seg-A loop-of-y b z x zero-z y-to-b b-leg y-path)
        (Σ ( x-to-y : hom A loop-of-x loop-of-y) ,
          Σ ( x-path : comp-is-segal A seg-A loop-of-x loop-of-y b x-to-y y-to-b =
              zero-morphism A seg-A z zero-z loop-of-x b) ,
            is-fiber-square-with-zero-object extext A seg-A loop-of-x loop-of-y z b zero-z x-to-y y-to-b x-path)
  :=
    let (b , (b-leg , _)) := chosen-fibers x y f in
    let (c , (c-leg , _)) := chosen-fibers x w g in
    let (a , (a-leg , _)) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let (loop-of-x , (x-loop-path , x-loop-pullback)) :=
      chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers x in
    let loop-of-y := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    let (compare , (compare-path , (middle-pullback , (_ , (y-to-a , (y-to-a-path , y-to-a-pullback)))))) :=
      chosen-span-loop-corners extext A seg-A z zero-z chosen-fibers x y w f g in
    let y-to-zero := first (second zero-z loop-of-y) in
    let x-to-zero := first (second zero-z loop-of-x) in
    let zero-to-c := first (first zero-z c) in
    let zero-to-b := first (first zero-z b) in
    let zero-to-x := first (first zero-z x) in
    let c-composite := comp-is-segal A seg-A z c x zero-to-c c-leg in
    let b-composite := comp-is-segal A seg-A z b x zero-to-b b-leg in
    let middle-path := rev (hom A a x) (comp-is-segal A seg-A a c x compare c-leg)
      (comp-is-segal A seg-A a b x a-leg b-leg) compare-path in
    let middle-transposed := transpose-representable-pullback-square extext A seg-A a c b x
      compare a-leg c-leg b-leg compare-path middle-pullback in
    let y-to-b := comp-is-segal A seg-A loop-of-y a b y-to-a a-leg in
    let pasted-path := horizontal-pasting-square-path extext A seg-A loop-of-y a b z c x
      y-to-a a-leg y-to-zero compare b-leg zero-to-c c-leg y-to-a-path middle-path in
    let pasted-pullback := first (iff-left-outer-representable-pullbacks extext A seg-A loop-of-y a b z c x
      y-to-a a-leg y-to-zero compare b-leg zero-to-c c-leg y-to-a-path middle-path middle-transposed) y-to-a-pullback in
    let over-bottom := \ (bottom : hom A z x) →
      Σ ( path : comp-is-segal A seg-A loop-of-y b x y-to-b b-leg =
          comp-is-segal A seg-A loop-of-y z x y-to-zero bottom) ,
        has-pullback-hom-mapping-property extext A seg-A loop-of-y b z x y-to-b y-to-zero b-leg bottom path in
    let y-choice := all-elements-equal-is-contr (hom A z x) (first zero-z x) c-composite zero-to-x in
    let (y-path , y-pullback) := transport (hom A z x) over-bottom c-composite zero-to-x y-choice
      (pasted-path , pasted-pullback) in
    let y-transposed-path := rev (hom A loop-of-y x) (comp-is-segal A seg-A loop-of-y b x y-to-b b-leg)
      (zero-morphism A seg-A z zero-z loop-of-y x) y-path in
    let y-transposed := transpose-representable-pullback-square extext A seg-A loop-of-y b z x
      y-to-b y-to-zero b-leg zero-to-x y-path y-pullback in
    let loop-over-bottom := \ (bottom : hom A z x) →
      Σ ( path : zero-morphism A seg-A z zero-z loop-of-x x =
          comp-is-segal A seg-A loop-of-x z x x-to-zero bottom) ,
        has-pullback-hom-mapping-property extext A seg-A loop-of-x z z x x-to-zero x-to-zero zero-to-x bottom path in
    let x-choice := all-elements-equal-is-contr (hom A z x) (first zero-z x) zero-to-x b-composite in
    let (outer-path , outer-pullback) := transport (hom A z x) loop-over-bottom zero-to-x b-composite x-choice
      (x-loop-path , x-loop-pullback) in
    let ((x-to-y , x-path) , (x-pullback , _)) := recover-left-representable-pullback
      extext A seg-A loop-of-x loop-of-y z z b x y-to-zero x-to-zero y-to-b zero-to-x zero-to-b b-leg
      y-transposed-path y-transposed (x-to-zero , outer-path) outer-pullback in
    (y-path , (y-pullback , (x-to-y , (x-path , x-pullback))))

#end span-apex-loop-corner
```
