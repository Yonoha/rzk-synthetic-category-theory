# A representable pullback on the chosen loops of a span

The actual right loop corner and the recovered outer square of the
span determine the remaining upper-left pullback. Its left leg is
the previously recovered comparison from the chosen loop of the
span apex. Its bottom and right legs are the two previously chosen
loop corners. This is the pullback construction in Cnossen,
Theorem 4.2.2, using Exercise 1.7.17 and Lemma 1.3.15.

```rzk
#lang rzk-1

#section span-loop-pullback

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-span-loop-pullback uses (extext A seg-A z zero-z chosen-fibers)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  : let (b , (b-leg , _)) := chosen-fibers x y f in
    let (a , _) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let loop-of-x := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers x) in
    let loop-of-y := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    let loop-of-w := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers w) in
    let (_ , (_ , (_ , ((w-to-a , _) , (y-to-a , _))))) :=
      chosen-span-loop-corners extext A seg-A z zero-z chosen-fibers x y w f g in
    let (_ , (_ , (x-to-y , _))) := chosen-span-apex-loop-corner extext A seg-A z zero-z chosen-fibers x y w f g in
    Σ ( x-to-w : hom A loop-of-x loop-of-w) ,
      Σ ( commute : comp-is-segal A seg-A loop-of-x loop-of-w a x-to-w w-to-a =
          comp-is-segal A seg-A loop-of-x loop-of-y a x-to-y y-to-a) ,
        has-pullback-hom-mapping-property extext A seg-A loop-of-x loop-of-w loop-of-y a
          x-to-w x-to-y w-to-a y-to-a commute
  :=
    let (b , (b-leg , _)) := chosen-fibers x y f in
    let (a , (a-leg , _)) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let loop-of-x := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers x) in
    let loop-of-y := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    let loop-of-w := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers w) in
    let (_ , (_ , (_ , ((w-to-a , (w-path , w-pullback)) , (y-to-a , _))))) :=
      chosen-span-loop-corners extext A seg-A z zero-z chosen-fibers x y w f g in
    let (_ , (_ , (x-to-y , (x-path , x-pullback)))) :=
      chosen-span-apex-loop-corner extext A seg-A z zero-z chosen-fibers x y w f g in
    let y-to-b := comp-is-segal A seg-A loop-of-y a b y-to-a a-leg in
    let w-to-zero := first (second zero-z loop-of-w) in
    let x-to-zero := first (second zero-z loop-of-x) in
    let zero-to-b := first (first zero-z b) in
    let right-path := rev (hom A loop-of-w b) (comp-is-segal A seg-A loop-of-w a b w-to-a a-leg)
      (zero-morphism A seg-A z zero-z loop-of-w b) w-path in
    let right-pullback := transpose-representable-pullback-square extext A seg-A loop-of-w a z b
      w-to-a w-to-zero a-leg zero-to-b w-path w-pullback in
    let outer-path := rev (hom A loop-of-x b) (comp-is-segal A seg-A loop-of-x loop-of-y b x-to-y y-to-b)
      (zero-morphism A seg-A z zero-z loop-of-x b) x-path in
    let outer-pullback := transpose-representable-pullback-square extext A seg-A loop-of-x loop-of-y z b
      x-to-y x-to-zero y-to-b zero-to-b x-path x-pullback in
    let ((x-to-w , commute) , (pullback-property , _)) :=
      recover-left-representable-pullback extext A seg-A loop-of-x loop-of-w z loop-of-y a b
        w-to-zero x-to-y w-to-a zero-to-b y-to-a a-leg right-path right-pullback
        (x-to-zero , outer-path) outer-pullback in
    (x-to-w , (commute , pullback-property))

#end span-loop-pullback
```
