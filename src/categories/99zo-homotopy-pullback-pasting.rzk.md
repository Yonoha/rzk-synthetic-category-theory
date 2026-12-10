# Horizontal pasting for homotopy pullbacks

For two adjacent squares of types, the comparison for the outer rectangle
factors through the comparison for the left square. The other factor is
base change of the right square's comparison on vertical fibers. Its path
coordinate is the right square's path followed by the image of the left
square's path. We use the total-fiber comparison from sHoTT to show this
factor is an equivalence when the right square is homotopy cartesian. This
is the type-level calculation for Cnossen, *Stable Homotopy Theory and
Higher Algebra*, Exercise 1.7.17 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section horizontal-homotopy-pullback-pasting

#variables A B C D E W : U
#variable top-left : A → B
#variable top-right : B → C
#variable left : A → D
#variable middle : B → E
#variable right : C → W
#variable bottom-left : D → E
#variable bottom-right : E → W
#variable left-path : (a : A) → middle (top-left a) = bottom-left (left a)
#variable right-path : (b : B) → right (top-right b) = bottom-right (middle b)

#def left-pasting-homotopy-pullback uses (B D E middle bottom-left)
  : U
  := Σ (d : D) , fib B E middle (bottom-left d)

#def outer-pasting-homotopy-pullback uses (C D E W right bottom-left bottom-right)
  : U
  := Σ (d : D) , fib C W right (bottom-right (bottom-left d))

#def left-pasting-homotopy-pullback-comparison uses (A B D E top-left left middle bottom-left left-path)
  : A → left-pasting-homotopy-pullback
  := \ a → (left a , (top-left a , left-path a))

#def outer-pasting-homotopy-pullback-comparison
  uses (A B C D E W top-left top-right left middle right bottom-left bottom-right left-path right-path)
  : A → outer-pasting-homotopy-pullback
  := \ a →
    (left a , (top-right (top-left a) ,
      concat W (right (top-right (top-left a))) (bottom-right (middle (top-left a)))
        (bottom-right (bottom-left (left a))) (right-path (top-left a))
        (ap E W (middle (top-left a)) (bottom-left (left a)) bottom-right (left-path a))))

#def change-right-pasting-homotopy-pullback
  uses (B C D E W top-right middle right bottom-left bottom-right right-path)
  : left-pasting-homotopy-pullback → outer-pasting-homotopy-pullback
  := total-map D (\ d → fib B E middle (bottom-left d))
      (\ d → fib C W right (bottom-right (bottom-left d)))
      (\ d → map-vertical-fibs-comm-square W C right E bottom-right B top-right middle right-path (bottom-left d))

#def factor-outer-pasting-homotopy-pullback-comparison
  uses (A B C D E W top-left top-right left middle right bottom-left bottom-right left-path right-path)
  ( a : A)
  : outer-pasting-homotopy-pullback-comparison a =
      change-right-pasting-homotopy-pullback (left-pasting-homotopy-pullback-comparison a)
  := refl

#def is-equiv-change-right-pasting-homotopy-pullback
  uses (B C D E W top-right middle right bottom-left bottom-right right-path)
  ( right-cartesian : is-equiv B (relative-product W C right E bottom-right)
      (gap-map-comm-square W C right E bottom-right B top-right middle right-path))
  : is-equiv left-pasting-homotopy-pullback outer-pasting-homotopy-pullback
      change-right-pasting-homotopy-pullback
  :=
    is-equiv-total-is-equiv-fiberwise D
      (\ d → fib B E middle (bottom-left d))
      (\ d → fib C W right (bottom-right (bottom-left d)))
      (\ d → map-vertical-fibs-comm-square W C right E bottom-right B top-right middle right-path (bottom-left d))
      (\ d →
        let e := bottom-left d in
        let targets := fib C W right (bottom-right e) in
        let fiber-map := map-vertical-fibs-comm-square W C right E bottom-right B top-right middle right-path e in
        is-equiv-is-contr-map (fib B E middle e) targets fiber-map
          (\ (c , p) →
            is-contr-equiv-is-contr
              (tot-fib-comm-square W C right E bottom-right B top-right middle right-path ((c , e) , p))
              (fib (fib B E middle e) targets fiber-map (c , p))
              (equiv-fib-vertical-fibs-tot-fib-comm-square W C right E bottom-right B top-right middle right-path c e p)
              (is-contr-map-is-equiv B (relative-product W C right E bottom-right)
                (gap-map-comm-square W C right E bottom-right B top-right middle right-path)
                right-cartesian ((c , e) , p))))

#def iff-is-equiv-left-outer-pasting-homotopy-pullback-comparison
  uses (A B C D E W top-left top-right left middle right bottom-left bottom-right left-path right-path)
  ( right-cartesian : is-equiv B (relative-product W C right E bottom-right)
      (gap-map-comm-square W C right E bottom-right B top-right middle right-path))
  : product
      (is-equiv A left-pasting-homotopy-pullback left-pasting-homotopy-pullback-comparison →
        is-equiv A outer-pasting-homotopy-pullback outer-pasting-homotopy-pullback-comparison)
      (is-equiv A outer-pasting-homotopy-pullback outer-pasting-homotopy-pullback-comparison →
        is-equiv A left-pasting-homotopy-pullback left-pasting-homotopy-pullback-comparison)
  :=
    let change-equiv := is-equiv-change-right-pasting-homotopy-pullback right-cartesian in
    ( (\ left-equiv → is-equiv-comp A left-pasting-homotopy-pullback outer-pasting-homotopy-pullback
        left-pasting-homotopy-pullback-comparison left-equiv change-right-pasting-homotopy-pullback change-equiv)
    , (\ outer-equiv → is-equiv-right-factor A left-pasting-homotopy-pullback outer-pasting-homotopy-pullback
        left-pasting-homotopy-pullback-comparison change-right-pasting-homotopy-pullback change-equiv outer-equiv))

#end horizontal-homotopy-pullback-pasting
```
