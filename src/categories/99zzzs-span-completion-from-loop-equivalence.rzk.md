# Pullback completions of spans from a chosen loop equivalence

Map the supplied span by the actual loop function, use the chosen
loop-span pullback, and lift that whole square along the given
equivalence. The result includes both arrows and the specified
commutation path, along with the chosen comparison to the actual
looped square. This is the existence step in Cnossen's proof of
Theorem 4.2.2, using Definition 1.3.13 and Definition 4.1.5.

```rzk
#lang rzk-1

#section span-completion-from-loop-equivalence

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable loop-equiv : is-equiv A A
  (\ (x : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x))

#def chosen-span-pullback-completion-from-loop-equivalence
  uses (funext extext A seg-A z zero-z fibers loop-equiv)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let p := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let span-image := span-cocone-data A seg-A (O x) (O y) (O w) (ap-hom A A O x y f) (ap-hom A A O x w g) in
    let actual : span-image a := (dw , (dy , p)) in
    Σ (v : A) , Σ (matching : O v = a) ,
      Σ (c : span-cocone-data A seg-A x y w f g v) ,
        product
          (ap-span-cocone A A seg-A seg-A O x y w f g v c =
            transport A span-image a (O v) (rev A (O v) a matching) actual)
          (is-pullback-span-cocone A seg-A x y w f g extext v c)
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let (p , proof) := actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext in
    lift-pullback-span-cocone extext A A seg-A seg-A O loop-equiv x y w f g a (dw , (dy , p)) proof

#end span-completion-from-loop-equivalence
```
