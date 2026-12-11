# The two chosen loop corners of a span

The two fiber sequences meeting the chosen mixed fiber of a span
give loop corners with the same middle object. The first comes from
its defining fiber sequence. The second uses the supplied fiber
sequence through the comparison to the other selected fiber. This
uses Cnossen, Definitions 4.1.5 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section span-loop-corners

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable chosen-fibers : has-chosen-fibers extext A seg-A z zero-z

#def chosen-span-loop-corners uses (extext A seg-A z zero-z chosen-fibers)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  : let (b , (b-leg , _)) := chosen-fibers x y f in
    let (c , (c-leg , _)) := chosen-fibers x w g in
    let (a , (a-leg , _)) := chosen-fibers b w (comp-is-segal A seg-A b x w b-leg g) in
    let loop-of-w := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers w) in
    let loop-of-y := first (chosen-loop-square-from-fibers extext A seg-A z zero-z chosen-fibers y) in
    Σ ( compare : hom A a c) ,
      Σ ( compare-path : comp-is-segal A seg-A a c x compare c-leg = comp-is-segal A seg-A a b x a-leg b-leg) ,
        product (has-pullback-hom-mapping-property extext A seg-A a c b x compare a-leg c-leg b-leg compare-path)
          (product
            (Σ ( into-a : hom A loop-of-w a) ,
              Σ ( loop-path : comp-is-segal A seg-A loop-of-w a b into-a a-leg =
                  zero-morphism A seg-A z zero-z loop-of-w b) ,
                is-fiber-square-with-zero-object extext A seg-A loop-of-w a z b zero-z into-a a-leg loop-path)
            (Σ ( into-a : hom A loop-of-y a) ,
              Σ ( loop-path : comp-is-segal A seg-A loop-of-y a c into-a compare =
                  zero-morphism A seg-A z zero-z loop-of-y c) ,
                is-fiber-square-with-zero-object extext A seg-A loop-of-y a z c zero-z into-a compare loop-path))
  :=
    let (b , (b-leg , _)) := chosen-fibers x y f in
    let (c , (c-leg , _)) := chosen-fibers x w g in
    let b-to-w := comp-is-segal A seg-A b x w b-leg g in
    let c-to-y := comp-is-segal A seg-A c x y c-leg f in
    let (a , _) := chosen-fibers b w b-to-w in
    let (compare , (compare-path , (middle-pullback , (fiber-path , supplied-fiber)))) :=
      chosen-span-fiber-corners extext A seg-A z zero-z chosen-fibers x y w f g in
    let from-loop-of-w := chosen-loop-is-fiber-of-fiber-inclusion extext A seg-A z zero-z chosen-fibers b w b-to-w in
    let from-loop-of-y := chosen-loop-is-fiber-of-supplied-fiber-inclusion extext A seg-A z zero-z chosen-fibers
      a c y c-to-y compare fiber-path supplied-fiber in
    (compare , (compare-path , (middle-pullback , (from-loop-of-w , from-loop-of-y))))

#end span-loop-corners
```
