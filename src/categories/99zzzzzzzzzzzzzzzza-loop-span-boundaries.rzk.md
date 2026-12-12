# The two boundaries of the mixed span fiber

```rzk
#lang rzk-1

#section recovered-loop-square-path

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w
#def looped-span-apex-of-recovery uses (extext A seg-A z zero-z fibers x y w f g)
  : A
  :=
    let (b , (i , _)) := fibers x y f in
    first (fibers b w (comp-is-segal A seg-A b x w i g))

#def looped-object-of-recovery uses (extext A seg-A z zero-z fibers)
  ( a : A)
  : A
  := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a)

#def first-looped-boundary-of-recovery uses (extext A seg-A z zero-z fibers x y w f g)
  : hom A (looped-object-of-recovery y) looped-span-apex-of-recovery
  := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g)

#def second-looped-boundary-of-recovery uses (extext A seg-A z zero-z fibers x y w f g)
  : hom A (looped-object-of-recovery w) looped-span-apex-of-recovery
  := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g)

#end recovered-loop-square-path
```
