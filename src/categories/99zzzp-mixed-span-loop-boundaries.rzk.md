# Both represented loop boundaries into the chosen mixed span fiber

The simultaneous test classifier provides two families of arrows
into the chosen mixed span fiber. Realize each family at the
identity of its chosen loop object, then use representable
contravariant Yoneda to compute the full classifier at every test.
The second boundary uses reversed loops, which fixes the orientation
for comparison with both actual looped span legs. See Cnossen
Definition 4.1.5 and Theorem 4.2.2, Riehl–Shulman §9, and HoTT Book §2.7.

```rzk
#lang rzk-1

#def realize-family-in-representable-test-equivalences
  ( A : U)
  ( seg-A : is-segal A)
  ( u a : A)
  ( C : A → U)
  ( E : (t : A) → Equiv (hom A t a) (C t))
  ( test : (t : A) → hom A t u → C t)
  : Σ ( m : hom A u a) ,
      (t : A) → (h : hom A t u) →
        first (E t) (comp-is-segal A seg-A t u a h m) = test t h
  :=
    let H := \ (t : A) → hom A t a in
    let lift := \ (t : A) (h : hom A t u) → first (inv-equiv (H t) (C t) (E t)) (test t h) in
    let m := lift u (id-hom A u) in
    (m , \ (t : A) (h : hom A t u) →
      let hm := comp-is-segal A seg-A t u a h m in
      let eq := contra-yon-evid-twice-pointwise A seg-A u H
        (is-contravariant-representable-is-segal A seg-A a) lift t h in
      concat (C t) (first (E t) hm) (first (E t) (lift t h)) (test t h)
        (ap (H t) (C t) hm (lift t h) (first (E t)) eq)
        (inv-equiv-cancel' (H t) (C t) (E t) (test t h)))

#section span-boundaries

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def first-mixed-span-boundary-test uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)))
  : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t
  :=
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let (oy , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let absorb-f := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let absorb-g := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t y oy null h in
    (zx , (concat (hom A t y) (comp-is-segal A seg-A t x y zx f) zy zy absorb-f q , absorb-g))

#def second-mixed-span-boundary-test uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w)))
  : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t
  :=
    let zx := zero-morphism A seg-A z zero-z t x in
    let zw := zero-morphism A seg-A z zero-z t w in
    let (ow , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w in
    let absorb-f := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let absorb-g := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let r := represented-path-in-loop-square extext A seg-A z zero-z t w ow null h in
    (zx , (absorb-f , concat (hom A t w) (comp-is-segal A seg-A t x w zx g) zw zw absorb-g
      (rev (hom A t w) zw zw r)))

#def realized-first-mixed-span-boundary uses (extext A seg-A z zero-z fibers x y w f g)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let oy := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y) in
    let E := equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g in
    Σ (delta : hom A oy a) ,
      (t : A) → (h : hom A t oy) →
        first (E t) (comp-is-segal A seg-A t oy a h delta) = first-mixed-span-boundary-test t h
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let oy := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y) in
    realize-family-in-representable-test-equivalences A seg-A oy a
      (simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g)
      (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g)
      first-mixed-span-boundary-test

#def realized-second-mixed-span-boundary uses (extext A seg-A z zero-z fibers x y w f g)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let ow := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w) in
    let E := equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g in
    Σ (delta : hom A ow a) ,
      (t : A) → (h : hom A t ow) →
        first (E t) (comp-is-segal A seg-A t ow a h delta) = second-mixed-span-boundary-test t h
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let ow := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w) in
    realize-family-in-representable-test-equivalences A seg-A ow a
      (simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g)
      (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g)
      second-mixed-span-boundary-test

#end span-boundaries
```
