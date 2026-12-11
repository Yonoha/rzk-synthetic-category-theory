# Simultaneous zero-fiber tests of a chosen mixed span fiber

For a Segal span, first take the chosen fiber of its first leg,
then take the chosen fiber of the composite of its fiber inclusion
with the second leg. The actual test hom type into this mixed object
is identified with arrows to the span apex, each equipped with both
specified null paths. Its projection to the apex is the actual
composite inclusion. See Cnossen Definition 4.1.5 and the proof of
Theorem 4.2.2, and HoTT Book §§2.7 and 4.7.

```rzk
#lang rzk-1

#section simultaneous-span-fiber

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w
#variable t : A

#def simultaneous-zero-fiber-tests uses (A seg-A z zero-z x y w f g t)
  : U
  :=
    Σ ( d : hom A t x) ,
      product (comp-is-segal A seg-A t x y d f = zero-morphism A seg-A z zero-z t y)
        (comp-is-segal A seg-A t x w d g = zero-morphism A seg-A z zero-z t w)

#def equiv-hom-mixed-span-fiber-to-simultaneous-tests
  uses (extext A seg-A z zero-z fibers x y w f g t)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    Equiv (hom A t a) simultaneous-zero-fiber-tests
  :=
    let (b , (i , (f-null , f-square))) := fibers x y f in
    let ig := comp-is-segal A seg-A b x w i g in
    let (a , (j , (g-null , g-square))) := fibers b w ig in
    let D := hom A t x in
    let B := hom A t b in
    let W := hom A t w in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let post-f := postcomp-is-segal A seg-A x y f t in
    let post-g := postcomp-is-segal A seg-A x w g t in
    let alpha := postcomp-is-segal A seg-A b w ig t in
    let F := fib D (hom A t y) post-f zy in
    let beta := \ (p : F) → post-g (first p) in
    let E := equiv-hom-fiber-is-fiber-square extext A seg-A b x z y zero-z i f f-null f-square t in
    let J := equiv-hom-fiber-is-fiber-square extext A seg-A a b z w zero-z j ig g-null g-square t in
    let square := \ (h : B) →
      let hi := comp-is-segal A seg-A t b x h i in
      concat W (beta (first E h)) (post-g hi) (alpha h)
        (ap D W (first (first E h)) hi post-g
          (first-equiv-hom-fiber-is-postcomposition extext A seg-A b x z y zero-z i f f-null f-square t h))
        (associative-is-segal extext A seg-A t b x w h i g) in
    let map : map-of-maps B W alpha F W beta := ((first E , identity W) , square) in
    let F1 := fib B W alpha zw in
    let F2 := fib F W beta zw in
    let fiber-map : Equiv F1 F2 :=
      (map-of-fibers-map-of-maps B W alpha F W beta map zw ,
        is-equiv-map-of-fibers-is-equiv-map-of-maps B W alpha F W beta map (second E) (is-equiv-identity W) zw) in
    let unnest := inv-equiv simultaneous-zero-fiber-tests F2
      (associative-Σ D (\ d → post-f d = zy) (\ d _ → post-g d = zw)) in
    equiv-comp (hom A t a) F2 simultaneous-zero-fiber-tests
      (equiv-comp (hom A t a) F1 F2 J fiber-map) unnest

#def equiv-hom-mixed-span-fiber-first-projection
  uses (extext A seg-A z zero-z fibers x y w f g t)
  : let (b , (i , _)) := fibers x y f in
    let (a , (j , _)) := fibers b w (comp-is-segal A seg-A b x w i g) in
    ( h : hom A t a) →
      first (first equiv-hom-mixed-span-fiber-to-simultaneous-tests h) =
        comp-is-segal A seg-A t a x h (comp-is-segal A seg-A a b x j i)
  :=
    let (b , (i , (f-null , f-square))) := fibers x y f in
    let ig := comp-is-segal A seg-A b x w i g in
    let (a , (j , (g-null , g-square))) := fibers b w ig in
    let E := equiv-hom-fiber-is-fiber-square extext A seg-A b x z y zero-z i f f-null f-square t in
    let J := equiv-hom-fiber-is-fiber-square extext A seg-A a b z w zero-z j ig g-null g-square t in
    let post-i := postcomp-is-segal A seg-A b x i t in
    \ (h : hom A t a) →
      let hj := comp-is-segal A seg-A t a b h j in
      let r := first (first J h) in
      triple-concat (hom A t x) (first (first E r)) (post-i r) (post-i hj)
        (comp-is-segal A seg-A t a x h (comp-is-segal A seg-A a b x j i))
        (first-equiv-hom-fiber-is-postcomposition extext A seg-A b x z y zero-z i f f-null f-square t r)
        (ap (hom A t b) (hom A t x) r hj post-i
          (first-equiv-hom-fiber-is-postcomposition extext A seg-A a b z w zero-z j ig g-null g-square t h))
        (associative-is-segal extext A seg-A t a b x h j i)

#end simultaneous-span-fiber
```
