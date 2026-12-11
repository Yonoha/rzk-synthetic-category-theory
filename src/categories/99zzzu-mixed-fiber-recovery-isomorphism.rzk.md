# The chosen mixed fiber represents the loop of the fourth vertex

A family of equivalences between contravariant representables gives
a particular Segal isomorphism. Both arrow directions are their
values at the appropriate identity and the inverse equations use
pointwise Yoneda. Applied to the actual tests of a supplied pullback
completion, this identifies its looped fourth vertex with the
chosen mixed fiber and gives the map on all test arrows.
See Riehl–Shulman §9 and Proposition 10.11, by duality, and Cnossen
Definition 1.3.13 and the proof of Theorem 4.2.2.

```rzk
#lang rzk-1

#def isomorphism-from-contravariant-representable-equivalences
  ( A : U)
  ( seg-A : is-segal A)
  ( a b : A)
  ( E : (t : A) → Equiv (hom A t a) (hom A t b))
  : Σ (i : Iso A seg-A a b) ,
      (t : A) → (h : hom A t a) → comp-is-segal A seg-A t a b h (first i) = first (E t) h
  :=
    let H := \ (t : A) → hom A t a in
    let K := \ (t : A) → hom A t b in
    let enc := \ (t : A) → first (E t) in
    let dec := \ (t : A) → first (inv-equiv (H t) (K t) (E t)) in
    let ida := id-hom A a in
    let idb := id-hom A b in
    let i := enc a ida in
    let j := dec b idb in
    let at-enc := contra-yon-evid-twice-pointwise A seg-A a K
      (is-contravariant-representable-is-segal A seg-A b) enc in
    let at-dec := contra-yon-evid-twice-pointwise A seg-A b H
      (is-contravariant-representable-is-segal A seg-A a) dec in
    let ji := concat (H a) (comp-is-segal A seg-A a b a i j) (dec a i) ida
      (at-dec a i) (inv-equiv-cancel (H a) (K a) (E a) ida) in
    let ij := concat (K b) (comp-is-segal A seg-A b a b j i) (enc b j) idb
      (at-enc b j) (inv-equiv-cancel' (H b) (K b) (E b) idb) in
    let iso : Iso A seg-A a b := (i , ((j , ji) , (j , ij))) in
    (iso , at-enc)

#section actual-completion-target-isomorphism

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p

#def mixed-span-fiber-loop-of-pullback-target-isomorphism
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let ov := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    Σ (κ : Iso A seg-A a ov) ,
      (t : A) → (h : hom A t a) →
        first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v)
          (comp-is-segal A seg-A t a ov h (first κ)) =
        first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
          extext A seg-A z zero-z fibers x y w v f g r s p universal t) h
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let ov := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let H := \ (t : A) → hom A t a in
    let K := \ (t : A) → hom A t ov in
    let path := \ (t : A) →
      let zero := zero-morphism A seg-A z zero-z t v in
      zero = zero in
    let loop := \ (t : A) → equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let mixed := \ (t : A) → equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
      extext A seg-A z zero-z fibers x y w v f g r s p universal t in
    let E := \ (t : A) → equiv-comp (H t) (path t) (K t) (mixed t) (inv-equiv (K t) (path t) (loop t)) in
    let (κ , compares) := isomorphism-from-contravariant-representable-equivalences A seg-A a ov E in
    (κ , \ (t : A) (h : H t) →
      let dest := first (mixed t) h in
      let m := comp-is-segal A seg-A t a ov h (first κ) in
      let n := first (inv-equiv (K t) (path t) (loop t)) dest in
      concat (path t) (first (loop t) m) (first (loop t) n) dest
        (ap (K t) (path t) m n (first (loop t)) (compares t h))
        (inv-equiv-cancel' (K t) (path t) (loop t) dest))

#end actual-completion-target-isomorphism
```
