# Zero objects under equivalences

A given equivalence induces equivalences of the actual hom types. This
detects initiality and finality by testing each object of the source.
For preservation, take any target test object, use the object map's
section to find a source test object, and transport the contraction
along the section path. The two results together give invariance of
zero objects. This applies to the loop equivalence in Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Definition 4.1.1 and
Theorem 4.2.2. See also Lurie, *Higher Algebra*, §1.1.1.

```rzk
#lang rzk-1

#section zero-objects-under-equivalences

#variable extext : ExtExt
#variables A B : U
#variable F : A → B
#variable F-equiv : is-equiv A B F

#def iff-is-initial-image-is-equiv uses (extext A B F F-equiv)
  ( a : A)
  : product (is-initial A a → is-initial B (F a)) (is-initial B (F a) → is-initial A a)
  :=
    let inv := first (second F-equiv) in
    let counit := second (second F-equiv) in
    ( (\ initial b →
        let x := inv b in
        let hom-equiv : Equiv (hom A a x) (hom B (F a) (F x)) :=
          (ap-hom A B F a x , is-equiv-ap-hom-is-equiv extext A B F F-equiv a x) in
        transport B (\ b' → is-contr (hom B (F a) b')) (F x) b (counit b)
          (is-contr-equiv-is-contr (hom A a x) (hom B (F a) (F x)) hom-equiv (initial x)))
    , (\ initial x →
        let hom-equiv : Equiv (hom A a x) (hom B (F a) (F x)) :=
          (ap-hom A B F a x , is-equiv-ap-hom-is-equiv extext A B F F-equiv a x) in
        is-contr-equiv-is-contr' (hom A a x) (hom B (F a) (F x)) hom-equiv (initial (F x))))

#def iff-is-final-image-is-equiv uses (extext A B F F-equiv)
  ( a : A)
  : product (is-final A a → is-final B (F a)) (is-final B (F a) → is-final A a)
  :=
    let inv := first (second F-equiv) in
    let counit := second (second F-equiv) in
    ( (\ final b →
        let x := inv b in
        let hom-equiv : Equiv (hom A x a) (hom B (F x) (F a)) :=
          (ap-hom A B F x a , is-equiv-ap-hom-is-equiv extext A B F F-equiv x a) in
        transport B (\ b' → is-contr (hom B b' (F a))) (F x) b (counit b)
          (is-contr-equiv-is-contr (hom A x a) (hom B (F x) (F a)) hom-equiv (final x)))
    , (\ final x →
        let hom-equiv : Equiv (hom A x a) (hom B (F x) (F a)) :=
          (ap-hom A B F x a , is-equiv-ap-hom-is-equiv extext A B F F-equiv x a) in
        is-contr-equiv-is-contr' (hom A x a) (hom B (F x) (F a)) hom-equiv (final (F x))))

#def iff-is-zero-object-image-is-equiv uses (extext A B F F-equiv)
  ( a : A)
  : product (is-zero-object A a → is-zero-object B (F a))
      (is-zero-object B (F a) → is-zero-object A a)
  :=
    let initial := iff-is-initial-image-is-equiv a in
    let final := iff-is-final-image-is-equiv a in
    ( (\ (init , term) → (first initial init , first final term))
    , (\ (init , term) → (second initial init , second final term)))

#end zero-objects-under-equivalences
```
