# Recognizing an actual pullback from the identity test

The full actual test cone family of an arbitrary Segal cospan is
contravariant. The pointwise Yoneda lemma then compares any family
of test equivalences to the actual cone classifier once the two
agree at identity. The two prescribed leg paths at the identity
specify the commutation path of the resulting pullback square.
See Riehl–Shulman §9 and Cnossen Definition 1.3.13 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section recognition

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable top : hom A k x
#variable left : hom A k z
#variable right : hom A x y
#variable bottom : hom A z y
#variable E : (t : A) → Equiv (hom A t k) (pullback-hom-cones A seg-A x z y right bottom t)
#variable at-top : first (second (first (E k) (id-hom A k))) = top
#variable at-left : first (first (E k) (id-hom A k)) = left

#def pullback-test-equivalence-identity-data uses (A seg-A k x z y top left right bottom E at-top at-left)
  : Σ (p : comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom) ,
      first (E k) (id-hom A k) = (left , (top , p))
  :=
    let data := first (E k) (id-hom A k) in
    let u := first (second data) in
    let v := first data in
    let q := second (second data) in
    let D := hom A k x in
    let S := hom A k z in
    let W := hom A k y in
    let post := postcomp-is-segal A seg-A x y right k in
    let target := postcomp-is-segal A seg-A z y bottom k in
    let R := ap D W u top post at-top in
    let L := ap S W v left target at-left in
    let path := concat W (post u) (target v) (target left) q L in
    let p := concat W (post top) (post u) (target left) (rev W (post u) (post top) R) path in
    let cancel := section-preconcat W (post u) (post top) (target left) R path in
    ( p , path-in-homotopy-pullback-from-leg-paths D S W post target u top v left
        at-top at-left q p
        (rev (post u = target left) (concat W (post u) (post top) (target left) R p) path cancel))

#def test-equivalence-agrees-with-actual-pullback-classifier
  uses (funext extext A seg-A k x z y top left right bottom E at-top at-left)
  : let p := first pullback-test-equivalence-identity-data in
    (t : A) → (h : hom A t k) →
    first (E t) h = restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom p t h
  :=
    let (p , computed) := pullback-test-equivalence-identity-data in
    let Cone := pullback-hom-cones A seg-A x z y right bottom in
    let map := \ (t : A) (h : hom A t k) → first (E t) h in
    let restrict := restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom p in
    let chosen : Cone k := (left , (top , p)) in
    let id := id-hom A k in
    let agrees := concat (Cone k) (map k id) chosen (restrict k id) computed
      (rev (Cone k) (restrict k id) chosen
        (restrict-hom-to-pullback-cone-at-identity extext A seg-A k x z y top left right bottom p)) in
    let contr := is-contravariant-pullback-hom-cones funext extext A seg-A x z y right bottom in
    \ (t : A) (h : hom A t k) →
      let transport-cone := \ (d : Cone k) → contra-yon A seg-A k Cone contr d t h in
      let start := transport-cone (map k id) in
      let target-value := transport-cone (restrict k id) in
      triple-concat (Cone t) (map t h) start target-value (restrict t h)
        (rev (Cone t) start (map t h) (contra-yon-evid-twice-pointwise A seg-A k Cone contr map t h))
        (ap (Cone k) (Cone t) (map k id) (restrict k id) transport-cone agrees)
        (contra-yon-evid-twice-pointwise A seg-A k Cone contr restrict t h)

#def pullback-square-from-test-equivalence-with-actual-legs
  uses (funext extext A seg-A k x z y top left right bottom E at-top at-left)
  : Σ (p : comp-is-segal A seg-A k x y top right = comp-is-segal A seg-A k z y left bottom) ,
      has-pullback-hom-mapping-property extext A seg-A k x z y top left right bottom p
  :=
    let p := first pullback-test-equivalence-identity-data in
    let Cone := pullback-hom-cones A seg-A x z y right bottom in
    let restrict := restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom p in
    ( p , \ (t : A) →
      is-equiv-rev-homotopy (hom A t k) (Cone t) (first (E t)) (restrict t)
        (test-equivalence-agrees-with-actual-pullback-classifier t) (second (E t)))

#end recognition
```
