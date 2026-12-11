# The zero-marked path action of postcomposition

A path between actual postcomposing arrows induces the specified
path between their actions on a represented loop. The middle
comparison is naturality across the represented source loop.
Both endpoint comparisons are the actual zero-absorption
naturality paths. See Cnossen, Definition 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section normalized-postcomposition-path

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables t x v : A

#def zero-marked-postcomposition-action-along-arrow-path
  uses (extext A seg-A z zero-z t x v)
  ( a b : hom A x v)
  ( p : a = b)
  ( l : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let X := hom A t x in
    let W := hom A t v in
    let D := hom A x v in
    let u := zero-morphism A seg-A z zero-z t x in
    let q := zero-morphism A seg-A z zero-z t v in
    let H := \ (j : D) → postcomp-is-segal A seg-A x v j t in
    let mark := postcompose-zero-morphism extext A seg-A z zero-z t x v in
    let phi := \ (d : X) → ap D W a b (\ j → H j d) p in
    let act := \ (j : D) → change-cone-path-endpoints W (H j u) (H j u) q q
      (ap X W u u (H j) l) (mark j) (mark j) in
    let base := concat W (H a u) (H b u) q (phi u) (mark b) in
    let e := rev (H a u = q) base (mark a)
      (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t x v a b p) in
    ap D (q = q) a b act p =
      path-of-marked-path-actions W (H a u) (H a u) (H b u) (H b u) q q
        (ap X W u u (H a) l) (ap X W u u (H b) l) (phi u) (phi u)
        (mark a) (mark a) (mark b) (mark b) e e
        (triple-concat-nat-htpy X W (H a) (H b) phi u u l)
  :=
    let X := hom A t x in
    let W := hom A t v in
    let D := hom A x v in
    let u := zero-morphism A seg-A z zero-z t x in
    let q := zero-morphism A seg-A z zero-z t v in
    let R := q = q in
    let H := \ (j : D) → postcomp-is-segal A seg-A x v j t in
    let mark := postcompose-zero-morphism extext A seg-A z zero-z t x v in
    let phi := \ (d : X) → ap D W a b (\ j → H j d) p in
    let act := \ (j : D) → change-cone-path-endpoints W (H j u) (H j u) q q
      (ap X W u u (H j) l) (mark j) (mark j) in
    let base := concat W (H a u) (H b u) q (phi u) (mark b) in
    let E := mark a = base in
    let from := marked-parameter-path-naturality D W (\ j → H j u) q mark a b p in
    let to := rev (H a u = q) base (mark a)
      (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t x v a b p) in
    let final := \ (e : E) →
      path-of-marked-path-actions W (H a u) (H a u) (H b u) (H b u) q q
        (ap X W u u (H a) l) (ap X W u u (H b) l) (phi u) (phi u)
        (mark a) (mark a) (mark b) (mark b) e e
        (triple-concat-nat-htpy X W (H a) (H b) phi u u l) in
    let marked-comparison := ind-path D a
      (\ b' p' →
        let base' := concat W (H a u) (H b' u) q (ap D W a b' (\ j → H j u) p') (mark b') in
        marked-parameter-path-naturality D W (\ j → H j u) q mark a b' p' =
        rev (H a u = q) base' (mark a)
          (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t x v a b' p')) refl b p in
    concat (act a = act b) (ap D R a b act p) (final from) (final to)
      (actual-path-of-marked-parameter-action D X W H u u q q mark mark l a b p)
      (ap E (act a = act b) from to final marked-comparison)


#def conjugated-postcomposition-action-as-marked-face
  uses (extext A seg-A z zero-z t x v)
  ( h : hom A x v)
  ( l : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let X := hom A t x in
    let W := hom A t v in
    let u := zero-morphism A seg-A z zero-z t x in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x v h t in
    let a := postcompose-zero-morphism extext A seg-A z zero-z t x v h in
    let q := ap X W u u F l in
    conjugate-loop-along-path W zv (F u) (rev W (F u) zv a) q =
    change-cone-path-endpoints W (F u) (F u) zv zv q a a
  :=
    let X := hom A t x in
    let W := hom A t v in
    let u := zero-morphism A seg-A z zero-z t x in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x v h t in
    let a := postcompose-zero-morphism extext A seg-A z zero-z t x v h in
    let q := ap X W u u F l in
    let inv := rev W (F u) zv a in
    let take := \ (e : F u = zv) → triple-concat W zv (F u) (F u) zv inv q e in
    ap (F u = zv) (zv = zv) (rev W zv (F u) inv) a take (rev-rev W (F u) zv a)

#def original-arrow-action-path-in-marked-face-form
  uses (extext A seg-A z zero-z t x v)
  ( a b : hom A x v)
  ( p : a = b)
  ( l : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let X := hom A t x in
    let W := hom A t v in
    let D := hom A x v in
    let u := zero-morphism A seg-A z zero-z t x in
    let q := zero-morphism A seg-A z zero-z t v in
    let H := \ (j : D) → postcomp-is-segal A seg-A x v j t in
    let mark := postcompose-zero-morphism extext A seg-A z zero-z t x v in
    let phi := \ (d : X) → ap D W a b (\ j → H j d) p in
    let act := \ (j : D) → change-cone-path-endpoints W (H j u) (H j u) q q
      (ap X W u u (H j) l) (mark j) (mark j) in
    let conjugated := \ (j : D) → conjugate-loop-along-path W q (H j u) (rev W (H j u) q (mark j))
      (ap X W u u (H j) l) in
    let compares := \ (j : D) → conjugated-postcomposition-action-as-marked-face j l in
    let base := concat W (H a u) (H b u) q (phi u) (mark b) in
    let e := rev (H a u = q) base (mark a)
      (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t x v a b p) in
    let computed := path-of-marked-path-actions W (H a u) (H a u) (H b u) (H b u) q q
      (ap X W u u (H a) l) (ap X W u u (H b) l) (phi u) (phi u)
      (mark a) (mark a) (mark b) (mark b) e e
      (triple-concat-nat-htpy X W (H a) (H b) phi u u l) in
    ap D (q = q) a b conjugated p =
      path-with-endpoint-comparisons (q = q) (conjugated a) (act a) (act b) (conjugated b)
        (rev (q = q) (act a) (conjugated a) (rev (q = q) (conjugated a) (act a) (compares a)))
        computed (compares b)
  :=
    let X := hom A t x in
    let W := hom A t v in
    let D := hom A x v in
    let u := zero-morphism A seg-A z zero-z t x in
    let q := zero-morphism A seg-A z zero-z t v in
    let L := q = q in
    let H := \ (j : D) → postcomp-is-segal A seg-A x v j t in
    let mark := postcompose-zero-morphism extext A seg-A z zero-z t x v in
    let phi := \ (d : X) → ap D W a b (\ j → H j d) p in
    let act := \ (j : D) → change-cone-path-endpoints W (H j u) (H j u) q q
      (ap X W u u (H j) l) (mark j) (mark j) in
    let conjugated := \ (j : D) → conjugate-loop-along-path W q (H j u) (rev W (H j u) q (mark j))
      (ap X W u u (H j) l) in
    let compares := \ (j : D) → conjugated-postcomposition-action-as-marked-face j l in
    let back := \ (j : D) → rev L (conjugated j) (act j) (compares j) in
    let base := concat W (H a u) (H b u) q (phi u) (mark b) in
    let e := rev (H a u = q) base (mark a)
      (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t x v a b p) in
    let computed := path-of-marked-path-actions W (H a u) (H a u) (H b u) (H b u) q q
      (ap X W u u (H a) l) (ap X W u u (H b) l) (phi u) (phi u)
      (mark a) (mark a) (mark b) (mark b) e e
      (triple-concat-nat-htpy X W (H a) (H b) phi u u l) in
    let transfer := \ (e' : act a = act b) →
      triple-concat L (conjugated a) (act a) (act b) (conjugated b)
        (rev L (act a) (conjugated a) (back a)) e' (back b) in
    let old := ap D L a b conjugated p in
    let image := ap D L a b act p in
    concat (conjugated a = conjugated b) old (transfer image) (transfer computed)
      (rev (conjugated a = conjugated b) (transfer image) old
        (triple-concat-nat-htpy D L act conjugated back a b p))
      (ap (act a = act b) (conjugated a = conjugated b) image computed transfer
        (zero-marked-postcomposition-action-along-arrow-path a b p l))

#end normalized-postcomposition-path
```
