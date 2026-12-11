# The actual fiber classifier at the identity test arrow

Duplicating the initial vertex of a Segal triangle identifies the
associator with the left unit comparisons. At the canonical zero
arrow the absorption path is this same unit comparison by
contractibility of the hom type into zero. Consequently the entire
classified pair at the identity is the specified upper leg and the
specified nullhomotopy of the square. See Riehl–Shulman Propositions
5.8–5.9, HoTT Book §2.7, and Cnossen Definitions 1.3.13 and 4.1.5.

```rzk
#lang rzk-1

#def segal-associator-left-identity-coherence
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x y z : A)
  ( f : hom A x y)
  ( g : hom A y z)
  : let W := hom A x z in
    let post := postcomp-is-segal A seg-A y z g x in
    let id-f := comp-is-segal A seg-A x x y (id-hom A x) f in
    let c := post f in
    let id-c := comp-is-segal A seg-A x x z (id-hom A x) c in
    concat W (post id-f) id-c c
      (associative-is-segal extext A seg-A x x y z (id-hom A x) f g) (id-comp-is-segal A seg-A x z c) =
    ap (hom A x y) W id-f f post (id-comp-is-segal A seg-A x y f)
  :=
    let W := hom A x z in
    let post := postcomp-is-segal A seg-A y z g x in
    let pre := comp-is-segal A seg-A x x z (id-hom A x) in
    let id-f := comp-is-segal A seg-A x x y (id-hom A x) f in
    let c := post f in
    let id-c := pre c in
    let T : tetrahedra-on-spine A x x y z (id-hom A x) f g :=
      \ ((_, s) , t) → witness-comp-is-segal A seg-A x y z f g (s , t) in
    let R := ap (hom A x y) W id-f f post (id-comp-is-segal A seg-A x y f) in
    let L := id-comp-is-segal A seg-A x z c in
    let assoc := associative-is-segal extext A seg-A x x y z (id-hom A x) f g in
    let self := uniqueness-comp-is-segal A seg-A x y z f g c (witness-comp-is-segal A seg-A x y z f g) in
    let Goal := \ (p : c = c) →
      concat W (post id-f) id-c c assoc (concat W id-c id-c c (ap W W c c pre p) L) =
        concat W (post id-f) c c R p in
    let normalized := transport (c = c) Goal self refl (uniqueness-comp-is-segal-chosen-is-refl A seg-A x y z f g)
      (tetrahedron-comparisons-agree-along-associator extext A seg-A x x y z (id-hom A x) f g T) in
    concat ((post id-f) = c)
      (concat W (post id-f) id-c c assoc L)
      (concat W (post id-f) id-c c assoc (concat W id-c id-c c refl L)) R
      (concat-eq-right W (post id-f) id-c c assoc L (concat W id-c id-c c refl L)
        (rev (id-c = c) (concat W id-c id-c c refl L) L (left-unit-concat W id-c c L))) normalized

#section identity-classifier

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k z y : A
#variable zero-z : is-zero-object A z

#def precompose-zero-morphism-at-identity uses (extext A seg-A k z y zero-z)
  : precompose-zero-morphism extext A seg-A z zero-z k k y (id-hom A k) =
    id-comp-is-segal A seg-A k y (zero-morphism A seg-A z zero-z k y)
  :=
    let D := hom A k z in
    let W := hom A k y in
    let to-z := first (second zero-z k) in
    let out := first (first zero-z y) in
    let id-to-z := comp-is-segal A seg-A k k z (id-hom A k) to-z in
    let post := postcomp-is-segal A seg-A z y out k in
    let zero := post to-z in
    let start := post id-to-z in
    let mid := comp-is-segal A seg-A k k y (id-hom A k) zero in
    let assoc := associative-is-segal extext A seg-A k k z y (id-hom A k) to-z out in
    let L := id-comp-is-segal A seg-A k y zero in
    let left-path := id-comp-is-segal A seg-A k z to-z in
    let fac := zero-morphism-factorization A seg-A z zero-z k y id-to-z out in
    let canonical := all-elements-equal-is-contr D (second zero-z k) id-to-z to-z in
    let R := ap D W id-to-z to-z post left-path in
    let back := rev W start mid assoc in
    let fac-agrees := concat (start = zero) fac (ap D W id-to-z to-z post canonical) R
      (zero-factorization-at-canonical-initial-leg A seg-A z zero-z k y id-to-z)
      (ap (id-to-z = to-z) (start = zero) canonical left-path (ap D W id-to-z to-z post)
        (all-paths-equal-is-contr D (second zero-z k) id-to-z to-z canonical left-path)) in
    let triangle := segal-associator-left-identity-coherence extext A seg-A k z y to-z out in
    triple-concat (mid = zero)
      (concat W mid start zero back fac) (concat W mid start zero back R)
      (concat W mid start zero back (concat W start mid zero assoc L)) L
      (concat-eq-right W mid start zero back fac R fac-agrees)
      (concat-eq-right W mid start zero back R (concat W start mid zero assoc L)
        (rev (start = zero) (concat W start mid zero assoc L) R triangle))
      (retraction-preconcat W start mid zero assoc L)

#variable x : A
#variable i : hom A k x
#variable f : hom A x y
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y

#def classify-hom-of-zero-square-at-identity uses (extext A seg-A k z y zero-z x i f null)
  : classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null k (id-hom A k) = (i , null)
  :=
    let D := hom A k x in
    let W := hom A k y in
    let id := id-hom A k in
    let pre := comp-is-segal A seg-A k k y id in
    let post := postcomp-is-segal A seg-A x y f k in
    let zero := zero-morphism A seg-A z zero-z k y in
    let F := fib D W post zero in
    let u := comp-is-segal A seg-A k k x id i in
    let v := post i in
    let c := post u in
    let left-path := id-comp-is-segal A seg-A k x i in
    let units := \ (w : W) → id-comp-is-segal A seg-A k y w in
    let R := ap D W u i post left-path in
    let assoc := associative-is-segal extext A seg-A k k x y id i f in
    let whiskered := ap W W v zero pre null in
    let absorb := precompose-zero-morphism extext A seg-A z zero-z k k y id in
    let norm := triple-concat W c (pre v) (pre zero) zero assoc whiskered absorb in
    let id-null := ap W W v zero (identity W) null in
    let p := triple-concat W c (pre v) v zero assoc (units v) null in
    let normalized := quadruple-concat (c = zero) norm
      (triple-concat W c (pre v) (pre zero) zero assoc whiskered (units zero))
      (triple-concat W c (pre v) v zero assoc (units v) id-null) p (concat W c v zero R null)
      (concat-eq-right W c (pre v) zero assoc
        (concat W (pre v) (pre zero) zero whiskered absorb)
        (concat W (pre v) (pre zero) zero whiskered (units zero))
        (concat-eq-right W (pre v) (pre zero) zero whiskered absorb (units zero) precompose-zero-morphism-at-identity))
      (concat-eq-right W c (pre v) zero assoc
        (concat W (pre v) (pre zero) zero whiskered (units zero))
        (concat W (pre v) v zero (units v) id-null)
        (nat-htpy W W pre (identity W) units v zero null))
      (concat-eq-right W c (pre v) zero assoc
        (concat W (pre v) v zero (units v) id-null) (concat W (pre v) v zero (units v) null)
        (concat-eq-right W (pre v) v zero (units v) id-null null (ap-id W v zero null)))
      (concat (c = zero) p (concat W c v zero (concat W c (pre v) v assoc (units v)) null)
        (concat W c v zero R null)
        (rev-associative-concat W c (pre v) v zero assoc (units v) null)
        (concat-eq-left W c v zero (concat W c (pre v) v assoc (units v)) R
          (segal-associator-left-identity-coherence extext A seg-A k x y i f) null)) in
    concat F (classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null k id) (u , norm) (i , null)
      (classify-hom-of-zero-square-by-absorption extext A seg-A k x z y zero-z i f null k id)
      (path-in-homotopy-fiber-from-source-path D W post zero u i left-path norm null normalized)

#end identity-classifier
```
