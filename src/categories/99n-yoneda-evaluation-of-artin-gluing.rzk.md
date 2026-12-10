# Yoneda evaluation of cartesian arrows in Artin gluing

The representable pullback criterion for a cartesian gluing arrow can
be evaluated in any equivalent presentation of the four Hom types.
A comparison of the two gap maps retains the homotopies witnessing
commutativity. For a presentation by right families, the Yoneda
equivalence below computes evaluation at an identity. The intended
localization application is the mapping square in
[Sattler–Wärn, Lemma 5.1(1)](https://arxiv.org/pdf/2603.28688#page=17).

```rzk
#lang rzk-1

#section equivalent-cospans

#variables D M K D' M' K' : U
#variable q : M → D
#variable r : K → D
#variable q' : M' → D'
#variable r' : K' → D'
#variable e-D : Equiv D D'
#variable e-M : Equiv M M'
#variable e-K : Equiv K K'
#variable compare-q : (m : M) → q' (first e-M m) = first e-D (q m)
#variable compare-r : (k : K) → first e-D (r k) = r' (first e-K k)

#def equiv-relative-product-of-equivalent-cospans
  uses (compare-q compare-r)
  : Equiv (relative-product D M q K r) (relative-product D' M' q' K' r')
  :=
    let P := relative-product D M q K r in
    let P' := relative-product D' M' q' K' r' in
    let from := product M K in
    let to := product M' K' in
    let base : Equiv from to :=
      equiv-product-equivs M M' e-M K K' e-K in
    let middle := Σ (mk : from) , q' (first e-M (first mk)) = r' (first e-K (second mk)) in
    let change-paths : Equiv P middle :=
      total-equiv-family-of-equiv from
        (\ (m , k) → q m = r k)
        (\ (m , k) → q' (first e-M m) = r' (first e-K k))
        (\ (m , k) →
          let qm := q' (first e-M m) in
          let rk := r' (first e-K k) in
          let image-q := first e-D (q m) in
          let image-r := first e-D (r k) in
          equiv-triple-comp (q m = r k) (image-q = image-r) (qm = image-r) (qm = rk)
            (equiv-ap-is-equiv D D' (first e-D) (second e-D) (q m) (r k))
            (equiv-preconcat D' qm image-q image-r (compare-q m))
            (equiv-postconcat D' qm image-r rk (compare-r k))) in
    equiv-comp P middle P' change-paths
      (equiv-total-pullback-is-equiv from to (first base) (second base)
        (\ (m , k) → q' m = r' k))

#variable H : U
#variable H' : U
#variable b : H → M
#variable k : H → K
#variable b' : H' → M'
#variable k' : H' → K'
#variable square : (h : H) → q (b h) = r (k h)
#variable square' : (h : H') → q' (b' h) = r' (k' h)
#variable e-H : Equiv H H'

#def is-equiv-gap-from-equivalent-square
  uses (e-D e-M e-K compare-q compare-r)
  ( compare-gaps : (h : H) →
      gap-map-comm-square D' M' q' K' r' H' b' k' square' (first e-H h) =
      first equiv-relative-product-of-equivalent-cospans
        (gap-map-comm-square D M q K r H b k square h))
  ( source-pullback : is-equiv H (relative-product D M q K r)
      (gap-map-comm-square D M q K r H b k square))
  : is-equiv H' (relative-product D' M' q' K' r')
      (gap-map-comm-square D' M' q' K' r' H' b' k' square')
  :=
    let P := relative-product D M q K r in
    let P' := relative-product D' M' q' K' r' in
    let gap := gap-map-comm-square D M q K r H b k square in
    let gap' := gap-map-comm-square D' M' q' K' r' H' b' k' square' in
    let e-P := equiv-relative-product-of-equivalent-cospans in
    is-equiv-left-factor H H' P' (first e-H) (second e-H) gap'
      (is-equiv-homotopy H P' (comp H H' P' gap' (first e-H)) (comp H P P' (first e-P) gap)
        compare-gaps (is-equiv-comp H P P' gap source-pullback (first e-P) (second e-P)))

#end equivalent-cospans
```

## Evaluation of a cartesian gluing arrow

Fix a representing object `#!rzk d` in the target of `#!rzk p`.
Given a square of values and coherent identifications with the
representable square at `#!rzk d`, the comparison to the pullback
of values is an equivalence. An application to right families
supplies the identifications by Yoneda and the comparison by their
naturalities for the specified gluing and localization arrows.

```rzk
#section evaluate-cartesian-gluing

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable p : A → B
#variables a a' : A
#variable v : hom A a a'
#variable y : artin-gluing-over-domain A B p a
#variable z : artin-gluing-over-domain A B p a'
#variable g : dhom A a a' v (artin-gluing-over-domain A B p) y z
#variable d : B

#def is-equiv-evaluation-gap-of-cartesian-artin-gluing-arrow
  uses (extext A B seg-A seg-B p a a' v y z g d)
  ( D M K H : U)
  ( q : M → D)
  ( r : K → D)
  ( b : H → M)
  ( k : H → K)
  ( square : (h : H) → q (b h) = r (k h))
  ( e-D : Equiv (hom B d (p a')) D)
  ( e-M : Equiv (hom B d (p a)) M)
  ( e-K : Equiv (hom B d (first z)) K)
  ( e-H : Equiv (hom B d (first y)) H)
  :
    let source-q := postcomp-is-segal B seg-B (p a) (p a') (ap-hom A B p a a' v) d in
    let source-r := postcomp-is-segal B seg-B (first z) (p a') (second z) d in
    let source-b := postcomp-is-segal B seg-B (first y) (p a) (second y) d in
    let source-k := postcomp-is-segal B seg-B (first y) (first z) (\ t → first (g t)) d in
    let source-square := artin-gluing-square-homotopy-on-homs extext A B seg-A seg-B p a a' v y z g d in
    (compare-q : (m : hom B d (p a)) → q (first e-M m) = first e-D (source-q m)) →
    (compare-r : (j : hom B d (first z)) → first e-D (source-r j) = r (first e-K j)) →
    (compare-gaps : (j : hom B d (first y)) →
      gap-map-comm-square D M q K r H b k square (first e-H j) =
      first (equiv-relative-product-of-equivalent-cospans (hom B d (p a')) (hom B d (p a))
        (hom B d (first z)) D M K source-q source-r q r e-D e-M e-K compare-q compare-r)
        (gap-map-comm-square (hom B d (p a')) (hom B d (p a)) source-q (hom B d (first z))
          source-r (hom B d (first y)) source-b source-k source-square j)) →
    (cart : is-cartesian-arrow A a a' v (artin-gluing-over-domain A B p) y z g) →
    is-equiv H (relative-product D M q K r) (gap-map-comm-square D M q K r H b k square)
  :=
    let source-q := postcomp-is-segal B seg-B (p a) (p a') (ap-hom A B p a a' v) d in
    let source-r := postcomp-is-segal B seg-B (first z) (p a') (second z) d in
    let source-b := postcomp-is-segal B seg-B (first y) (p a) (second y) d in
    let source-k := postcomp-is-segal B seg-B (first y) (first z) (\ t → first (g t)) d in
    let source-square := artin-gluing-square-homotopy-on-homs extext A B seg-A seg-B p a a' v y z g d in
    \ compare-q compare-r compare-gaps cart →
      is-equiv-gap-from-equivalent-square
        (hom B d (p a')) (hom B d (p a)) (hom B d (first z)) D M K
        source-q source-r q r e-D e-M e-K compare-q compare-r
        (hom B d (first y)) H source-b source-k b k source-square square e-H compare-gaps
        (first (is-cartesian-artin-gluing-iff-representable-pullback extext A B seg-A seg-B p a a' v y z g) cart d)

#end evaluate-cartesian-gluing
```

## The map from a representable to its base image

For a map of Segal types, the canonical map from the source
representable to the pulled-back target representable is determined
by sending the identity to the identity. This calculation uses
individual right families.

```rzk
#section yoneda-gluing-arrow

#variables E C : U
#variable seg-E : is-segal E
#variable seg-C : is-segal C
#variable q : E → C
#variable y : E

#def yoneda-gluing-right-family
  : E → U
  := \ x → hom C (q x) (q y)

#def equiv-yoneda-gluing-family-maps
  ( funext : FunExt)
  : Equiv ((x : E) → hom E x y → yoneda-gluing-right-family x) (hom C (q y) (q y))
  :=
    let P := yoneda-gluing-right-family in
    (contra-evid E y P ,
      contra-yoneda-lemma funext E seg-E y P
        (is-contravariant-substitution-is-contravariant C E (\ c → hom C c (q y))
          (is-contravariant-representable-is-segal C seg-C (q y)) q))

#def yoneda-gluing-evaluation-of-base-map
  uses (E C q y)
  : contra-evid E y yoneda-gluing-right-family (\ x → ap-hom E C q x y) = id-hom C (q y)
  := refl

#def is-contr-yoneda-gluing-maps-over-identity
  uses (seg-E seg-C)
  ( funext : FunExt)
  : is-contr
      (Σ (f : (x : E) → hom E x y → yoneda-gluing-right-family x) ,
        contra-evid E y yoneda-gluing-right-family f = id-hom C (q y))
  :=
    let F := (x : E) → hom E x y → yoneda-gluing-right-family x in
    let H := hom C (q y) (q y) in
    let e := equiv-yoneda-gluing-family-maps funext in
    is-contr-map-is-equiv F H (first e) (second e) (id-hom C (q y))

#end yoneda-gluing-arrow
```

## Evaluating a square of maps between right families

A square of maps of right families can be tested by mapping out of a
representable. Independently of a classifier, if the resulting square
is a pullback, then its evaluation at the representing point is a
pullback. The commutativity path at that point comes from the path
of family maps by evaluation.

```rzk
#section evaluate-right-family-square

#variable funext : FunExt
#variable E : U
#variable seg-E : is-segal E
#variable x : E

#def maps-from-contravariant-representable
  uses (x)
  ( P : E → U)
  : U
  := (z : E) → hom E z x → P z

#def equiv-maps-from-contravariant-representable
  uses (funext seg-E)
  ( P : E → U)
  ( right-P : is-contravariant E P)
  : Equiv (maps-from-contravariant-representable P) (P x)
  := (contra-evid E x P , contra-yoneda-lemma funext E seg-E x P right-P)

#def postcompose-maps-from-contravariant-representable
  uses (x)
  ( P Q : E → U)
  ( f : (z : E) → P z → Q z)
  : maps-from-contravariant-representable P → maps-from-contravariant-representable Q
  := \ k z h → f z (k z h)

#def ap-yoneda-evaluation
  ( P : E → U)
  ( f g : maps-from-contravariant-representable P)
  ( path : f = g)
  : ap (maps-from-contravariant-representable P) (P x) f g (contra-evid E x P) path =
    htpy-eq (hom E x x) (\ _ → P x) (f x) (g x)
      (htpy-eq E (\ z → hom E z x → P z) f g path x) (id-hom E x)
  :=
    ind-path (maps-from-contravariant-representable P) f
      (\ g' path' →
        ap (maps-from-contravariant-representable P) (P x) f g' (contra-evid E x P) path' =
        htpy-eq (hom E x x) (\ _ → P x) (f x) (g' x)
          (htpy-eq E (\ z → hom E z x → P z) f g' path' x) (id-hom E x))
      refl g path

#variables D M K H : E → U
#variable q : (z : E) → M z → D z
#variable r : (z : E) → K z → D z
#variable b : (z : E) → H z → M z
#variable k : (z : E) → H z → K z

#variable h : (z : E) → (u : H z) → q z (b z u) = r z (k z u)

#def pointwise-square-path-on-representable
  uses (funext E x D M K H q r b k h)
  ( f : maps-from-contravariant-representable H)
  : (\ z j → q z (b z (f z j))) =_{maps-from-contravariant-representable D}
    (\ z j → r z (k z (f z j)))
  :=
    let S := maps-from-contravariant-representable D in
    let l : S := \ z j → q z (b z (f z j)) in
    let n : S := \ z j → r z (k z (f z j)) in
    let F : E → U := \ z → hom E z x → D z in
    let inner : (z : E) → l z = n z :=
      \ z →
        let e := equiv-FunExt funext (hom E z x) (\ _ → D z) (l z) (n z) in
        first (inv-equiv (l z = n z) ((j : hom E z x) → l z j = n z j) e)
          (\ j → h z (f z j)) in
    first (inv-equiv (l =_{S} n) ((z : E) → l z = n z)
      (equiv-FunExt funext E F l n)) inner

#def evaluates-pointwise-square-path-on-representable
  uses (funext E x D M K H q r b k h)
  ( f : maps-from-contravariant-representable H)
  : h x (contra-evid E x H f) =
    ap (maps-from-contravariant-representable D) (D x)
      (\ z j → q z (b z (f z j))) (\ z j → r z (k z (f z j))) (contra-evid E x D)
      (pointwise-square-path-on-representable f)
  :=
    let S := maps-from-contravariant-representable D in
    let l : S := \ z j → q z (b z (f z j)) in
    let n : S := \ z j → r z (k z (f z j)) in
    let F : E → U := \ z → hom E z x → D z in
    let inner : (z : E) → l z = n z :=
      \ z →
        let e := equiv-FunExt funext (hom E z x) (\ _ → D z) (l z) (n z) in
        first (inv-equiv (l z = n z) ((j : hom E z x) → l z j = n z j) e)
          (\ j → h z (f z j)) in
    let j := id-hom E x in
    let at-x := htpy-eq (hom E x x) (\ _ → D x) (l x) (n x) in
    let path := pointwise-square-path-on-representable f in
    let evaluate := ap S (D x) l n (contra-evid E x D) path in
    let path-at-x := htpy-eq E F l n path x in
    let outer-beta := inv-equiv-cancel' (l =_{S} n) ((z : E) → l z = n z)
      (equiv-FunExt funext E F l n) inner in
    let inner-beta := inv-equiv-cancel' (l x = n x) ((g : hom E x x) → l x g = n x g)
      (equiv-FunExt funext (hom E x x) (\ _ → D x) (l x) (n x)) (\ g → h x (f x g)) in
    let from-eval := concat (l x j = n x j) evaluate (at-x path-at-x j) (at-x (inner x) j)
      (ap-yoneda-evaluation D l n path)
      (ap ((z : E) → l z = n z) (l x j = n x j) (htpy-eq E F l n path) inner
        (\ H0 → at-x (H0 x) j) outer-beta) in
    rev (l x j = n x j) evaluate (h x (f x j))
      (concat (l x j = n x j) evaluate (at-x (inner x) j) (h x (f x j)) from-eval
        (ap ((g : hom E x x) → l x g = n x g) (l x j = n x j) (at-x (inner x))
          (\ g → h x (f x g)) (\ H0 → H0 j) inner-beta))

#def is-equiv-gap-at-point-of-right-family-square
  uses (funext seg-E)
  ( right-D : is-contravariant E D)
  ( right-M : is-contravariant E M)
  ( right-K : is-contravariant E K)
  ( right-H : is-contravariant E H)
  ( square : (f : maps-from-contravariant-representable H) →
      (\ z j → q z (b z (f z j))) =_{maps-from-contravariant-representable D}
      (\ z j → r z (k z (f z j))))
  ( s : (u : H x) → q x (b x u) = r x (k x u))
  ( agree : (f : maps-from-contravariant-representable H) →
      s (contra-evid E x H f) =
      ap (maps-from-contravariant-representable D) (D x)
        (\ z j → q z (b z (f z j))) (\ z j → r z (k z (f z j))) (contra-evid E x D) (square f))
  ( pullback-on-maps :
      let S : (E → U) → U := \ F → maps-from-contravariant-representable F in
      let P : (F G : E → U) → ((z : E) → F z → G z) → S F → S G :=
        \ F G f → postcompose-maps-from-contravariant-representable F G f in
      is-equiv (S H) (relative-product (S D) (S M) (P M D q) (S K) (P K D r))
        (gap-map-comm-square (S D) (S M) (P M D q) (S K) (P K D r)
          (S H) (P H M b) (P H K k) square))
  : is-equiv (H x) (relative-product (D x) (M x) (q x) (K x) (r x))
      (gap-map-comm-square (D x) (M x) (q x) (K x) (r x) (H x) (b x) (k x) s)
  :=
    let S : (E → U) → U := \ F → maps-from-contravariant-representable F in
    let P : (F G : E → U) → ((z : E) → F z → G z) → S F → S G :=
      \ F G f → postcompose-maps-from-contravariant-representable F G f in
    let e-D := equiv-maps-from-contravariant-representable D right-D in
    let e-M := equiv-maps-from-contravariant-representable M right-M in
    let e-K := equiv-maps-from-contravariant-representable K right-K in
    let e-H := equiv-maps-from-contravariant-representable H right-H in
    let target := relative-product (D x) (M x) (q x) (K x) (r x) in
    is-equiv-gap-from-equivalent-square
      (S D) (S M) (S K) (D x) (M x) (K x)
      (P M D q) (P K D r) (q x) (r x) e-D e-M e-K (\ _ → refl) (\ _ → refl)
      (S H) (H x) (P H M b) (P H K k) (b x) (k x)
      square s e-H
      (\ f →
        let u := first e-H f in
        let m : product (M x) (K x) := (b x u , k x u) in
        let l := q x (b x u) in
        let n := r x (k x u) in
        let path := ap (S D) (D x) (P M D q (P H M b f)) (P K D r (P H K k f))
          (first e-D) (square f) in
        let remove-left-unit := left-unit-concat (D x) l n path in
        ap (l = n) target (s u) (concat (D x) l l n refl path)
          (\ p → (m , p))
          (concat (l = n) (s u) path (concat (D x) l l n refl path)
            (agree f) (rev (l = n) (concat (D x) l l n refl path) path remove-left-unit)))
      pullback-on-maps

#def is-equiv-pointwise-gap-from-representable-right-family-pullback
  uses (funext E seg-E x D M K H q r b k h)
  ( right-D : is-contravariant E D)
  ( right-M : is-contravariant E M)
  ( right-K : is-contravariant E K)
  ( right-H : is-contravariant E H)
  ( pullback-on-maps :
      let S : (E → U) → U := \ F → maps-from-contravariant-representable F in
      let P : (F G : E → U) → ((z : E) → F z → G z) → S F → S G :=
        \ F G f → postcompose-maps-from-contravariant-representable F G f in
      is-equiv (S H) (relative-product (S D) (S M) (P M D q) (S K) (P K D r))
        (gap-map-comm-square (S D) (S M) (P M D q) (S K) (P K D r)
          (S H) (P H M b) (P H K k) pointwise-square-path-on-representable))
  : is-equiv (H x) (relative-product (D x) (M x) (q x) (K x) (r x))
      (gap-map-comm-square (D x) (M x) (q x) (K x) (r x) (H x) (b x) (k x) (h x))
  :=
    is-equiv-gap-at-point-of-right-family-square right-D right-M right-K right-H
      pointwise-square-path-on-representable (h x) evaluates-pointwise-square-path-on-representable
      pullback-on-maps

#end evaluate-right-family-square
```
