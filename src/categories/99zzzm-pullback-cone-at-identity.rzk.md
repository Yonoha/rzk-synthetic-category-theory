# The actual pullback cone at the identity

The two Segal left-unit comparisons identify the restriction of the
identity with the full supplied cone. Naturality of the left unit
accounts for the specified path between the composites. This gives
the identity computation for the representable pullback comparison
in Cnossen, Definition 1.3.13 and Theorem 4.2.2. See also
Riehl–Shulman, Propositions 5.8–5.9, and HoTT Book, §2.7.

```rzk
#lang rzk-1

#def path-in-homotopy-pullback-from-leg-paths
  ( D S W : U)
  ( post : D → W)
  ( target : S → W)
  ( u u' : D)
  ( v v' : S)
  ( p : u = u')
  ( q : v = v')
  ( start : post u = target v)
  ( finish : post u' = target v')
  ( square : concat W (post u) (target v) (target v') start (ap S W v v' target q) =
    concat W (post u) (post u') (target v') (ap D W u u' post p) finish)
  : (v , (u , start)) =_{Σ (a : S) , fib D W post (target a)} (v' , (u' , finish))
  :=
    let Fib := \ (a : S) → fib D W post (target a) in
    let transported := transport S Fib v v' q (u , start) in
    let new-path := concat W (post u) (target v) (target v') start (ap S W v v' target q) in
    eq-pair S Fib (v , (u , start)) (v' , (u' , finish))
      (q , concat (Fib v') transported (u , new-path) (u' , finish)
        (transport-fiber-over-target-computation S D W target post v v' q u start)
        (path-in-homotopy-fiber-from-source-path D W post (target v') u u' p new-path finish square))

#section pullback-identity

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable top : hom A k x
#variable left : hom A k z
#variable right : hom A x y
#variable bottom : hom A z y
#variable square : comp-is-segal A seg-A k x y top right =
  comp-is-segal A seg-A k z y left bottom

#def restrict-hom-to-pullback-cone-at-identity-commutes
  uses (extext A seg-A k x z y top left right bottom square)
  : let W := hom A k y in
    let post := postcomp-is-segal A seg-A x y right k in
    let target := postcomp-is-segal A seg-A z y bottom k in
    let id := id-hom A k in
    let u := comp-is-segal A seg-A k k x id top in
    let v := comp-is-segal A seg-A k k z id left in
    let data := restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom square k id in
    let R := ap (hom A k x) W u top post (id-comp-is-segal A seg-A k x top) in
    let L := ap (hom A k z) W v left target (id-comp-is-segal A seg-A k z left) in
    concat W (post u) (target v) (target left) (second (second data)) L =
      concat W (post u) (post top) (target left) R square
  :=
    let D := hom A k x in
    let S := hom A k z in
    let W := hom A k y in
    let id := id-hom A k in
    let pre := comp-is-segal A seg-A k k y id in
    let units := \ (w : W) → id-comp-is-segal A seg-A k y w in
    let post := postcomp-is-segal A seg-A x y right k in
    let target := postcomp-is-segal A seg-A z y bottom k in
    let u := comp-is-segal A seg-A k k x id top in
    let v := comp-is-segal A seg-A k k z id left in
    let p := id-comp-is-segal A seg-A k x top in
    let q := id-comp-is-segal A seg-A k z left in
    let a := post u in
    let b := target v in
    let c := post top in
    let d := target left in
    let R := ap D W u top post p in
    let L := ap S W v left target q in
    let assoc-R := associative-is-segal extext A seg-A k k x y id top right in
    let assoc-L := associative-is-segal extext A seg-A k k z y id left bottom in
    let back := rev W b (pre d) assoc-L in
    let whiskered := ap W W c d pre square in
    let raw := triple-concat W a (pre c) (pre d) b assoc-R whiskered back in
    let triangle-L := segal-associator-left-identity-coherence extext A seg-A k z y left bottom in
    let triangle-R := segal-associator-left-identity-coherence extext A seg-A k x y top right in
    let L-cancel := concat ((pre d) = d)
      (concat W (pre d) b d back L)
      (concat W (pre d) b d back (concat W b (pre d) d assoc-L (units d))) (units d)
      (concat-eq-right W (pre d) b d back L (concat W b (pre d) d assoc-L (units d))
        (rev (b = d) (concat W b (pre d) d assoc-L (units d)) L triangle-L))
      (retraction-preconcat W b (pre d) d assoc-L (units d)) in
    let id-square := ap W W c d (identity W) square in
    let tail := concat W (pre c) (pre d) b whiskered back in
    let raw-L := concat W a b d raw L in
    let quad := quadruple-concat W a (pre c) (pre d) b d assoc-R whiskered back L in
    quintuple-concat (a = d) raw-L
      (concat W a (pre c) d assoc-R (concat W (pre c) b d tail L)) quad
      (triple-concat W a (pre c) (pre d) d assoc-R whiskered (units d))
      (triple-concat W a (pre c) c d assoc-R (units c) square)
      (concat W a c d R square)
      (associative-concat W a (pre c) b d assoc-R tail L)
      (concat-eq-right W a (pre c) d assoc-R
        (concat W (pre c) b d tail L)
        (triple-concat W (pre c) (pre d) b d whiskered back L)
        (associative-concat W (pre c) (pre d) b d whiskered back L))
      (concat-eq-right W a (pre c) d assoc-R
        (concat W (pre c) (pre d) d whiskered (concat W (pre d) b d back L))
        (concat W (pre c) (pre d) d whiskered (units d))
        (concat-eq-right W (pre c) (pre d) d whiskered (concat W (pre d) b d back L) (units d) L-cancel))
      (concat-eq-right W a (pre c) d assoc-R
        (concat W (pre c) (pre d) d whiskered (units d))
        (concat W (pre c) c d (units c) square)
        (concat ((pre c) = d)
          (concat W (pre c) (pre d) d whiskered (units d))
          (concat W (pre c) c d (units c) id-square)
          (concat W (pre c) c d (units c) square)
          (nat-htpy W W pre (identity W) units c d square)
          (concat-eq-right W (pre c) c d (units c) id-square square (ap-id W c d square))))
      (concat (a = d)
        (triple-concat W a (pre c) c d assoc-R (units c) square)
        (concat W a c d (concat W a (pre c) c assoc-R (units c)) square)
        (concat W a c d R square)
        (rev-associative-concat W a (pre c) c d assoc-R (units c) square)
        (concat-eq-left W a c d (concat W a (pre c) c assoc-R (units c)) R triangle-R square))

#def restrict-hom-to-pullback-cone-at-identity uses (extext A seg-A k x z y top left right bottom square)
  : restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom square k (id-hom A k) =
    (left , (top , square))
  :=
    let D := hom A k x in
    let S := hom A k z in
    let W := hom A k y in
    let post := postcomp-is-segal A seg-A x y right k in
    let target := postcomp-is-segal A seg-A z y bottom k in
    let id := id-hom A k in
    let u := comp-is-segal A seg-A k k x id top in
    let v := comp-is-segal A seg-A k k z id left in
    let p := id-comp-is-segal A seg-A k x top in
    let q := id-comp-is-segal A seg-A k z left in
    let data := restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom square k id in
    path-in-homotopy-pullback-from-leg-paths D S W post target u top v left p q
      (second (second data)) square restrict-hom-to-pullback-cone-at-identity-commutes

#end pullback-identity
```
