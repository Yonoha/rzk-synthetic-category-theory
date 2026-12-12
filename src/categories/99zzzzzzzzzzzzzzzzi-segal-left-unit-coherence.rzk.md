# Cancelling both left units of the constant square

The leg paths can end at any common arrow. The existing left unit
coherence gives the base case of path induction on each marking.

```rzk
#lang rzk-1

#def left-unit-through-a-mark
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( t a : A)
  ( i : hom A t a)
  ( k : hom A a t)
  ( w : hom A t t)
  ( m : comp-is-segal A seg-A t a t i k = w)
  : let Y := hom A t a in
    let W := hom A t t in
    let h := id-hom A t in
    let post := postcomp-is-segal A seg-A a t k t in
    let pre := comp-is-segal A seg-A t t t h in
    let j := comp-is-segal A seg-A t t a h i in
    concat W (post j) (pre (post i)) w
      (associative-is-segal extext A seg-A t t a t h i k)
      (concat W (pre (post i)) (pre w) w (ap W W (post i) w pre m) (id-comp-is-segal A seg-A t t w)) =
    concat W (post j) (post i) w (ap Y W j i post (id-comp-is-segal A seg-A t a i)) m
  :=
    let Y := hom A t a in
    let W := hom A t t in
    let h := id-hom A t in
    let post := postcomp-is-segal A seg-A a t k t in
    let pre := comp-is-segal A seg-A t t t h in
    let unitor := id-comp-is-segal A seg-A t t in
    let j := comp-is-segal A seg-A t t a h i in
    let assoc := associative-is-segal extext A seg-A t t a t h i k in
    let l := ap Y W j i post (id-comp-is-segal A seg-A t a i) in
    let join := concat W (post j) (pre (post i)) (post i) assoc in
    let u := unitor (post i) in
    let u' := concat W (pre (post i)) (pre (post i)) (post i) refl u in
    ind-path W (post i) (\ v p →
      concat W (post j) (pre (post i)) v assoc
        (concat W (pre (post i)) (pre v) v (ap W W (post i) v pre p) (unitor v)) =
      concat W (post j) (post i) v l p)
      (concat (post j = post i) (join u') (join u) l
        (ap (pre (post i) = post i) (post j = post i) u' u join (left-unit-concat W (pre (post i)) (post i) u))
        (segal-associator-left-identity-coherence extext A seg-A t a t i k)) w m

#def constant-square-from-unit-corrected-path
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( t a : A)
  ( i j : hom A t a)
  ( k : hom A a t)
  ( q : comp-is-segal A seg-A t t a (id-hom A t) i = comp-is-segal A seg-A t t a (id-hom A t) j)
  ( m : comp-is-segal A seg-A t a t i k = id-hom A t)
  ( n : comp-is-segal A seg-A t a t j k = id-hom A t)
  : let Y := hom A t a in
    let W := hom A t t in
    let h := id-hom A t in
    let post := postcomp-is-segal A seg-A a t k t in
    let pre := comp-is-segal A seg-A t t t h in
    let pre-id := comp-is-segal A seg-A t t a h in
    let unitor := id-comp-is-segal A seg-A t a in
    let sq := postcompose-span-cocone-with-arrow extext A seg-A t t t h h a t k (j , (i , q)) in
    (concat W (post (pre-id i)) (post (pre-id j)) h (ap Y W (pre-id i) (pre-id j) post q)
      (concat W (post (pre-id j)) (post j) h (ap Y W (pre-id j) j post (unitor j)) n) =
     concat W (post (pre-id i)) (post i) h (ap Y W (pre-id i) i post (unitor i)) m) →
    change-cone-path-endpoints W (pre (post i)) (pre (post j)) (pre h) (pre h) (second (second sq))
      (ap W W (post i) h pre m) (ap W W (post j) h pre n) = refl
  :=
    let Y := hom A t a in
    let W := hom A t t in
    let h := id-hom A t in
    let post := postcomp-is-segal A seg-A a t k t in
    let pre := comp-is-segal A seg-A t t t h in
    let pre-id := comp-is-segal A seg-A t t a h in
    let unitor := id-comp-is-segal A seg-A t a in
    let sq := postcompose-span-cocone-with-arrow extext A seg-A t t t h h a t k (j , (i , q)) in
    let p := second (second sq) in
    let x := pre (post i) in
    let y := pre (post j) in
    let l := ap W W (post i) h pre m in
    let r := ap W W (post j) h pre n in
    let u := id-comp-is-segal A seg-A t t h in
    let tail := concat W y (pre h) h r u in
    let left := concat W x (pre h) h l u in
    let c := concat W (post (pre-id i)) (post i) h (ap Y W (pre-id i) i post (unitor i)) m in
    let d := concat W (post (pre-id j)) (post j) h (ap Y W (pre-id j) j post (unitor j)) n in
    let assoc := \ (v : Y) → associative-is-segal extext A seg-A t t a t h v k in
    \ eq →
      let raw := concat W x y (pre h) p r in
      let pasted := postcomposed-square-path-with-coordinate-units W (post (pre-id i)) x (post (pre-id j)) y h h
        (assoc i) (assoc j) (ap Y W (pre-id i) (pre-id j) post q) left tail refl c d
        (left-unit-through-a-mark extext A seg-A t a i k h m)
        (left-unit-through-a-mark extext A seg-A t a j k h n) eq in
      cancel-left-path W x (pre h) raw l
        (right-cancel-concat W x (pre h) h raw l u
          (concat (x = h) (concat W x (pre h) h raw u) (concat W x y h p tail) left
            (associative-concat W x y (pre h) h p r u) pasted))
```
