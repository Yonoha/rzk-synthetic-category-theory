# Transport of a span cocone along an actual target isomorphism

Transport of a span cocone along a target path is computed by
postcomposition with the Segal isomorphism of that path. The computation
retains both outgoing arrows and the entire path between the composites.
The base case uses the actual right-identity associator coherence from a
degenerate tetrahedron. In a Rezk type the formula applies to an actual
isomorphism and preserves the representable pullback witness.

See Cnossen, Definitions 1.3.13 and 1.7.16 and Theorem 4.2.2,
Riehl–Shulman, Propositions 5.8–5.9 and Lemma 10.7, and HoTT Book
§§2.1–2.2 and 2.7.

```rzk
#lang rzk-1

#def segal-associator-right-identity-coherence
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x y z : A)
  ( f : hom A x y)
  ( g : hom A y z)
  : let W := hom A x z in
    let pre := comp-is-segal A seg-A x y z f in
    let post := postcomp-is-segal A seg-A z z (id-hom A z) x in
    let g-id := comp-is-segal A seg-A y z z g (id-hom A z) in
    let c := pre g in
    concat W (post c) (pre g-id) c
      (associative-is-segal extext A seg-A x y z z f g (id-hom A z))
      (ap (hom A y z) W g-id g pre (comp-id-is-segal A seg-A y z g)) =
    comp-id-is-segal A seg-A x z c
  :=
    let W := hom A x z in
    let pre := comp-is-segal A seg-A x y z f in
    let post := postcomp-is-segal A seg-A z z (id-hom A z) x in
    let g-id := comp-is-segal A seg-A y z z g (id-hom A z) in
    let c := pre g in
    let L := comp-id-is-segal A seg-A x z c in
    let R := ap (hom A y z) W g-id g pre (comp-id-is-segal A seg-A y z g) in
    let T : tetrahedra-on-spine A x y z z f g (id-hom A z) :=
      \ ((a , b) , _) → witness-comp-is-segal A seg-A x y z f g (a , b) in
    let assoc := associative-is-segal extext A seg-A x y z z f g (id-hom A z) in
    let self := uniqueness-comp-is-segal A seg-A x y z f g c (witness-comp-is-segal A seg-A x y z f g) in
    let Goal := \ (p : c = c) →
      concat W (post c) (pre g-id) c assoc (concat W (pre g-id) c c R p) =
      concat W (post c) (post c) c (ap W W c c post p) L in
    let normal := transport (c = c) Goal self refl (uniqueness-comp-is-segal-chosen-is-refl A seg-A x y z f g)
      (tetrahedron-comparisons-agree-along-associator extext A seg-A x y z z f g (id-hom A z) T) in
    concat ((post c) = c) (concat W (post c) (pre g-id) c assoc R)
      (concat W (post c) (post c) c refl L) L normal (left-unit-concat W (post c) c L)

#def postcomposed-square-path-with-coordinate-units
  ( W : U)
  ( x x' y y' u v : W)
  ( a : x = x')
  ( b : y = y')
  ( q : x = y)
  ( l : x' = u)
  ( r : y' = v)
  ( p : u = v)
  ( c : x = u)
  ( d : y = v)
  ( hc : concat W x x' u a l = c)
  ( hd : concat W y y' v b r = d)
  ( hq : concat W x y v q d = concat W x u v c p)
  : concat W x' y' v (triple-concat W x' x y y' (rev W x x' a) q b) r =
    concat W x' u v l p
  :=
    let back := rev W x x' a in
    let tail := concat W x' u v l p in
    let raw := triple-concat W x' x y y' back q b in
    let push := concat W x' x v back in
    let old := concat W x y v q (concat W y y' v b r) in
    let along-d := concat W x y v q d in
    let along-c := concat W x u v c p in
    let split-c := concat W x u v (concat W x x' u a l) p in
    let unfold := concat W x x' v a tail in
    let normal := quadruple-concat (x = v) old along-d along-c split-c unfold
      (concat-eq-right W x y v q (concat W y y' v b r) d hd)
      hq
      (concat-eq-left W x u v c (concat W x x' u a l)
        (rev (x = u) (concat W x x' u a l) c hc) p)
      (associative-concat W x x' u v a l p) in
    triple-concat (x' = v) (concat W x' y' v raw r) (push old) (push unfold) tail
      (reassociate-triple-with-tail W x' x y y' v back q b r)
      (ap (x = v) (x' = v) old unfold push normal)
      (retraction-preconcat W x x' v a tail)

#section span-cocone-target-transport

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def postcompose-span-cocone-with-arrow uses (extext A seg-A x y w f g)
  ( v u : A)
  ( h : hom A v u)
  ( (s , (r , p)) : span-cocone-data A seg-A x y w f g v)
  : span-cocone-data A seg-A x y w f g u
  :=
    let W := hom A x u in
    let sr := comp-is-segal A seg-A w v u s h in
    let rr := comp-is-segal A seg-A y v u r h in
    let c := comp-is-segal A seg-A x y v f r in
    let d := comp-is-segal A seg-A x w v g s in
    let post := postcomp-is-segal A seg-A v u h x in
    (sr , (rr , triple-concat W (comp-is-segal A seg-A x y u f rr) (post c) (post d)
      (comp-is-segal A seg-A x w u g sr)
      (rev-associative-is-segal extext A seg-A x y v u f r h)
      (ap (hom A x v) W c d post p)
      (associative-is-segal extext A seg-A x w v u g s h)))

#def postcompose-span-cocone-with-identity uses (extext A seg-A x y w f g)
  ( v : A)
  ( c : span-cocone-data A seg-A x y w f g v)
  : postcompose-span-cocone-with-arrow v v (id-hom A v) c = c
  :=
    let (s , (r , p)) := c in
    let R := hom A y v in
    let S := hom A w v in
    let H := hom A x v in
    let F := comp-is-segal A seg-A x y v f in
    let G := comp-is-segal A seg-A x w v g in
    let post := postcomp-is-segal A seg-A v v (id-hom A v) x in
    let terminal-units := comp-id-is-segal A seg-A x v in
    let r-id := comp-is-segal A seg-A y v v r (id-hom A v) in
    let s-id := comp-is-segal A seg-A w v v s (id-hom A v) in
    let r-path := comp-id-is-segal A seg-A y v r in
    let s-path := comp-id-is-segal A seg-A w v s in
    let c0 := F r in
    let d0 := G s in
    let a := associative-is-segal extext A seg-A x y v v f r (id-hom A v) in
    let b := associative-is-segal extext A seg-A x w v v g s (id-hom A v) in
    let moved := ap H H c0 d0 post p in
    let raw := triple-concat H (F r-id) (post c0) (post d0) (G s-id)
      (rev H (post c0) (F r-id) a) moved b in
    let commute := concat ((post c0) = d0)
      (concat H (post c0) (post d0) d0 moved (terminal-units d0))
      (concat H (post c0) c0 d0 (terminal-units c0) (ap H H c0 d0 (identity H) p))
      (concat H (post c0) c0 d0 (terminal-units c0) p)
      (nat-htpy H H post (identity H) terminal-units c0 d0 p)
      (concat-eq-right H (post c0) c0 d0 (terminal-units c0) (ap H H c0 d0 (identity H) p) p (ap-id H c0 d0 p)) in
    path-in-homotopy-pullback-from-leg-paths R S H F G r-id r s-id s r-path s-path raw p
      (postcomposed-square-path-with-coordinate-units H (post c0) (F r-id) (post d0) (G s-id) c0 d0
        a b moved (ap R H r-id r F r-path) (ap S H s-id s G s-path) p (terminal-units c0) (terminal-units d0)
        (segal-associator-right-identity-coherence extext A seg-A x y v f r)
        (segal-associator-right-identity-coherence extext A seg-A x w v g s) commute)

#def transport-span-cocone-along-target-path uses (extext A seg-A x y w f g)
  ( v u : A)
  ( e : v = u)
  ( c : span-cocone-data A seg-A x y w f g v)
  : transport A (span-cocone-data A seg-A x y w f g) v u e c =
    postcompose-span-cocone-with-arrow v u (first (iso-eq A seg-A v u e)) c
  :=
    let C := span-cocone-data A seg-A x y w f g in
    ind-path A v (\ u' e' → transport A C v u' e' c =
      postcompose-span-cocone-with-arrow v u' (first (iso-eq A seg-A v u' e')) c)
      (rev (C v) (postcompose-span-cocone-with-arrow v v (id-hom A v) c) c
        (postcompose-span-cocone-with-identity v c)) u e

#end span-cocone-target-transport

#section rezk-span-cocone-target-transport

#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def transport-span-cocone-along-rezk-isomorphism uses (extext A rezk-A x y w f g)
  ( v u : A)
  ( κ : Iso A (first rezk-A) v u)
  ( c : span-cocone-data A (first rezk-A) x y w f g v)
  : transport A (span-cocone-data A (first rezk-A) x y w f g) v u (eq-iso-is-rezk A rezk-A v u κ) c =
    postcompose-span-cocone-with-arrow extext A (first rezk-A) x y w f g v u (first κ) c
  :=
    let seg-A := first rezk-A in
    let C := span-cocone-data A seg-A x y w f g in
    let e := eq-iso-is-rezk A rezk-A v u κ in
    let ι := iso-eq A seg-A v u e in
    let post := \ (i : Iso A seg-A v u) → postcompose-span-cocone-with-arrow extext A seg-A x y w f g v u (first i) c in
    concat (C u) (transport A C v u e c) (post ι) (post κ)
      (transport-span-cocone-along-target-path extext A seg-A x y w f g v u e c)
      (ap (Iso A seg-A v u) (C u) ι κ post (compute-iso-eq-eq-iso-is-rezk A rezk-A v u κ))

#def is-pullback-postcompose-span-cocone-along-rezk-isomorphism
  uses (extext A rezk-A x y w f g)
  ( v u : A)
  ( κ : Iso A (first rezk-A) v u)
  ( c : span-cocone-data A (first rezk-A) x y w f g v)
  ( universal : is-pullback-span-cocone A (first rezk-A) x y w f g extext v c)
  : is-pullback-span-cocone A (first rezk-A) x y w f g extext u
    (postcompose-span-cocone-with-arrow extext A (first rezk-A) x y w f g v u (first κ) c)
  :=
    let seg-A := first rezk-A in
    let C := span-cocone-data A seg-A x y w f g in
    let PB := is-pullback-span-cocone A seg-A x y w f g extext in
    let e := eq-iso-is-rezk A rezk-A v u κ in
    let lifted := ind-path A v (\ u' e' → PB u' (transport A C v u' e' c)) universal u e in
    transport (C u) (PB u) (transport A C v u e c)
      (postcompose-span-cocone-with-arrow extext A seg-A x y w f g v u (first κ) c)
      (transport-span-cocone-along-rezk-isomorphism v u κ c) lifted

#end rezk-span-cocone-target-transport
```
