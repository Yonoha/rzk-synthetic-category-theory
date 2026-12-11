# A supplied looped pullback square on the chosen mixed-fiber boundary

Transport the actual loop image of a supplied square to the chosen mixed
fiber. The two boundary equations determine the new legs and the lifted
coherence path. The comparison retains the full image cocone and its
representable pullback witness.

See Cnossen, Definitions 1.7.1 and 1.7.16 and Theorem 4.2.2,
Riehl–Shulman, Propositions 5.8–5.9 and Lemma 10.7, and HoTT Book §2.7.

```rzk
#lang rzk-1

#section cocone-with-prescribed-transported-legs

#variable A : U
#variable seg-A : is-segal A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def span-cocone-with-prescribed-transported-legs uses (A seg-A x y w f g)
  ( v u : A)
  ( e : v = u)
  ( r : hom A y v)
  ( s : hom A w v)
  ( d : span-cocone-data A seg-A x y w f g u)
  ( hr : transport A (hom A y) v u e r = first (second d))
  ( hs : transport A (hom A w) v u e s = first d)
  : let C := span-cocone-data A seg-A x y w f g in
    Σ (p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s) ,
      transport A C v u e (s , (r , p)) = d
  :=
    let C := span-cocone-data A seg-A x y w f g in
    let R := hom A y v in
    let S := hom A w v in
    let F := comp-is-segal A seg-A x y v f in
    let G := comp-is-segal A seg-A x w v g in
    let P := F r = G s in
    let Base := \ (r' : R) (s' : S) (q : F r' = G s') →
      Σ (p : P) , (s , (r , p)) =_{C v} (s' , (r' , q)) in
    let at-refl := \ ((s' , (r' , q)) : C v) (pr : r = r') (ps : s = s') →
      ind-path S s
        (\ s'' ps' → (r'' : R) → (pr' : r = r'') → (q' : F r'' = G s'') → Base r'' s'' q')
        (\ r'' pr' → ind-path R r
          (\ r''' _ → (q' : F r''' = G s) → Base r''' s q') (\ q' → (q' , refl)) r'' pr')
        s' ps r' pr q in
    ind-path A v
      (\ u' e' → (d' : C u') →
        (transport A (hom A y) v u' e' r = first (second d')) →
        (transport A (hom A w) v u' e' s = first d') →
        Σ (p : P) , transport A C v u' e' (s , (r , p)) = d')
      at-refl u e d hr hs

#end cocone-with-prescribed-transported-legs

#section normalize-supplied-looped-cocone

#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A (first rezk-A) z zero-z
#variable loop-equiv : is-equiv A A
  (\ (u : A) → first (chosen-loop-square-from-fibers extext A (first rezk-A) z zero-z fibers u))
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A (first rezk-A) x y v f r = comp-is-segal A (first rezk-A) x w v g s
#variable universal : has-pullback-hom-mapping-property extext A (first rezk-A) x y w v f g r s p

#def normalized-supplied-looped-pullback-cocone
  uses (extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  : let seg-A := first rezk-A in
    let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Ff := ap-hom A A O x y f in
    let Fg := ap-hom A A O x w g in
    let C := span-cocone-data A seg-A (O x) (O y) (O w) Ff Fg in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let e := eq-iso-is-rezk A rezk-A a (O v) κ in
    let looped := ap-span-cocone A A seg-A seg-A O x y w f g v (s , (r , p)) in
    Σ (q : comp-is-segal A seg-A (O x) (O y) a Ff dy = comp-is-segal A seg-A (O x) (O w) a Fg dw) ,
      product
        (has-pullback-hom-mapping-property extext A seg-A (O x) (O y) (O w) a Ff Fg dy dw q)
        (product
          (transport A C a (O v) e (dw , (dy , q)) = looped)
          (postcompose-span-cocone-with-arrow extext A seg-A (O x) (O y) (O w) Ff Fg
            a (O v) (first κ) (dw , (dy , q)) = looped))
  :=
    let seg-A := first rezk-A in
    let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let Ff := ap-hom A A O x y f in
    let Fg := ap-hom A A O x w g in
    let C := span-cocone-data A seg-A (O x) (O y) (O w) Ff Fg in
    let PB := is-pullback-span-cocone A seg-A (O x) (O y) (O w) Ff Fg extext in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let (κy , κw) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism-on-legs
      extext A seg-A z zero-z fibers x y w v f g r s p universal in
    let e := eq-iso-is-rezk A rezk-A a (O v) κ in
    let looped := ap-span-cocone A A seg-A seg-A O x y w f g v (s , (r , p)) in
    let Ry := hom A (O y) (O v) in
    let Rw := hom A (O w) (O v) in
    let eq-y := concat Ry (transport A (hom A (O y)) a (O v) e dy)
      (comp-is-segal A seg-A (O y) a (O v) dy (first κ)) (ap-hom A A O y v r)
      (transport-hom-along-rezk-isomorphism A rezk-A (O y) a (O v) κ dy) κy in
    let eq-w := concat Rw (transport A (hom A (O w)) a (O v) e dw)
      (comp-is-segal A seg-A (O w) a (O v) dw (first κ)) (ap-hom A A O w v s)
      (transport-hom-along-rezk-isomorphism A rezk-A (O w) a (O v) κ dw) κw in
    let (q , cert) := span-cocone-with-prescribed-transported-legs A seg-A (O x) (O y) (O w) Ff Fg
      a (O v) e dy dw looped eq-y eq-w in
    let normalized : C a := (dw , (dy , q)) in
    let image := transport A C a (O v) e normalized in
    let post := postcompose-span-cocone-with-arrow extext A seg-A (O x) (O y) (O w) Ff Fg a (O v) (first κ) normalized in
    let image-pb := first (iff-has-pullback-hom-mapping-property-image-is-equiv
      extext A A seg-A seg-A O loop-equiv x y w v f g r s p) universal in
    let back-pb := transport (C (O v)) (PB (O v)) looped image
      (rev (C (O v)) image looped cert) image-pb in
    let normalized-pb := ind-path A a
      (\ u e' → PB u (transport A C a u e' normalized) → PB a normalized)
      (identity (PB a normalized)) (O v) e back-pb in
    let post-comp := transport-span-cocone-along-rezk-isomorphism
      extext A rezk-A (O x) (O y) (O w) Ff Fg a (O v) κ normalized in
    (q , (normalized-pb , (cert , concat (C (O v)) post image looped
      (rev (C (O v)) image post post-comp) cert)))

#end normalize-supplied-looped-cocone
```
