# Localization descends on the total space

Let $A\to L$ be a marked localization with Rezk target. A family
$P$ on $L$ is pulled back to $A$. Each marked arrow becomes a path
in $L$, so its transport lifts give a marking on the total type
over $A$. If $P$ is inner then these chosen lifts are cocartesian,
and the map of total types inverts the lifted marks.

Assume that $\sum_{l:L}(P(l)\to S)$ is Rezk for the Rezk test targets
$S$. This is a condition on the mapping families themselves. Then
the map on total types is a localization at the lifted marking.
In particular, when a family on the source is classified by
an inverting map as in the preceding descent module, the descended
projection and its total-space localization can be checked in this
form. The argument uses marked extension of sections and the
pointwise test for invertibility over a path.

```rzk
#lang rzk-1

#def is-iso-total-arrow-of-lift-path
  ( B : U)
  ( P : B → U)
  ( seg-E : is-segal (total-type B P))
  ( x y : B)
  ( p : x = y)
  ( v : hom B x y)
  ( p-arrow : hom-eq B x y p = v)
  ( z : P x)
  : is-iso-arrow (total-type B P) seg-E (x , z) (y , transport B P x y p z)
      (\ t → (v t , lift-path-in-family B P x y p v p-arrow z t))
  :=
    let E : U := total-type B P in
    let test : (y' : B) → (p' : x = y') → (v' : hom B x y') → (hom-eq B x y' p' = v') → U :=
      \ y' p' v' h → is-iso-arrow E seg-E (x , z) (y' , transport B P x y' p' z)
        (\ t → (v' t , lift-path-in-family B P x y' p' v' h z t)) in
    ind-path B x (\ y' p' → (v' : hom B x y') → (h : hom-eq B x y' p' = v') → test y' p' v' h)
      (\ v' → ind-path (hom B x x) (id-hom B x) (\ v'' h → test x refl v'' h)
        (is-iso-arrow-id-hom E seg-E (x , z)) v')
      y p v p-arrow

#section lifted-marking-along-localization

#variables A L : U
#variable W : marking A
#variable rezk-L : is-rezk L
#variable eta : A → L
#variable inverts : sends-marked-arrows-to-isos A W L (first rezk-L) eta
#variable P : L → U
#variable inner-P : is-inner-family L P
#variable funext : FunExt
#variable extext : ExtExt
#variable universal : is-marked-localization A L W (first rezk-L) eta inverts

#def mark-indices uses (A W) : U := first W
#def mark-source uses (A W) : mark-indices → A := first (second W)
#def mark-target uses (A W) : mark-indices → A := first (second (second W))
#def mark-arrow uses (A W)
  (w : mark-indices)
  : hom A (mark-source w) (mark-target w)
  := second (second (second W)) w

#def mark-image uses (A L W eta)
  (w : mark-indices)
  : hom L (eta (mark-source w)) (eta (mark-target w))
  := \ t → eta (mark-arrow w t)

#def marked-image-path uses (A L W rezk-L eta inverts)
  (w : mark-indices)
  : eta (mark-source w) = eta (mark-target w)
  :=
    eq-iso-is-rezk L rezk-L (eta (mark-source w)) (eta (mark-target w))
      (mark-image w , inverts w)

#def marked-image-path-arrow uses (A L W rezk-L eta inverts)
  (w : mark-indices)
  : hom-eq L (eta (mark-source w)) (eta (mark-target w)) (marked-image-path w) = mark-image w
  :=
    compute-first-iso-eq-eq-iso-is-rezk L rezk-L (eta (mark-source w)) (eta (mark-target w))
      (mark-image w , inverts w)

#def localization-source-total uses (A L eta P)
  : U
  := total-type A (\ a → P (eta a))

#def localization-target-total uses (L P)
  : U
  := total-type L P

#def localization-total-map uses (A L eta P)
  : localization-source-total → localization-target-total
  := \ (a , z) → (eta a , z)

#def lifted-mark-index uses (A L W eta P)
  : U
  := Σ (w : mark-indices) , P (eta (mark-source w))

#def lifted-mark-source uses (A L W eta P)
  : lifted-mark-index → localization-source-total
  := \ (w , z) → (mark-source w , z)

#def lifted-mark-target uses (A L W rezk-L eta inverts P)
  : lifted-mark-index → localization-source-total
  :=
    \ (w , z) → (mark-target w ,
      transport L P (eta (mark-source w)) (eta (mark-target w)) (marked-image-path w) z)

#def lifted-mark-arrow uses (A L W rezk-L eta inverts P)
  ( j : lifted-mark-index)
  : hom localization-source-total (lifted-mark-source j) (lifted-mark-target j)
  :=
    let (w , z) := j in
    \ t → (mark-arrow w t ,
      lift-path-in-family L P (eta (mark-source w)) (eta (mark-target w))
        (marked-image-path w) (mark-image w) (marked-image-path-arrow w) z t)

#def marking-by-lifts uses (A L W rezk-L eta inverts P)
  : marking localization-source-total
  := (lifted-mark-index , (lifted-mark-source , (lifted-mark-target , lifted-mark-arrow)))

#def lifted-marks-are-cocartesian uses (A L W rezk-L eta inverts P inner-P)
  ( j : lifted-mark-index)
  : is-cocartesian-arrow A (mark-source (first j)) (mark-target (first j)) (mark-arrow (first j))
      (\ a → P (eta a)) (second (lifted-mark-source j)) (second (lifted-mark-target j))
      (\ t → second (lifted-mark-arrow j t))
  :=
    let (w , z) := j in
    let cocart := is-cocartesian-lift-path-in-family L P inner-P
      (eta (mark-source w)) (eta (mark-target w)) (marked-image-path w) (mark-image w) (marked-image-path-arrow w) z in
    \ c v r sigma q h → cocart (eta c) (\ t → eta (v t)) (\ t → eta (r t)) (\ ts → eta (sigma ts)) q h

#def total-map-inverts-lifts uses (A L W rezk-L eta inverts P inner-P)
  : sends-marked-arrows-to-isos localization-source-total marking-by-lifts localization-target-total
      (is-segal-total-type-is-inner L P inner-P) localization-total-map
  :=
    \ (w , z) → is-iso-total-arrow-of-lift-path L P (is-segal-total-type-is-inner L P inner-P)
      (eta (mark-source w)) (eta (mark-target w))
      (marked-image-path w) (mark-image w) (marked-image-path-arrow w) z

#def equiv-marked-mapping-sections-to-total-maps
  uses (A L W rezk-L eta inverts P funext extext)
  ( S : U)
  ( rezk-S : is-rezk S)
  ( rezk-T : is-rezk (total-type L (\ l → P l → S)))
  : Equiv
      (marked-sections A W L (first rezk-L) (\ l → P l → S) (first rezk-T) (eta , inverts))
      (maps-inverting-marking localization-source-total marking-by-lifts S (first rezk-S))
  :=
    let T : U := total-type L (\ l → P l → S) in
    let E : U := localization-source-total in
    let V : U := (a : A) → P (eta a) → S in
    let assemble : V → (E → S) := \ h (a , z) → h a z in
    let split : (E → S) → V := \ f a z → f (a , z) in
    let mark-total : (E → S) → U :=
      sends-marked-arrows-to-isos E marking-by-lifts S (first rezk-S) in
    let mark-graph : V → U := \ g →
      sends-marked-arrows-to-isos A W T (first rezk-T) (\ a → (eta a , g a)) in
    let on-marks : (g : V) → iff (mark-graph g) (mark-total (assemble g)) :=
      \ g →
        let check := \ (w : mark-indices) →
          iff-iso-arrow-of-mapping-family-over-path funext extext L S P rezk-L (first rezk-S) rezk-T
            (eta (mark-source w)) (eta (mark-target w)) (marked-image-path w) (mark-image w) (marked-image-path-arrow w)
            (g (mark-source w)) (g (mark-target w)) (\ t → g (mark-arrow w t)) in
        (\ c (w , z) → first (check w) (c w) z , \ c w → second (check w) (\ z → c (w , z))) in
    equiv-comp (total-type V mark-graph) (total-type V (\ g → mark-total (assemble g))) (total-type (E → S) mark-total)
      (total-equiv-family-of-equiv V mark-graph (\ g → mark-total (assemble g))
        (\ g → equiv-iff-is-prop-is-prop (mark-graph g) (mark-total (assemble g))
          (is-prop-sends-marked-arrows-to-isos funext extext A W T (first rezk-T) (\ a → (eta a , g a)))
          (is-prop-sends-marked-arrows-to-isos funext extext E marking-by-lifts S (first rezk-S) (assemble g))
          (on-marks g)))
      (equiv-total-pullback-is-equiv V (E → S) assemble ((split , \ _ → refl) , (split , \ _ → refl)) mark-total)

#def is-equiv-total-localization-restriction-at-fixed-target
  uses (A L W rezk-L eta inverts P inner-P funext extext universal)
  ( S : U)
  ( rezk-S : is-rezk S)
  ( rezk-T : is-rezk (total-type L (\ l → P l → S)))
  : is-equiv (localization-target-total → S) (maps-inverting-marking localization-source-total marking-by-lifts S (first rezk-S))
      (restrict-locally-inverting-map localization-source-total localization-target-total marking-by-lifts
        (is-segal-total-type-is-inner L P inner-P) localization-total-map total-map-inverts-lifts S (first rezk-S))
  :=
    let E : U := localization-source-total in
    let F : U := localization-target-total in
    let seg-F : is-segal F := is-segal-total-type-is-inner L P inner-P in
    let Q : L → U := \ l → P l → S in
    let K : U := marked-sections A W L (first rezk-L) Q (first rezk-T) (eta , inverts) in
    let M : U := maps-inverting-marking E marking-by-lifts S (first rezk-S) in
    let section-extension := is-equiv-restrict-marked-sections funext extext A L W rezk-L eta inverts universal Q rezk-T in
    let section-restriction : ((l : L) → Q l) → K := \ s →
      (\ a → s (eta a) ,
        second (restrict-locally-inverting-map A L W (first rezk-L) eta inverts
          (total-type L Q) (first rezk-T) (\ l → (l , s l)))) in
    let composite : Equiv (F → S) M :=
      equiv-triple-comp (F → S) ((l : L) → Q l) K M
        (equiv-dependent-curry L P (\ _ _ → S))
        (section-restriction , section-extension)
        (equiv-marked-mapping-sections-to-total-maps S rezk-S rezk-T) in
    let restrict := restrict-locally-inverting-map E F marking-by-lifts seg-F localization-total-map
      total-map-inverts-lifts S (first rezk-S) in
    is-equiv-homotopy (F → S) M restrict (first composite)
      (\ f →
        let h : E → S := \ e → f (localization-total-map e) in
        let r := second (restrict f) in
        let s := second (first composite f) in
        eq-eq-fiber-Σ (E → S) (sends-marked-arrows-to-isos E marking-by-lifts S (first rezk-S)) h r s
          (first (is-prop-sends-marked-arrows-to-isos funext extext E marking-by-lifts S (first rezk-S) h r s)))
      (second composite)

#def localization-total-type-at-lifted-marks
  uses (A L W rezk-L eta inverts P inner-P funext extext universal)
  ( mapping-families-rezk : (S : U) → is-rezk S → is-rezk (total-type L (\ l → P l → S)))
  : is-marked-localization localization-source-total localization-target-total marking-by-lifts
      (is-segal-total-type-is-inner L P inner-P) localization-total-map total-map-inverts-lifts
  :=
    \ S rezk-S → is-equiv-total-localization-restriction-at-fixed-target S rezk-S (mapping-families-rezk S rezk-S)

#end lifted-marking-along-localization
```
