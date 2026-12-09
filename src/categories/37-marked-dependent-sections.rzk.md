# Extending marked dependent sections

The mapping property of a marked localization gives a relative
extension property. Apply it to the base of a family and to its
total type. A marked map to the total type is a marked map to the
base together with a dependent section whose graph inverts the
marks. The base inverse witnesses are propositions, which lets us
take the fiber of restriction over a specified map to the base.

```rzk
#lang rzk-1

#def marked-sections
  ( A : U)
  ( W : marking A)
  ( B : U)
  ( seg-B : is-segal B)
  ( P : B → U)
  ( seg-E : is-segal (total-type B P))
  ( base : maps-inverting-marking A W B seg-B)
  : U
  :=
    Σ (s : (a : A) → P (first base a)) ,
      sends-marked-arrows-to-isos A W (total-type B P) seg-E (\ a → (first base a , s a))

#def path-marked-section-of-proof-change
  ( A : U)
  ( W : marking A)
  ( B : U)
  ( seg-B : is-segal B)
  ( P : B → U)
  ( seg-E : is-segal (total-type B P))
  ( f : A → B)
  ( r s : sends-marked-arrows-to-isos A W B seg-B f)
  ( p : r = s)
  ( k : marked-sections A W B seg-B P seg-E (f , r))
  : ((f , r) , k) =_{Σ (base : maps-inverting-marking A W B seg-B) , marked-sections A W B seg-B P seg-E base}
    ((f , s) , k)
  :=
    ind-path (sends-marked-arrows-to-isos A W B seg-B f) r
      (\ s' p' →
        ((f , r) , k) =_{Σ (base : maps-inverting-marking A W B seg-B) , marked-sections A W B seg-B P seg-E base}
          ((f , s') , k))
      refl s p

#def equiv-marked-maps-to-marked-sections
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( W : marking A)
  ( B : U)
  ( seg-B : is-segal B)
  ( P : B → U)
  ( seg-E : is-segal (total-type B P))
  : Equiv (maps-inverting-marking A W (total-type B P) seg-E)
      (Σ (base : maps-inverting-marking A W B seg-B) , marked-sections A W B seg-B P seg-E base)
  :=
    let E : U := total-type B P in
    let M : U := maps-inverting-marking A W B seg-B in
    let T : U := maps-inverting-marking A W E seg-E in
    let fiber : M → U := marked-sections A W B seg-B P seg-E in
    let (marks , (src , (tgt , arrow))) := W in
    let base-proof : (h : A → E) → sends-marked-arrows-to-isos A W E seg-E h →
      sends-marked-arrows-to-isos A W B seg-B (\ a → first (h a)) :=
      \ h cert w → ap-hom-is-iso-arrow E B seg-E seg-B (projection-total-type B P)
        (h (src w)) (h (tgt w)) (\ t → h (arrow w t)) (cert w) in
    let split : T → total-type M fiber :=
      \ (h , cert) → ((\ a → first (h a) , base-proof h cert) , (\ a → second (h a) , cert)) in
    let join : total-type M fiber → T :=
      \ ((g , _) , (s , cert)) → (\ a → (g a , s a) , cert) in
    (split , ((join , \ _ → refl) , (join , \ ((g , m) , k) →
      let n := base-proof (\ a → (g a , first k a)) (second k) in
      path-marked-section-of-proof-change A W B seg-B P seg-E g n m
        (first (is-prop-sends-marked-arrows-to-isos funext extext A W B seg-B g n m)) k)))

#def is-equiv-restrict-marked-sections
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A L : U)
  ( W : marking A)
  ( rezk-L : is-rezk L)
  ( eta : A → L)
  ( inverts : sends-marked-arrows-to-isos A W L (first rezk-L) eta)
  ( universal : is-marked-localization A L W (first rezk-L) eta inverts)
  ( P : L → U)
  ( rezk-E : is-rezk (total-type L P))
  : is-equiv
      ((l : L) → P l)
      (marked-sections A W L (first rezk-L) P (first rezk-E) (eta , inverts))
      (\ s →
        (\ a → s (eta a) ,
          second (restrict-locally-inverting-map A L W (first rezk-L) eta inverts (total-type L P)
            (first rezk-E) (\ l → (l , s l)))))
  :=
    let E : U := total-type L P in
    let seg-E : is-segal E := first rezk-E in
    let seg-L : is-segal L := first rezk-L in
    let M : U := maps-inverting-marking A W L seg-L in
    let D : (L → L) → U := \ f → (l : L) → P (f l) in
    let C : M → U := marked-sections A W L seg-L P seg-E in
    let base : (L → L) → M := restrict-locally-inverting-map A L W seg-L eta inverts L seg-L in
    let r : (L → E) → maps-inverting-marking A W E seg-E :=
      restrict-locally-inverting-map A L W seg-L eta inverts E seg-E in
    let map : (f : L → L) → D f → C (base f) :=
      \ f s → (\ a → s (eta a) , second (r (\ l → (f l , s l)))) in
    let raw-split : Equiv (L → E) (total-type (L → L) D) := equiv-choice L (\ _ → L) (\ _ → P) in
    let marked-split := equiv-marked-maps-to-marked-sections funext extext A W L seg-L P seg-E in
    let composite : Equiv (total-type (L → L) D) (total-type M C) :=
      equiv-triple-comp (total-type (L → L) D) (L → E) (maps-inverting-marking A W E seg-E) (total-type M C)
        (inv-equiv (L → E) (total-type (L → L) D) raw-split)
        (r , universal E rezk-E) marked-split in
    let total-map : total-type (L → L) D → total-type M C :=
      \ (f , s) → (base f , map f s) in
    let total-equiv :=
      is-equiv-homotopy (total-type (L → L) D) (total-type M C) total-map (first composite)
        (\ (f , s) →
          let g : A → L := \ a → f (eta a) in
          let n := second (first (first composite (f , s))) in
          let m := second (base f) in
          path-marked-section-of-proof-change A W L seg-L P seg-E g m n
            (first (is-prop-sends-marked-arrows-to-isos funext extext A W L seg-L g m n))
            (map f s))
        (second composite) in
    is-homotopy-cartesian-is-horizontal-equiv (L → L) D M C base map
      (universal L rezk-L) total-equiv (identity L)
```
