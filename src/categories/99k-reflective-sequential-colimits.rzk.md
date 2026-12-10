# Sequential descent for reflective colimits

Realise the walking sequence by attaching one realised interval
between each pair of successive points. A sequence of arrows
then gives a diagram, with computation on its stages and
successor edges. Sequential descent in an arrow category
transfers to Artin gluing by the two colimit projections. This
gives the limit step in
[Sattler–Wärn, Lemma 4.5](https://arxiv.org/pdf/2603.28688#page=16).

```rzk
#lang rzk-1

#data sequence-endpoint := sequence-edge-start | sequence-edge-end

#def sequence-edge-endpoints : U := product sequence-index sequence-endpoint

#def sequence-intervals : U := dependent-shape-total 2 Δ¹ (\ _ → sequence-index)

#def sequence-endpoint-stage
  ( (n , e) : sequence-edge-endpoints)
  : sequence-index
  := rec-sequence-endpoint sequence-index n (sequence-next n) e

#def sequence-endpoint-on-interval
  ( (n , e) : sequence-edge-endpoints)
  : sequence-intervals
  :=
    rec-sequence-endpoint sequence-intervals
      (shape-total-point 2 Δ¹ (\ _ → sequence-index) 0₂ n)
      (shape-total-point 2 Δ¹ (\ _ → sequence-index) 1₂ n) e

#def realised-walking-sequence : U :=
  homotopy-pushout sequence-edge-endpoints sequence-index sequence-intervals
    sequence-endpoint-stage sequence-endpoint-on-interval

#def realised-sequence-stage
  : sequence-index → realised-walking-sequence
  :=
    pushout-left sequence-edge-endpoints sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval

#def realised-sequence-interval
  ( n : sequence-index)
  ( t : Δ¹)
  : realised-walking-sequence
  :=
    pushout-right sequence-edge-endpoints sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval
      (shape-total-point 2 Δ¹ (\ _ → sequence-index) t n)

#def realised-sequence-diagram
  ( C : U)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  : realised-walking-sequence → C
  :=
    let eval := rec-dependent-shape-total 2 Δ¹ (\ _ → sequence-index) C (\ t n → u n t) in
    let agree : (z : sequence-edge-endpoints) → S (sequence-endpoint-stage z) = eval (sequence-endpoint-on-interval z) :=
      \ (n , e) → ind-sequence-endpoint
        (\ d → S (sequence-endpoint-stage (n , d)) = eval (sequence-endpoint-on-interval (n , d))) refl refl e in
    rec-homotopy-pushout sequence-edge-endpoints sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval C S eval agree

#def sequence-successor-arrows-belong-to-class
  ( C : U)
  ( K : arrow-class C)
  ( S : realised-walking-sequence → C)
  : U
  :=
    (n : sequence-index) → K (S (realised-sequence-interval n 0₂)) (S (realised-sequence-interval n 1₂))
      (\ t → S (realised-sequence-interval n t))

#def sequential-colimit-legs-belong-to-arrow-class
  ( C : U)
  ( K : arrow-class C)
  : U
  :=
    let I := realised-walking-sequence in
    (S : I → C) → (c : colimit I C S) →
    sequence-successor-arrows-belong-to-class C K S →
    (i : I) → K (S i) (first (first c)) (\ t → second (first c) t i)

#def arrow-sequence-descent
  ( B : U)
  : U
  :=
    let I := realised-walking-sequence in
    let C := artin-gluing B B (identity B) in
    let K := is-cartesian-artin-gluing-arrow B B (identity B) in
    (S : I → C) → (c : cocone I C S) → arrow-cocone-has-colimit-projections I B S c →
    sequence-successor-arrows-belong-to-class C K S →
    (i : I) → K (S i) (first c) (\ t → second c t i)

#def artin-gluing-cartesian-sequential-colimit-legs
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : realised-walking-sequence → A) → colimit realised-walking-sequence A F)
  ( colims-B : (F : realised-walking-sequence → B) → colimit realised-walking-sequence B F)
  ( preserves : preserves-colimits-of-shape realised-walking-sequence A B p)
  ( descent : arrow-sequence-descent B)
  : sequential-colimit-legs-belong-to-arrow-class (artin-gluing A B p) (is-cartesian-artin-gluing-arrow A B p)
  :=
    let I := realised-walking-sequence in
    let C := artin-gluing A B p in
    let Ar := artin-gluing B B (identity B) in
    let j := artin-gluing-into-arrows A B p in
    let transfer := is-cartesian-artin-gluing-arrow-iff-image-is-cartesian extext A B seg-B p in
    \ S c steps i →
      second (transfer (S i) (first (first c)) (\ t → second (first c) t i))
        (descent (\ z → j (S z)) (postcompose-cocone-with-map I C Ar S j (first c))
          (artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
            funext extext I A B seg-A seg-B p colims-A colims-B preserves S c)
          (\ n → first (transfer (S (realised-sequence-interval n 0₂)) (S (realised-sequence-interval n 1₂))
            (\ t → S (realised-sequence-interval n t))) (steps n)) i)

#def initial-leg-of-realised-sequence-colimit-belongs-to-arrow-class
  ( C : U)
  ( K : arrow-class C)
  ( descent : sequential-colimit-legs-belong-to-arrow-class C K)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( c : colimit realised-walking-sequence C (realised-sequence-diagram C S u))
  ( steps : (n : sequence-index) → K (S n) (S (sequence-next n)) (u n))
  : K (S sequence-zero) (first (first c)) (\ t → second (first c) t (realised-sequence-stage sequence-zero))
  :=
    descent (realised-sequence-diagram C S u) c steps (realised-sequence-stage sequence-zero)
```


## Sections and the endpoint conditions

A section over the realised walking sequence is specified by
values at the stages and one interval section per edge. The
endpoint conditions use transport along the attaching paths.
This description also works for dependent families.

```rzk
#def sequence-endpoint-path
  ( e : sequence-edge-endpoints)
  : realised-sequence-stage (sequence-endpoint-stage e) =
    pushout-right sequence-edge-endpoints sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval (sequence-endpoint-on-interval e)
  :=
    pushout-glue sequence-edge-endpoints sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval e

#def transported-sequence-stage-value
  ( P : realised-walking-sequence → U)
  ( f : (n : sequence-index) → P (realised-sequence-stage n))
  ( e : sequence-edge-endpoints)
  : P (pushout-right sequence-edge-endpoints sequence-index sequence-intervals
      sequence-endpoint-stage sequence-endpoint-on-interval (sequence-endpoint-on-interval e))
  :=
    transport-for-path-constructor realised-walking-sequence P
      (realised-sequence-stage (sequence-endpoint-stage e))
      (pushout-right sequence-edge-endpoints sequence-index sequence-intervals
        sequence-endpoint-stage sequence-endpoint-on-interval (sequence-endpoint-on-interval e))
      (sequence-endpoint-path e) (f (sequence-endpoint-stage e))

#def sequence-section-intervals-with-endpoints
  ( P : realised-walking-sequence → U)
  ( f : (n : sequence-index) → P (realised-sequence-stage n))
  ( n : sequence-index)
  : U
  :=
    (t : Δ¹) → P (realised-sequence-interval n t)
      [ t ≡ 0₂ ↦ transported-sequence-stage-value P f (n , sequence-edge-start)
      , t ≡ 1₂ ↦ transported-sequence-stage-value P f (n , sequence-edge-end)]

#def equiv-sequence-interval-sections
  ( funext : FunExt)
  ( P : realised-walking-sequence → U)
  : Equiv
      ((r : sequence-intervals) → P (pushout-right sequence-edge-endpoints sequence-index sequence-intervals
          sequence-endpoint-stage sequence-endpoint-on-interval r))
      ((n : sequence-index) → (t : Δ¹) → P (realised-sequence-interval n t))
  :=
    let R := sequence-intervals in
    let right := pushout-right sequence-edge-endpoints sequence-index R sequence-endpoint-stage sequence-endpoint-on-interval in
    let Q : R → U := \ r → P (right r) in
    let Section := (r : R) → Q r in
    let Values := (n : sequence-index) → (t : Δ¹) → P (realised-sequence-interval n t) in
    let eval : Section → Values := \ f n t → f (shape-total-point 2 Δ¹ (\ _ → sequence-index) t n) in
    let assemble : Values → Section :=
      \ k → ind-dependent-shape-total 2 Δ¹ (\ _ → sequence-index) Q (\ t n → k n t) in
    (eval , ((assemble , \ f → eq-htpy funext R Q (assemble (eval f)) f
      (ind-dependent-shape-total 2 Δ¹ (\ _ → sequence-index) (\ r → assemble (eval f) r = f r)
        (\ _ _ → refl))) , (assemble , \ _ → refl)))

#def equiv-interval-extension-and-endpoint-agreement
  ( extext : ExtExt)
  ( P : Δ¹ → U)
  ( a : P 0₂)
  ( b : P 1₂)
  : Equiv
      ((t : Δ¹) → P t [t ≡ 0₂ ↦ a, t ≡ 1₂ ↦ b])
      (Σ (f : (t : Δ¹) → P t) , product (a = f 0₂) (b = f 1₂))
  :=
    let boundary : (t : ∂Δ¹) → P t := \ t → recOR (t ≡ 0₂ ↦ a , t ≡ 1₂ ↦ b) in
    let H := (t : Δ¹) → P t in
    let T : H → U := \ f → (t : ∂Δ¹) → f t = boundary t in
    let E : H → U := \ f → product (a = f 0₂) (b = f 1₂) in
    let normalize : (f : H) → Equiv (T f) (E f) := \ f →
      let split : T f → product (f 0₂ = a) (f 1₂ = b) := \ h → (h 0₂ , h 1₂) in
      let join : product (f 0₂ = a) (f 1₂ = b) → T f :=
        \ (left , right) t → recOR (t ≡ 0₂ ↦ left , t ≡ 1₂ ↦ right) in
      equiv-comp (T f) (product (f 0₂ = a) (f 1₂ = b)) (E f)
        (split , ((join , \ _ → refl) , (join , \ _ → refl)))
        (equiv-product-equivs (f 0₂ = a) (a = f 0₂) (equiv-rev (P 0₂) (f 0₂) a)
          (f 1₂ = b) (b = f 1₂) (equiv-rev (P 1₂) (f 1₂) b)) in
    equiv-comp
      ((t : Δ¹) → P t [t ≡ 0₂ ↦ a, t ≡ 1₂ ↦ b]) (total-type H T) (total-type H E)
      (extension-type-pointwise-weakening extext 2 Δ¹ (\ t → ∂Δ¹ t) P boundary)
      (total-equiv-family-of-equiv H T E normalize)

#def equiv-sequence-sections-and-stage-interval-data
  ( funext : FunExt)
  ( extext : ExtExt)
  ( P : realised-walking-sequence → U)
  : Equiv
      ((i : realised-walking-sequence) → P i)
      (Σ (f : (n : sequence-index) → P (realised-sequence-stage n)) ,
        (n : sequence-index) → sequence-section-intervals-with-endpoints P f n)
  :=
    let J := realised-walking-sequence in
    let R := sequence-intervals in
    let E := sequence-edge-endpoints in
    let right := pushout-right E sequence-index R sequence-endpoint-stage sequence-endpoint-on-interval in
    let L-sec := (n : sequence-index) → P (realised-sequence-stage n) in
    let R-sec := (r : R) → P (right r) in
    let Data := dependent-pushout-cocones E sequence-index R sequence-endpoint-stage sequence-endpoint-on-interval P in
    let agrees : L-sec → R-sec → U := \ f g →
      (e : E) → transported-sequence-stage-value P f e = g (sequence-endpoint-on-interval e) in
    let transpose : Data → (Σ (f : L-sec) , Σ (g : R-sec) , agrees f g) :=
      \ (g , (f , k)) → (f , (g , k)) in
    let untranspose : (Σ (f : L-sec) , Σ (g : R-sec) , agrees f g) → Data :=
      \ (f , (g , k)) → (g , (f , k)) in
    let reorder := equiv-comp ((i : J) → P i) Data (Σ (f : L-sec) , Σ (g : R-sec) , agrees f g)
      (equiv-restrict-to-dependent-pushout-cocone E sequence-index R sequence-endpoint-stage sequence-endpoint-on-interval P funext)
      (transpose , ((untranspose , \ _ → refl) , (untranspose , \ _ → refl))) in
    let Values := (n : sequence-index) → (t : Δ¹) → P (realised-sequence-interval n t) in
    let eval := equiv-sequence-interval-sections funext P in
    let local : (f : L-sec) → Equiv (Σ (g : R-sec) , agrees f g)
      ((n : sequence-index) → sequence-section-intervals-with-endpoints P f n) := \ f →
      let Q : sequence-index → Δ¹ → U := \ n t → P (realised-sequence-interval n t) in
      let a : (n : sequence-index) → Q n 0₂ := \ n → transported-sequence-stage-value P f (n , sequence-edge-start) in
      let b : (n : sequence-index) → Q n 1₂ := \ n → transported-sequence-stage-value P f (n , sequence-edge-end) in
      let C : (n : sequence-index) → ((t : Δ¹) → Q n t) → U :=
        \ n u → product (a n = u 0₂) (b n = u 1₂) in
      let W : Values → U := \ u → (n : sequence-index) → C n (u n) in
      let split : (g : R-sec) → Equiv (agrees f g) (W (first eval g)) :=
        \ g →
          let Y := W (first eval g) in
          let D : E → U := \ e → transported-sequence-stage-value P f e = g (sequence-endpoint-on-interval e) in
          let pack : ((e : E) → D e) → Y := \ h n → (h (n , sequence-edge-start) , h (n , sequence-edge-end)) in
          let join : Y → (e : E) → D e :=
            \ k (n , e) → ind-sequence-endpoint (\ d → D (n , d)) (first (k n)) (second (k n)) e in
          (pack , ((join , \ h → eq-htpy funext E D (join (pack h)) h
            (\ (n , e) → ind-sequence-endpoint (\ d → join (pack h) (n , d) = h (n , d)) refl refl e)) ,
            (join , \ _ → refl))) in
      let from := equiv-comp (Σ (g : R-sec) , agrees f g) (Σ (g : R-sec) , W (first eval g)) (total-type Values W)
        (total-equiv-family-of-equiv R-sec (agrees f) (\ g → W (first eval g)) split)
        (equiv-total-pullback-is-equiv R-sec Values (first eval) (second eval) W) in
      let T : sequence-index → U := \ n → Σ (u : (t : Δ¹) → Q n t) , C n u in
      let unpack : total-type Values W → ((n : sequence-index) → T n) := \ (u , paths) n → (u n , paths n) in
      let pack : ((n : sequence-index) → T n) → total-type Values W :=
        \ k → ((\ n → first (k n)) , (\ n → second (k n))) in
      equiv-triple-comp (Σ (g : R-sec) , agrees f g) (total-type Values W) ((n : sequence-index) → T n)
        ((n : sequence-index) → sequence-section-intervals-with-endpoints P f n)
        from (unpack , ((pack , \ _ → refl) , (pack , \ _ → refl)))
        (equiv-function-equiv-family funext sequence-index T (sequence-section-intervals-with-endpoints P f)
          (\ n → inv-equiv (sequence-section-intervals-with-endpoints P f n) (T n)
            (equiv-interval-extension-and-endpoint-agreement extext (Q n) (a n) (b n)))) in
    equiv-comp ((i : J) → P i) (Σ (f : L-sec) , Σ (g : R-sec) , agrees f g)
      (Σ (f : L-sec) , (n : sequence-index) → sequence-section-intervals-with-endpoints P f n)
      reorder (total-equiv-family-of-equiv L-sec (\ f → Σ (g : R-sec) , agrees f g)
        (\ f → (n : sequence-index) → sequence-section-intervals-with-endpoints P f n) local)
```


## The compatible tower of Hom types

For a diagram realised from an explicit sequence of arrows, the
attaching paths map to reflexivity. Thus transports along those
paths disappear in its cocone sections. The two endpoint
conditions on each interval give one equation between composites
in a Segal target. The resulting description computes the
cocone's leg at every stage.

```rzk
#def transport-hom-family-along-mapped-path
  ( J C : U)
  ( D : J → C)
  ( b : C)
  ( x y : J)
  ( path : x = y)
  ( h : hom C (D x) b)
  : transport-for-path-constructor J (\ i → hom C (D i) b) x y path h =
    transport C (\ a → hom C a b) (D x) (D y) (ap J C x y D path) h
  :=
    ind-path J x
      (\ z p → transport-for-path-constructor J (\ i → hom C (D i) b) x z p h =
        transport C (\ a → hom C a b) (D x) (D z) (ap J C x z D p) h)
      refl y path

#def realised-sequence-stage-transports-for-cocones
  ( C : U)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( b : C)
  ( f : (n : sequence-index) → hom C (S n) b)
  ( n : sequence-index)
  : let P : realised-walking-sequence → U := \ i → hom C (realised-sequence-diagram C S u i) b in
    product
      (transported-sequence-stage-value P f (n , sequence-edge-start) = f n)
      (transported-sequence-stage-value P f (n , sequence-edge-end) = f (sequence-next n))
  :=
    let J := realised-walking-sequence in
    let R := sequence-intervals in
    let E := sequence-edge-endpoints in
    let D := realised-sequence-diagram C S u in
    let P : J → U := \ i → hom C (D i) b in
    let eval := rec-dependent-shape-total 2 Δ¹ (\ _ → sequence-index) C (\ t k → u k t) in
    let agree : (e : E) → S (sequence-endpoint-stage e) = eval (sequence-endpoint-on-interval e) :=
      \ (k , e) → ind-sequence-endpoint
        (\ d → S (sequence-endpoint-stage (k , d)) = eval (sequence-endpoint-on-interval (k , d))) refl refl e in
    let start : E := (n , sequence-edge-start) in
    let end : E := (n , sequence-edge-end) in
    let beta := compute-rec-homotopy-pushout-pushout-glue E sequence-index R
      sequence-endpoint-stage sequence-endpoint-on-interval C S eval agree in
    let start-path := sequence-endpoint-path start in
    let end-path := sequence-endpoint-path end in
    let start-ap := ap J C (realised-sequence-stage n) (realised-sequence-interval n 0₂) D start-path in
    let end-ap := ap J C (realised-sequence-stage (sequence-next n)) (realised-sequence-interval n 1₂) D end-path in
    ( concat (hom C (S n) b) (transported-sequence-stage-value P f start)
        (transport C (\ a → hom C a b) (S n) (S n) start-ap (f n)) (f n)
        (transport-hom-family-along-mapped-path J C D b (realised-sequence-stage n)
          (realised-sequence-interval n 0₂) start-path (f n))
        (ap (S n = S n) (hom C (S n) b) start-ap refl
          (\ e → transport C (\ a → hom C a b) (S n) (S n) e (f n)) (beta start))
    , concat (hom C (S (sequence-next n)) b) (transported-sequence-stage-value P f end)
        (transport C (\ a → hom C a b) (S (sequence-next n)) (S (sequence-next n)) end-ap (f (sequence-next n)))
        (f (sequence-next n))
        (transport-hom-family-along-mapped-path J C D b (realised-sequence-stage (sequence-next n))
          (realised-sequence-interval n 1₂) end-path (f (sequence-next n)))
        (ap (S (sequence-next n) = S (sequence-next n)) (hom C (S (sequence-next n)) b) end-ap refl
          (\ e → transport C (\ a → hom C a b) (S (sequence-next n)) (S (sequence-next n)) e (f (sequence-next n)))
          (beta end)))

#def equiv-realised-sequence-cocone-and-hom-tower
  ( funext : FunExt)
  ( extext : ExtExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( b : C)
  : Equiv (family-cocone realised-walking-sequence C (realised-sequence-diagram C S u) b)
      (compatible-tower-values (\ n → hom C (S n) b)
        (\ n → precomp-is-segal C seg-C (S n) (S (sequence-next n)) (u n) b))
  :=
    let J := realised-walking-sequence in
    let D := realised-sequence-diagram C S u in
    let P : J → U := \ i → hom C (D i) b in
    let H : sequence-index → U := \ n → hom C (S n) b in
    let r := \ (n : sequence-index) → precomp-is-segal C seg-C (S n) (S (sequence-next n)) (u n) b in
    let Sec := (i : J) → P i in
    let Data := Σ (f : (n : sequence-index) → H n) , (n : sequence-index) → sequence-section-intervals-with-endpoints P f n in
    let target := compatible-tower-values H r in
    let k : (f : (n : sequence-index) → H n) → (n : sequence-index) →
      Equiv (sequence-section-intervals-with-endpoints P f n) (f n = r n (f (sequence-next n))) :=
      \ f n →
        let m := sequence-next n in
        let left := transported-sequence-stage-value P f (n , sequence-edge-start) in
        let right := transported-sequence-stage-value P f (n , sequence-edge-end) in
        let Endpoints := product (H n) (H m) in
        let Ext : Endpoints → U := \ (s , t) →
          (k : Δ¹) → hom C (u n k) b[k ≡ 0₂ ↦ s, k ≡ 1₂ ↦ t] in
        let ends := realised-sequence-stage-transports-for-cocones C S u b f n in
        let change := equiv-transport Endpoints Ext (left , right) (f n , f m)
          (path-product (H n) (H m) left (f n) right (f m) (first ends) (second ends)) in
        let Q := arrow-square-with-boundary C (S n) (S m) b b (u n) (id-hom C b) (f n) (f m) in
        let square-map : Ext (f n , f m) → Q := \ s (v , w) → s v w in
        let edge-map : Q → Ext (f n , f m) := \ T v w → T (v , w) in
        let lhs := comp-is-segal C seg-C (S n) b b (f n) (id-hom C b) in
        let rhs := r n (f m) in
        let normalize := equiv-comp Q (lhs = rhs) (f n = rhs)
          (equiv-arrow-square-equality-of-composites C seg-C (S n) (S m) b b
            (u n) (id-hom C b) (f n) (f m))
          (equiv-preconcat (H n) (f n) lhs rhs
            (rev (H n) lhs (f n) (comp-id-is-segal C seg-C (S n) b (f n)))) in
        equiv-triple-comp (sequence-section-intervals-with-endpoints P f n) (Ext (f n , f m)) Q (f n = rhs)
          change (square-map , ((edge-map , \ _ → refl) , (edge-map , \ _ → refl))) normalize in
    let Coc := family-cocone J C D b in
    let evaluate : Coc → Sec := \ k i t → k t i in
    let assemble : Sec → Coc := \ h t i → h i t in
    equiv-triple-comp Coc Sec Data target
      (evaluate , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))
      (equiv-sequence-sections-and-stage-interval-data funext extext P)
      (total-equiv-family-of-equiv ((n : sequence-index) → H n)
        (\ f → (n : sequence-index) → sequence-section-intervals-with-endpoints P f n)
        (\ f → (n : sequence-index) → f n = r n (f (sequence-next n)))
        (\ f → equiv-function-equiv-family funext sequence-index
          (sequence-section-intervals-with-endpoints P f) (\ n → f n = r n (f (sequence-next n))) (k f)))
```


## The sequential colimit mapping property

The ordinary colimit mapping equivalence becomes restriction
to the compatible tower of Hom types. Its stage components
agree with precomposition by the colimit legs.

```rzk
#def realised-sequence-colimit-hom-restriction
  ( funext : FunExt)
  ( extext : ExtExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( c : colimit realised-walking-sequence C (realised-sequence-diagram C S u))
  ( b : C)
  : Equiv (hom C (first (first c)) b)
      (compatible-tower-values (\ n → hom C (S n) b)
        (\ n → precomp-is-segal C seg-C (S n) (S (sequence-next n)) (u n) b))
  :=
    let J := realised-walking-sequence in
    let D := realised-sequence-diagram C S u in
    equiv-comp (hom C (first (first c)) b) (family-cocone J C D b)
      (compatible-tower-values (\ n → hom C (S n) b)
        (\ n → precomp-is-segal C seg-C (S n) (S (sequence-next n)) (u n) b))
      (second (representing-element-family-cocone-colimit funext J C seg-C D c) b)
      (equiv-realised-sequence-cocone-and-hom-tower funext extext C seg-C S u b)

#def realised-sequence-colimit-hom-restriction-at-stage
  ( funext : FunExt)
  ( extext : ExtExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( c : colimit realised-walking-sequence C (realised-sequence-diagram C S u))
  ( b : C)
  ( h : hom C (first (first c)) b)
  ( n : sequence-index)
  : first (first (realised-sequence-colimit-hom-restriction funext extext C seg-C S u c b) h) n =
    comp-is-segal C seg-C (S n) (first (first c)) b
      (\ t → second (first c) t (realised-sequence-stage n)) h
  :=
    let J := realised-walking-sequence in
    let D := realised-sequence-diagram C S u in
    let q := first (first c) in
    let i := realised-sequence-stage n in
    let P := family-cocone J C D in
    let rep := second (representing-element-family-cocone-colimit funext J C seg-C D c) in
    let Phi : (z : C) → hom C q z → hom C (S n) z :=
      \ z k t → first (rep z) k t i in
    let e : first (rep q) (id-hom C q) = second (first c) :=
      evid-yon C seg-C q P (is-covariant-family-cone-is-segal funext J C seg-C D) (second (first c)) in
    let compute-unit := ap (P q) (hom C (S n) q) (first (rep q) (id-hom C q)) (second (first c))
      (\ k t → k t i) e in
    let first-leg := Phi q (id-hom C q) in
    let canonical : hom C (S n) q := \ t → second (first c) t i in
    let post : hom C (S n) q → hom C (S n) b := \ k → comp-is-segal C seg-C (S n) q b k h in
    let yoneda := yon-evid-twice-pointwise C seg-C q (hom C (S n))
      (is-covariant-representable-is-segal C seg-C (S n)) Phi b h in
    concat (hom C (S n) b) (Phi b h) (post first-leg) (post canonical)
      (rev (hom C (S n) b) (post first-leg) (Phi b h) yoneda)
      (ap (hom C (S n) q) (hom C (S n) b) first-leg canonical post compute-unit)

#def realised-sequence-initial-leg-universal-on-local-targets
  ( funext : FunExt)
  ( extext : ExtExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( S : sequence-index → C)
  ( u : (n : sequence-index) → hom C (S n) (S (sequence-next n)))
  ( c : colimit realised-walking-sequence C (realised-sequence-diagram C S u))
  ( b : C)
  ( local : (n : sequence-index) → is-equiv (hom C (S (sequence-next n)) b) (hom C (S n) b)
      (precomp-is-segal C seg-C (S n) (S (sequence-next n)) (u n) b))
  : is-equiv (hom C (first (first c)) b) (hom C (S sequence-zero) b)
      (precomp-is-segal C seg-C (S sequence-zero) (first (first c))
        (\ t → second (first c) t (realised-sequence-stage sequence-zero)) b)
  :=
    let q := first (first c) in
    let restrict := realised-sequence-colimit-hom-restriction funext extext C seg-C S u c b in
    let canonical := precomp-is-segal C seg-C (S sequence-zero) q
      (\ t → second (first c) t (realised-sequence-stage sequence-zero)) b in
    is-equiv-rev-homotopy (hom C q b) (hom C (S sequence-zero) b)
      (\ h → first (first restrict h) sequence-zero) canonical
      (\ h → realised-sequence-colimit-hom-restriction-at-stage funext extext C seg-C S u c b h sequence-zero)
      (is-equiv-initial-hom-restriction-of-local-sequential-cocone funext C seg-C S u b q
        (first restrict) (second restrict) local)
```


## The initial map of the reflective sequential colimit

Apply sequential descent to the realised sequence of chosen
reflective pushouts. The finite-stage theorem supplies the
cartesianness of the successor edges.

```rzk
#section reflective-sequential-colimit

#variables D X Y : U
#variable seg-D : is-segal D
#variable seg-X : is-segal X
#variable F : D → X
#variable R : X → D
#variable G : D → Y
#variable V : Y → D
#variable adj-F : is-transposing-adj D X F R
#variable adj-G : is-transposing-adj D Y G V
#variable K-D : arrow-class D
#variable K-X : arrow-class X

#variable compose-D : is-closed-under-composition-of-arrows D K-D
#variable compose-X : is-closed-under-composition-of-arrows X K-X
#variable cancel-D : is-closed-under-cancellation-of-second-arrow D K-D
#variable cancel-X : is-closed-under-cancellation-of-second-arrow X K-X
#variable preserves-R : preserves-arrow-class X D K-X K-D R
#variable preserves-VG : preserves-arrow-class D D K-D K-D (\ z → V (G z))
#variable preserves-F : (a b : D) → (k : hom D a b) → K-D a b k →
  K-D b (V (G b)) (transposing-unit-component D Y G V adj-G b) →
  K-X (F a) (F b) (ap-hom D X F a b k)
#variable good-on-image : (y : Y) → is-good-for-reflective-step D X Y F R G V adj-F adj-G K-D K-X (F (V y))
#variable unit-on-right-image : (y : Y) →
  K-D (V y) (V (G (V y))) (transposing-unit-component D Y G V adj-G (V y))
#variable preserves-colimits-R : preserves-colimits-of-shape realised-reflective-span X D R
#variable preserves-colimits-VGR : preserves-colimits-of-shape realised-reflective-span X D (\ z → V (G (R z)))
#variable preserves-colimits-FR : preserves-colimits-of-shape realised-reflective-span X X (\ z → F (R z))
#variable interchange-D : colimit-maps-of-spans-belong-to-arrow-class D K-D
#variable interchange-X : colimit-maps-of-spans-belong-to-arrow-class X K-X
#variable descent-X : colimit-legs-of-spans-belong-to-arrow-class X K-X


#variable choose-step : (x : X) → colimit realised-reflective-span X
  (reflective-step-span D X Y F R G V adj-F adj-G x)
#variable initial : X

#def realised-reflective-sequence
  uses (D X Y F R G V adj-F adj-G choose-step initial)
  : realised-walking-sequence → X
  :=
    realised-sequence-diagram X
      (cartesian-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial)
      (cartesian-reflective-sequence-arrow D X Y F R G V adj-F adj-G choose-step initial)

#def reflective-sequential-colimit-initial-leg-belongs-to-class
  uses (D X Y seg-D seg-X F R G V adj-F adj-G K-D K-X compose-D compose-X cancel-D cancel-X
    preserves-R preserves-VG preserves-F good-on-image unit-on-right-image
    preserves-colimits-R preserves-colimits-VGR preserves-colimits-FR interchange-D interchange-X descent-X
    choose-step initial)
  ( descent : sequential-colimit-legs-belong-to-arrow-class X K-X)
  ( good : is-good-for-reflective-step D X Y F R G V adj-F adj-G K-D K-X initial)
  ( c : colimit realised-walking-sequence X realised-reflective-sequence)
  : K-X initial (first (first c)) (\ t → second (first c) t (realised-sequence-stage sequence-zero))
  :=
    let S := cartesian-reflective-sequence D X Y F R G V adj-F adj-G choose-step initial in
    let u := cartesian-reflective-sequence-arrow D X Y F R G V adj-F adj-G choose-step initial in
    let stages := stages-of-reflective-sequence-are-good-and-arrows-are-in-class
      D X Y seg-D seg-X F R G V adj-F adj-G K-D K-X compose-D compose-X cancel-D cancel-X
      preserves-R preserves-VG preserves-F good-on-image unit-on-right-image
      preserves-colimits-R preserves-colimits-VGR preserves-colimits-FR interchange-D interchange-X descent-X
      choose-step initial good in
    initial-leg-of-realised-sequence-colimit-belongs-to-arrow-class X K-X descent S u c (second stages)

#end reflective-sequential-colimit
```
