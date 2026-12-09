# Base change of relative attachments

A relative attachment is a pushout of copies of the attaching
map, one copy for each lifting problem over the base. Pulling
back its unit along a family over the base preserves the mapping
test at a target whenever each pulled-back copy of the attaching
map passes the same test. Sequential flattening then extends this
stability principle to the attachment telescope.

```rzk
#lang rzk-1

#def is-equiv-precomposition-with-total-map-if-fiberwise
  ( funext : FunExt)
  ( I S : U)
  ( F G : I → U)
  ( f : (c : I) → F c → G c)
  ( local : (c : I) → is-equiv (G c → S) (F c → S) (\ k z → k (f c z)))
  : is-equiv (total-type I G → S) (total-type I F → S) (\ k (c , z) → k (c , f c z))
  :=
    let A : U := total-type I G → S in
    let B : U := total-type I F → S in
    let A' : U := (c : I) → G c → S in
    let B' : U := (c : I) → F c → S in
    let r : A → B := \ k (c , z) → k (c , f c z) in
    let r' : A' → B' := \ k c z → k c (f c z) in
    let eA := equiv-dependent-curry I G (\ _ _ → S) in
    let eB := equiv-dependent-curry I F (\ _ _ → S) in
    is-equiv-Equiv-is-equiv A B r A' B' r' (((first eA , first eB) , \ _ → refl) , (second eA , second eB))
      (second (equiv-function-equiv-family funext I (\ c → G c → S) (\ c → F c → S)
        (\ c → ((\ k z → k (f c z)) , local c))))

#def attachment-cells-are-local-after-base-change
  ( X Y B S : U)
  ( i : X → Y)
  ( P : B → U)
  : U
  :=
    (f : Y → B) → is-equiv ((Σ (y : Y) , P (f y)) → S) ((Σ (x : X) , P (f (i x))) → S)
      (\ k (x , z) → k (i x , z))

#def is-equiv-restrict-along-relative-attachment-after-base-change
  ( funext : FunExt)
  ( X Y A B S : U)
  ( i : X → Y)
  ( p : A → B)
  ( P : B → U)
  ( local-cell : attachment-cells-are-local-after-base-change X Y B S i P)
  : let W : U := relative-attachment X Y A B i p in
    let q : W → B := relative-attachment-projection X Y A B i p in
    let j : A → W := relative-attachment-unit X Y A B i p in
    is-equiv ((Σ (w : W) , P (q w)) → S) ((Σ (a : A) , P (p a)) → S)
      (\ k (a , z) → k (j a , z))
  :=
    let I : U := relative-attachment-data X Y A B i p in
    let K : U := product I X in
    let L : U := product I Y in
    let j-left : K → L := horn-attachment-restrict-index X Y I i in
    let j-right : K → A := horn-attachment-evaluate-boundary X A I (relative-attachment-boundary X Y A B i p) in
    let W : U := relative-attachment X Y A B i p in
    let q : W → B := relative-attachment-projection X Y A B i p in
    let C : W → U := \ w → P (q w) in
    let V : U := flattened-pushout K L A j-left j-right C in
    let t : V → total-type W C := flattening-comparison K L A j-left j-right C in
    let K' : U := flattening-span K L A j-left j-right C in
    let L' : U := flattening-left K L A j-left j-right C in
    let A' : U := flattening-right K L A j-left j-right C in
    let l' : K' → L' := flattening-span-left K L A j-left j-right C in
    let a' : K' → A' := flattening-span-right K L A j-left j-right C in
    let F : I → U := \ c → Σ (x : X) , P (first (second c) (i x)) in
    let G : I → U := \ c → Σ (y : Y) , P (first (second c) y) in
    let switch : (c : I) → F c → G c := \ c (x , z) → (i x , z) in
    let pack-X : K' → total-type I F := \ ((c , x) , z) → (c , (x , z)) in
    let pack-Y : L' → total-type I G := \ ((c , y) , z) → (c , (y , z)) in
    let res : (L' → S) → K' → S := \ k z → k (l' z) in
    let res' : ((total-type I G) → S) → (total-type I F) → S := \ k (c , z) → k (c , switch c z) in
    let eK : Equiv ((total-type I F) → S) (K' → S) :=
      ( (\ k z → k (pack-X z))
      , ((\ k (c , (x , z)) → k ((c , x) , z) , \ _ → refl) ,
        (\ k (c , (x , z)) → k ((c , x) , z) , \ _ → refl))) in
    let eL : Equiv ((total-type I G) → S) (L' → S) :=
      ( (\ k z → k (pack-Y z))
      , ((\ k (c , (y , z)) → k ((c , y) , z) , \ _ → refl) ,
        (\ k (c , (y , z)) → k ((c , y) , z) , \ _ → refl))) in
    let local-left : is-equiv (L' → S) (K' → S) res :=
      is-equiv-Equiv-is-equiv' ((total-type I G) → S) ((total-type I F) → S) res'
        (L' → S) (K' → S) res (((first eL , first eK) , \ _ → refl) , (second eL , second eK))
        (is-equiv-precomposition-with-total-map-if-fiberwise funext I S F G switch
          (\ c → local-cell (first (second c)))) in
    is-equiv-comp ((total-type W C) → S) (V → S) (A' → S)
      (\ k z → k (t z))
      (is-equiv-precompose-with-equivalence funext V (total-type W C) S
        (t , is-equiv-flattening-comparison K L A j-left j-right C funext))
      (\ k a → k (pushout-right K' L' A' l' a' a))
      (is-equiv-restrict-to-right-of-pushout funext K' L' A' l' a' S local-left)
```

## The codiagonal and the whole telescope

The codiagonal introduces no further base-change hypothesis.
Its domain is a pushout of two copies of the target. After
base change, flattening identifies the restriction to either
copy with restriction to one leg of a pushout. This supplies the
codiagonal test and lets the mapping property pass through the
sequential colimit of the relative attachments.

```rzk
#def attachment-codiagonal-cells-are-local-after-base-change
  ( funext : FunExt)
  ( X Y B S : U)
  ( i : X → Y)
  ( P : B → U)
  ( local-cell : attachment-cells-are-local-after-base-change X Y B S i P)
  : attachment-cells-are-local-after-base-change (homotopy-pushout X Y Y i i) Y B S (horn-codiagonal X Y i) P
  :=
    \ f →
      let W : U := homotopy-pushout X Y Y i i in
      let fold : W → Y := horn-codiagonal X Y i in
      let C : W → U := \ w → P (f (fold w)) in
      let E : U := total-type W C in
      let F : U := Σ (y : Y) , P (f y) in
      let V : U := flattened-pushout X Y Y i i C in
      let a : V → E := flattening-comparison X Y Y i i C in
      let K : U := flattening-span X Y Y i i C in
      let l : K → F := flattening-span-left X Y Y i i C in
      let r : K → F := flattening-span-right X Y Y i i C in
      let res : (E → S) → F → S := \ g (y , z) → g (pushout-right X Y Y i i y , z) in
      let along-fold : (F → S) → E → S := \ g (w , z) → g (fold w , z) in
      let local-res : is-equiv (E → S) (F → S) res :=
        is-equiv-comp (E → S) (V → S) (F → S)
          (\ g w → g (a w))
          (is-equiv-precompose-with-equivalence funext V E S (a , is-equiv-flattening-comparison X Y Y i i C funext))
          (\ g y → g (pushout-right K F F l r y))
          (is-equiv-restrict-to-right-of-pushout funext K F F l r S (local-cell f)) in
      is-equiv-right-factor (F → S) (E → S) (F → S) along-fold res local-res (is-equiv-identity (F → S))

#def constructor-transport-of-pullback-family
  ( A B : U)
  ( C : B → U)
  ( f : A → B)
  ( x y : A)
  ( p : x = y)
  ( u : C (f x))
  : transport-for-path-constructor A (\ z → C (f z)) x y p u =
    transport-for-path-constructor B C (f x) (f y) (ap A B x y f p) u
  :=
    ind-path A x (\ w q → transport-for-path-constructor A (\ z → C (f z)) x w q u =
      transport-for-path-constructor B C (f x) (f w) (ap A B x w f q) u) refl y p

#section base-change-of-relative-attachment-telescope

#variable funext : FunExt
#variables A B S : U
#variable p : A → B
#variable P : B → U

#def relative-inner-horn-telescope-base-change-family uses (A B p P)
  : relative-inner-horn-telescope A B p → U
  := \ z → P (relative-inner-horn-telescope-projection A B p z)

#def relative-inner-horn-stage-base-change uses (A B p P)
  : sequence-index → U
  :=
    flattening-sequential-stage (relative-inner-horn-stage-type A B p) (relative-inner-horn-stage-map A B p)
      relative-inner-horn-telescope-base-change-family

#def relative-inner-horn-stage-base-change-compute-step uses (A B p P)
  ( n : sequence-index)
  ( (x , u) : relative-inner-horn-stage-base-change n)
  : flattening-sequential-step (relative-inner-horn-stage-type A B p) (relative-inner-horn-stage-map A B p)
      relative-inner-horn-telescope-base-change-family n (x , u) = (relative-inner-horn-stage-map A B p n x , u)
  :=
    let D := relative-inner-horn-stage-type A B p in
    let step := relative-inner-horn-stage-map A B p in
    let m := sequence-next n in
    let W : U := relative-inner-horn-telescope A B p in
    let q : W → B := relative-inner-horn-telescope-projection A B p in
    let a : W := sequential-inclusion D step n x in
    let b : W := sequential-inclusion D step m (step n x) in
    let g : a = b := sequential-glue D step n x in
    let E : U := P (q b) in
    let v : E := transport-for-path-constructor W relative-inner-horn-telescope-base-change-family a b g u in
    let w : E := transport-for-path-constructor B P (q a) (q b) (ap W B a b q g) u in
    let law : ap W B a b q g = refl :=
      compute-rec-sequential-colimit-sequential-glue D step B
        (\ n' → second (relative-inner-horn-stage A B p n')) (\ _ _ → refl) n x in
    ap E (relative-inner-horn-stage-base-change m) v u (\ z → (step n x , z))
      (concat E v w u (constructor-transport-of-pullback-family W B P q a b g u)
        (ap (q a = q b) E (ap W B a b q g) refl (\ k → transport-for-path-constructor B P (q a) (q b) k u) law))

#def is-equiv-restrict-along-base-change-of-relative-inner-horn-telescope uses (funext A B S p P)
  ( local-cell : attachment-cells-are-local-after-base-change realised-inner-horn realised-triangle B S realised-inner-horn-inclusion P)
  : is-equiv ((Σ (z : relative-inner-horn-telescope A B p) , P (relative-inner-horn-telescope-projection A B p z)) → S)
      ((Σ (a : A) , P (p a)) → S)
      (\ k (a , u) → k (relative-inner-horn-telescope-unit A B p a , u))
  :=
    let D := relative-inner-horn-stage-type A B p in
    let step := relative-inner-horn-stage-map A B p in
    let X : U := realised-inner-horn in
    let Y : U := realised-triangle in
    let i : X → Y := realised-inner-horn-inclusion in
    let local-fold := attachment-codiagonal-cells-are-local-after-base-change funext X Y B S i P local-cell in
    is-equiv-restrict-to-initial-stage-after-flattening funext D step relative-inner-horn-telescope-base-change-family S
      (\ n →
        let A' : U := relative-inner-horn-stage-base-change n in
        let B' : U := relative-inner-horn-stage-base-change (sequence-next n) in
        let p-n : D n → B := second (relative-inner-horn-stage A B p n) in
        let W : U := relative-inner-horn-attachment (D n) B p-n in
        let q : W → B := relative-inner-horn-attachment-projection (D n) B p-n in
        let C' : U := Σ (w : W) , P (q w) in
        let u : C' → B' := \ (w , z) → (relative-inner-horn-path-attachment-unit W B q w , z) in
        let v : A' → C' := \ (x , z) → (relative-inner-horn-attachment-unit (D n) B p-n x , z) in
        let ordinary : (B' → S) → A' → S := \ k a → k (u (v a)) in
        let flattened : (B' → S) → A' → S := \ k z →
          k (flattening-sequential-step D step relative-inner-horn-telescope-base-change-family n z) in
        let agree : (k : B' → S) → flattened k = ordinary k := \ k →
          eq-htpy funext A' (\ _ → S) (flattened k) (ordinary k) (\ a →
            ap B' S (flattening-sequential-step D step relative-inner-horn-telescope-base-change-family n a)
              (u (v a)) k (relative-inner-horn-stage-base-change-compute-step n a)) in
        is-equiv-homotopy (B' → S) (A' → S) flattened ordinary agree
          (is-equiv-comp (B' → S) (C' → S) (A' → S) (\ k c → k (u c))
            (is-equiv-restrict-along-relative-attachment-after-base-change funext double-inner-horn Y W B S fold-double-inner-horn q P local-fold)
            (\ k a → k (v a))
            (is-equiv-restrict-along-relative-attachment-after-base-change funext X Y (D n) B S i p-n P local-cell)))

#end base-change-of-relative-attachment-telescope
```
