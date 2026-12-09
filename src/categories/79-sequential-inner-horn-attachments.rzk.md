# Sequential inner horn attachments

Iterate the two relative attachments from
[§78](78-attaching-inner-horn-fillers.rzk.md), first for horn
fillers and then for comparisons. The sequence starts at the
given map to the base and every structure map remains over that
base. The homotopy colimit is realised by point constructors for
the stages and path constructors for the structure maps.

```rzk
#lang rzk-1

#data sequence-index
  := sequence-zero
   | sequence-next (n : sequence-index)

#data sequential-colimit
  ( D : sequence-index → U)
  ( step : (n : sequence-index) → D n → D (sequence-next n))
  := sequential-inclusion (n : sequence-index) (x : D n)
   | sequential-glue (n : sequence-index) (x : D n) :
      sequential-inclusion D step n x =_{sequential-colimit D step}
        sequential-inclusion D step (sequence-next n) (step n x)

#section sequential-colimit-cocones

#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)
#variable S : U

#def sequential-colimit-cocones uses (D step S)
  : U
  :=
    Σ (g : (n : sequence-index) → D n → S) ,
      (n : sequence-index) → (x : D n) → g n x = g (sequence-next n) (step n x)

#def restrict-to-sequential-colimit-cocone uses (D step S)
  ( k : sequential-colimit D step → S)
  : sequential-colimit-cocones
  :=
    let Q : U := sequential-colimit D step in
    let incl := sequential-inclusion D step in
    ( \ n x → k (incl n x)
    , \ n x → ap Q S (incl n x) (incl (sequence-next n) (step n x)) k (sequential-glue D step n x))

#def assemble-map-from-sequential-colimit-cocone uses (D step S)
  ( (g , h) : sequential-colimit-cocones)
  : sequential-colimit D step → S
  := rec-sequential-colimit D step S g h

#def equiv-restrict-to-sequential-colimit-cocone uses (D step S)
  ( funext : FunExt)
  : Equiv (sequential-colimit D step → S) sequential-colimit-cocones
  :=
    let Q : U := sequential-colimit D step in
    let incl := sequential-inclusion D step in
    let to-cocone := restrict-to-sequential-colimit-cocone in
    let from-cocone := assemble-map-from-sequential-colimit-cocone in
    let map-eta : (k : Q → S) → from-cocone (to-cocone k) = k := \ k →
      let k' : Q → S := from-cocone (to-cocone k) in
      let P : Q → U := \ z → k' z = k z in
      let on-path : (n : sequence-index) → (a : D n) →
          transport-for-path-constructor Q P (incl n a) (incl (sequence-next n) (step n a)) (sequential-glue D step n a) refl = refl :=
        \ n a →
          let x : Q := incl n a in
          let y : Q := incl (sequence-next n) (step n a) in
          let p : x = y := sequential-glue D step n a in
          let image : k x = k y := ap Q S x y k p in
          let beta := compute-rec-sequential-colimit-sequential-glue D step S (first (to-cocone k)) (second (to-cocone k)) n a in
          let w : k x = k y := concat S (k x) (k x) (k y) refl image in
          pathover-of-pointwise-equality Q S k' k x y p refl refl
            (concat (k x = k y) (ap Q S x y k' p) image w beta
              (rev (k x = k y) w image (left-unit-concat S (k x) (k y) image))) in
      eq-htpy funext Q (\ _ → S) k' k
        (ind-sequential-colimit D step P (\ _ _ → refl) on-path) in
    let cocone-eta : (c : sequential-colimit-cocones) → to-cocone (from-cocone c) = c :=
      \ (g , h) →
        let H : sequence-index → U := \ n → (x : D n) → g n x = g (sequence-next n) (step n x) in
        let computed : (n : sequence-index) → H n := second (to-cocone (from-cocone (g , h))) in
        let computation : (n : sequence-index) → computed n = h n :=
          \ n → eq-htpy funext (D n) (\ x → g n x = g (sequence-next n) (step n x)) (computed n) (h n)
            (compute-rec-sequential-colimit-sequential-glue D step S g h n) in
        ap ((n : sequence-index) → H n) sequential-colimit-cocones computed h (\ a → (g , a))
          (eq-htpy funext sequence-index H computed h computation) in
    (to-cocone , ((from-cocone , map-eta) , (from-cocone , cocone-eta)))

#def has-section-restrict-to-initial-stage uses (D step S)
  ( lifting : (n : sequence-index) →
    has-section (D (sequence-next n) → S) (D n → S) (\ g x → g (step n x)))
  : has-section (sequential-colimit D step → S) (D sequence-zero → S)
      (\ k x → k (sequential-inclusion D step sequence-zero x))
  :=
    ( \ f →
        let g : (n : sequence-index) → D n → S :=
          ind-sequence-index (\ n → D n → S) f (\ n g-n → first (lifting n) g-n) in
        rec-sequential-colimit D step S g
          (\ n a →
            let m : (D n → S) := \ x → g (sequence-next n) (step n x) in
            ap (D n → S) S (g n) m (\ k → k a)
              (rev (D n → S) m (g n) (second (lifting n) (g n))))
    , \ _ → refl)

#end sequential-colimit-cocones
```

## Maps into a target local for the structure maps

If restriction along each structure map is an equivalence for
a given target, a map from the initial stage extends uniquely to
the telescope. To compare two extensions, propagate a path of
their restrictions through the equivalences on paths. The
commuting squares give precisely the pathover needed for
induction on the colimit.

```rzk
#def function-path-with-specified-evaluations
  ( funext : FunExt)
  ( T S : U)
  ( a b : T → S)
  ( h : (x : T) → a x = b x)
  : Σ (e : a = b) , (x : T) → ap (T → S) S a b (\ g → g x) e = h x
  :=
    let E : U := T → S in
    let H : U := (x : T) → a x = b x in
    let (inv , law) := has-section-is-equiv (a = b) H (htpy-eq T (\ _ → S) a b) (funext T (\ _ → S) a b) in
    let e : a = b := inv h in
    (e , \ x →
      let ep : a x = b x := ap E S a b (\ g → g x) e in
      let hp : a x = b x := htpy-eq T (\ _ → S) a b e x in
      let comparison := ind-path E a
        (\ b' e' → ap E S a b' (\ g → g x) e' = htpy-eq T (\ _ → S) a b' e' x) refl b e in
      concat (a x = b x) ep hp (h x) comparison
        (ap H (a x = b x) (htpy-eq T (\ _ → S) a b e) h (\ u → u x) (law h)))

#def ap-of-commuting-path-square
  ( A B : U)
  ( f : A → B)
  ( a b c d : A)
  ( ab : a = b)
  ( bd : b = d)
  ( ac : a = c)
  ( cd : c = d)
  ( square : concat A a b d ab bd = concat A a c d ac cd)
  : concat B (f a) (f b) (f d) (ap A B a b f ab) (ap A B b d f bd) =
    concat B (f a) (f c) (f d) (ap A B a c f ac) (ap A B c d f cd)
  :=
    let H : U := f a = f d in
    let p : a = d := concat A a b d ab bd in
    let q : a = d := concat A a c d ac cd in
    let lhs : H := concat B (f a) (f b) (f d) (ap A B a b f ab) (ap A B b d f bd) in
    let rhs : H := concat B (f a) (f c) (f d) (ap A B a c f ac) (ap A B c d f cd) in
    triple-concat H lhs (ap A B a d f p) (ap A B a d f q) rhs
      (rev H (ap A B a d f p) lhs (ap-concat A B a b d f ab bd))
      (ap (a = d) H p q (ap A B a d f) square)
      (ap-concat A B a c d f ac cd)

#section initial-stage-equivalence

#variable funext : FunExt
#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)
#variable S : U
#variable local-step : (n : sequence-index) →
  is-equiv (D (sequence-next n) → S) (D n → S) (\ g x → g (step n x))

#def paths-of-maps-from-sequential-colimit uses (funext D step S local-step)
  ( k l : sequential-colimit D step → S)
  ( at-zero :
    (\ x → k (sequential-inclusion D step sequence-zero x)) =_{D sequence-zero → S}
    (\ x → l (sequential-inclusion D step sequence-zero x)))
  : k = l
  :=
    let Q : U := sequential-colimit D step in
    let incl := sequential-inclusion D step in
    let gl := sequential-glue D step in
    let E : sequence-index → U := \ n → D n → S in
    let res : (n : sequence-index) → E (sequence-next n) → E n := \ n g x → g (step n x) in
    let a : (n : sequence-index) → E n := \ n x → k (incl n x) in
    let b : (n : sequence-index) → E n := \ n x → l (incl n x) in
    let ak : (n : sequence-index) → (x : D n) → a n x = res n (a (sequence-next n)) x :=
      \ n x → ap Q S (incl n x) (incl (sequence-next n) (step n x)) k (gl n x) in
    let bk : (n : sequence-index) → (x : D n) → b n x = res n (b (sequence-next n)) x :=
      \ n x → ap Q S (incl n x) (incl (sequence-next n) (step n x)) l (gl n x) in
    let k-paths := \ (n : sequence-index) → function-path-with-specified-evaluations funext (D n) S (a n) (res n (a (sequence-next n))) (ak n) in
    let l-paths := \ (n : sequence-index) → function-path-with-specified-evaluations funext (D n) S (b n) (res n (b (sequence-next n))) (bk n) in
    let lift : (n : sequence-index) → Equiv (a (sequence-next n) = b (sequence-next n)) (a n = res n (b (sequence-next n))) :=
      \ n →
        let m := sequence-next n in
        equiv-comp (a m = b m) (res n (a m) = res n (b m)) (a n = res n (b m))
          (equiv-ap-is-equiv (E m) (E n) (res n) (local-step n) (a m) (b m))
          (equiv-preconcat (E n) (a n) (res n (a m)) (res n (b m)) (first (k-paths n))) in
    let rhs : (n : sequence-index) → (a n = b n) → (a n = res n (b (sequence-next n))) :=
      \ n e → concat (E n) (a n) (b n) (res n (b (sequence-next n))) e (first (l-paths n)) in
    let next-path : (n : sequence-index) → (a n = b n) → (a (sequence-next n) = b (sequence-next n)) :=
      \ n e → first (second (second (lift n))) (rhs n e) in
    let ep : (n : sequence-index) → a n = b n :=
      ind-sequence-index (\ n → a n = b n) at-zero next-path in
    let H : Q → U := \ z → k z = l z in
    let local : (n : sequence-index) → (x : D n) → H (incl n x) :=
      \ n x → ap (E n) S (a n) (b n) (\ u → u x) (ep n) in
    let glue-case : (n : sequence-index) → (x : D n) →
        transport-for-path-constructor Q H (incl n x) (incl (sequence-next n) (step n x)) (gl n x) (local n x) =
        local (sequence-next n) (step n x) :=
      \ n x →
        let m := sequence-next n in
        let a' : E n := res n (a m) in
        let b' : E n := res n (b m) in
        let d : a' = b' := ap (E m) (E n) (a m) (b m) (res n) (ep m) in
        let f : E n → S := \ u → u x in
        let square := ap-of-commuting-path-square (E n) S f (a n) a' (b n) b'
          (first (k-paths n)) d (ep n) (first (l-paths n)) (second (second (second (lift n))) (rhs n (ep n))) in
        let pa : a n x = a' x := ap (E n) S (a n) a' f (first (k-paths n)) in
        let pb : b n x = b' x := ap (E n) S (b n) b' f (first (l-paths n)) in
        let pd : a' x = b' x := ap (E n) S a' b' f d in
        let left-boundary : (a' x = b' x) := local m (step n x) in
        let compute-d : pd = left-boundary :=
          rev-ap-comp (E m) (E n) S (a m) (b m) (res n) f (ep m) in
        let property : (a n x = a' x) → (a' x = b' x) → (b n x = b' x) → U :=
          \ u v w → concat S (a n x) (a' x) (b' x) u v =
            concat S (a n x) (b n x) (b' x) (local n x) w in
        let square' : property (ak n x) left-boundary (bk n x) :=
          transport (b n x = b' x) (property (ak n x) left-boundary) pb (bk n x) (second (l-paths n) x)
            (transport (a' x = b' x) (\ v → property (ak n x) v pb) pd left-boundary compute-d
              (transport (a n x = a' x) (\ u → property u pd pb) pa (ak n x) (second (k-paths n) x) square)) in
        pathover-of-pointwise-equality Q S k l (incl n x) (incl m (step n x)) (gl n x)
          (local n x) (local m (step n x)) square' in
    eq-htpy funext Q (\ _ → S) k l (ind-sequential-colimit D step H local glue-case)

#def is-equiv-restrict-to-initial-stage uses (funext D step S local-step)
  : is-equiv (sequential-colimit D step → S) (D sequence-zero → S)
      (\ k x → k (sequential-inclusion D step sequence-zero x))
  :=
    let Q : U := sequential-colimit D step in
    let A : U := D sequence-zero → S in
    let restr : (Q → S) → A := \ k x → k (sequential-inclusion D step sequence-zero x) in
    let lift := has-section-restrict-to-initial-stage D step S
      (\ n → has-section-is-equiv (D (sequence-next n) → S) (D n → S) (\ g x → g (step n x)) (local-step n)) in
    ( (first lift , \ k → paths-of-maps-from-sequential-colimit (first lift (restr k)) k (second lift (restr k)))
    , lift)

#end initial-stage-equivalence
```

## The relative attachment sequence

Each successor stage attaches fillers to all diagrams available
at that stage and then attaches comparison paths at the resulting
stage. The inclusion of the original type induces an equivalence
on maps into Segal types, by the two restriction equivalences
and the sequential-colimit calculation above.

```rzk
#def relative-inner-horn-attachment-next
  ( B : U)
  ( (A , p) : Σ (X : U) , X → B)
  : Σ (X : U) , X → B
  :=
    let W : U := relative-inner-horn-attachment A B p in
    let q : W → B := relative-inner-horn-attachment-projection A B p in
    ( relative-inner-horn-path-attachment W B q
    , relative-inner-horn-path-attachment-projection W B q)

#def relative-inner-horn-attachment-next-map
  ( B : U)
  ( (A , p) : Σ (X : U) , X → B)
  : A → first (relative-inner-horn-attachment-next B (A , p))
  :=
    let W : U := relative-inner-horn-attachment A B p in
    let q : W → B := relative-inner-horn-attachment-projection A B p in
    \ a → relative-inner-horn-path-attachment-unit W B q (relative-inner-horn-attachment-unit A B p a)

#def is-equiv-restrict-along-relative-inner-horn-attachment-next
  ( funext : FunExt)
  ( B : U)
  ( (A , p) : Σ (X : U) , X → B)
  ( S : U)
  ( seg-S : is-segal S)
  : is-equiv (first (relative-inner-horn-attachment-next B (A , p)) → S) (A → S)
      (\ g a → g (relative-inner-horn-attachment-next-map B (A , p) a))
  :=
    let W : U := relative-inner-horn-attachment A B p in
    let q : W → B := relative-inner-horn-attachment-projection A B p in
    let Z : U := relative-inner-horn-path-attachment W B q in
    is-equiv-comp (Z → S) (W → S) (A → S)
      (\ g w → g (relative-inner-horn-path-attachment-unit W B q w))
      (is-equiv-restrict-along-relative-inner-horn-path-attachment funext W B q S seg-S)
      (\ g a → g (relative-inner-horn-attachment-unit A B p a))
      (is-equiv-restrict-along-relative-inner-horn-attachment funext A B p S seg-S)

#section relative-inner-horn-attachment-tower

#variables A B : U
#variable p : A → B

#def relative-inner-horn-stage uses (A B p)
  : sequence-index → (Σ (X : U) , X → B)
  :=
    rec-sequence-index (Σ (X : U) , X → B) (A , p) (\ _ X → relative-inner-horn-attachment-next B X)

#def relative-inner-horn-stage-type uses (A B p)
  : sequence-index → U
  := \ n → first (relative-inner-horn-stage n)

#def relative-inner-horn-stage-map uses (A B p)
  : (n : sequence-index) → relative-inner-horn-stage-type n → relative-inner-horn-stage-type (sequence-next n)
  := \ n → relative-inner-horn-attachment-next-map B (relative-inner-horn-stage n)

#def relative-inner-horn-telescope uses (A B p)
  : U
  := sequential-colimit relative-inner-horn-stage-type relative-inner-horn-stage-map

#def relative-inner-horn-telescope-unit uses (A B p)
  : A → relative-inner-horn-telescope
  := sequential-inclusion relative-inner-horn-stage-type relative-inner-horn-stage-map sequence-zero

#def relative-inner-horn-telescope-projection uses (A B p)
  : relative-inner-horn-telescope → B
  :=
    rec-sequential-colimit relative-inner-horn-stage-type relative-inner-horn-stage-map B
      (\ n → second (relative-inner-horn-stage n)) (\ _ _ → refl)

#def is-equiv-restrict-along-relative-inner-horn-telescope uses (A B p)
  ( funext : FunExt)
  ( S : U)
  ( seg-S : is-segal S)
  : is-equiv (relative-inner-horn-telescope → S) (A → S)
      (\ g a → g (relative-inner-horn-telescope-unit a))
  :=
    is-equiv-restrict-to-initial-stage funext relative-inner-horn-stage-type relative-inner-horn-stage-map S
      (\ n → is-equiv-restrict-along-relative-inner-horn-attachment-next funext B (relative-inner-horn-stage n) S seg-S)

#end relative-inner-horn-attachment-tower
```
