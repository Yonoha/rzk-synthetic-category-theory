# The pointwise restriction counit on representables

Let \(P:B\to U\) be an inner family with cocartesian lifts, and let
\(k:C\to B\) have discrete domain. The upper two-arrow comma type
uses the pullback of \(P\) to \(C\). Its reflection into the
pullback of Hom over the lower two-arrow comma type is obtained by
composing dependent arrows in each fiber. This supplies the
mapping-type calculation for the representable counit in
[Sattler–Wärn, Lemma 5.3(2)](https://arxiv.org/pdf/2603.28688#page=18).

```rzk
#lang rzk-1

#def two-arrow-comma
  ( A C : U)
  ( k : C → A)
  ( x z : A)
  : U
  := Σ (c : C) , product (hom A x (k c)) (hom A (k c) z)

#def is-discrete-two-arrow-comma
  ( A C : U)
  ( seg-A : is-segal A)
  ( disc-C : is-discrete C)
  ( k : C → A)
  ( x z : A)
  : is-discrete (two-arrow-comma A C k x z)
  :=
    is-discrete-total-type C (\ c → product (hom A x (k c)) (hom A (k c) z)) disc-C
      (\ c → is-discrete-total-type (hom A x (k c)) (\ _ → hom A (k c) z)
        (is-discrete-hom-is-segal A seg-A x (k c)) (\ _ → is-discrete-hom-is-segal A seg-A (k c) z))

#section restriction-counit

#variable funext : FunExt
#variable extext : ExtExt
#variables B C : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable k : C → B
#variables a b : B
#variable x : P a
#variable z : P b

#def restriction-counit-base-indices uses (B C k a b)
  : U
  := two-arrow-comma B C k a b

#def restriction-counit-upper-indices uses (B C P k a b x z)
  : U
  :=
    two-arrow-comma (total-type B P) (total-type C (\ c → P (k c)))
      (\ (c , y) → (k c , y)) (a , x) (b , z)

#def restriction-counit-base-composite uses (B C P inner-P k a b)
  : restriction-counit-base-indices → hom B a b
  := \ (c , (u , v)) → comp-is-segal B (is-segal-base-is-inner B P inner-P) a (k c) b u v

#def restriction-counit-dep-pairs uses (B C P k a b x z)
  : restriction-counit-base-indices → U
  := \ (c , (u , v)) → dependent-arrow-pairs B P a (k c) b u v x z

#def equiv-restriction-counit-upper-indices-split uses (B C P k a b x z)
  : Equiv restriction-counit-upper-indices (total-type restriction-counit-base-indices restriction-counit-dep-pairs)
  :=
    let S := restriction-counit-upper-indices in
    let T := total-type restriction-counit-base-indices restriction-counit-dep-pairs in
    let split : S → T := \ ((c , y) , (f , g)) →
      ((c , (\ t → first (f t) , \ t → first (g t))) , (y , (\ t → second (f t) , \ t → second (g t)))) in
    let assemble : T → S := \ ((c , (u , v)) , (y , (f , g))) →
      ((c , y) , (\ t → (u t , f t) , \ t → (v t , g t))) in
    (split , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))

#def restriction-counit-projection uses (B P a b x z)
  : hom (total-type B P) (a , x) (b , z) → hom B a b
  := \ h t → first (h t)

#def restriction-counit-hom-pullback uses (B C P inner-P k a b x z)
  : U
  :=
    relative-product (hom B a b) (hom (total-type B P) (a , x) (b , z)) restriction-counit-projection
      restriction-counit-base-indices restriction-counit-base-composite

#def restriction-counit-diagonals uses (B C P inner-P k a b x z)
  : restriction-counit-base-indices → U
  := \ i → dhom B a b (restriction-counit-base-composite i) P x z

#def equiv-restriction-counit-hom-pullback uses (B C P inner-P k a b x z)
  : Equiv (total-type restriction-counit-base-indices restriction-counit-diagonals)
      restriction-counit-hom-pullback
  :=
    let D := hom B a b in
    let I := restriction-counit-base-indices in
    let M := hom (total-type B P) (a , x) (b , z) in
    let r := restriction-counit-base-composite in
    let F : D → U := \ w → dhom B a b w P x z in
    let V := total-type I (\ i → F (r i)) in
    let e := equiv-hom-total-and-dependent-arrows B P a b x z in
    let t : V → M := \ (j , d) s → (r j s , d s) in
    let to-pullback : V → restriction-counit-hom-pullback := \ (j , d) → ((t (j , d) , j) , refl) in
    (to-pullback , is-equiv-gap-from-pullback-family-and-equivalent-total D I M F r e t (\ _ → refl))

#def restriction-counit-dependent-composite uses (B C P inner-P k a b x z)
  : (i : restriction-counit-base-indices) → restriction-counit-dep-pairs i → restriction-counit-diagonals i
  :=
    \ (c , (u , v)) →
      let seg-B := is-segal-base-is-inner B P inner-P in
      let w := comp-is-segal B seg-B a (k c) b u v in
      dependent-arrow-pair-composite B P inner-P a (k c) b u v w
        (witness-comp-is-segal B seg-B a (k c) b u v) x z

#def restriction-counit-normalized-gap uses (B C P inner-P k a b x z)
  : restriction-counit-upper-indices → restriction-counit-hom-pullback
  :=
    \ j →
      let (i , p) := first equiv-restriction-counit-upper-indices-split j in
      first equiv-restriction-counit-hom-pullback (i , restriction-counit-dependent-composite i p)

#def is-discrete-reflection-representable-restriction-counit-normalized
  uses (funext extext B C P inner-P k a b x z)
  ( disc-C : is-discrete C)
  ( lifts : has-cocartesian-lifts B P)
  : is-discrete-reflection restriction-counit-upper-indices restriction-counit-hom-pullback
      restriction-counit-normalized-gap
  :=
    let seg-B := is-segal-base-is-inner B P inner-P in
    let I := restriction-counit-base-indices in
    let disc-I := is-discrete-two-arrow-comma B C seg-B disc-C k a b in
    let S := total-type I restriction-counit-dep-pairs in
    let T := total-type I restriction-counit-diagonals in
    let fiber-reflect : (i : I) →
      is-discrete-reflection (restriction-counit-dep-pairs i) (restriction-counit-diagonals i)
        (restriction-counit-dependent-composite i) :=
      \ (c , (u , v)) →
        let w := comp-is-segal B seg-B a (k c) b u v in
        is-discrete-reflection-of-dependent-arrow-pairs funext extext B P inner-P a (k c) b u v w
          (witness-comp-is-segal B seg-B a (k c) b u v) x z lifts in
    let total-reflect := is-discrete-reflection-total-type funext I I (identity I)
      (is-discrete-reflection-identity I disc-I)
      restriction-counit-dep-pairs restriction-counit-diagonals restriction-counit-dependent-composite
      fiber-reflect (\ i → first (fiber-reflect i)) in
    let target-reflect := is-discrete-reflection-postcompose-equiv funext extext S T restriction-counit-hom-pullback
      (\ (i , t) → (i , restriction-counit-dependent-composite i t)) total-reflect equiv-restriction-counit-hom-pullback in
    is-discrete-reflection-precompose-equiv funext restriction-counit-upper-indices S restriction-counit-hom-pullback
      equiv-restriction-counit-upper-indices-split
      (\ (i , t) → first equiv-restriction-counit-hom-pullback (i , restriction-counit-dependent-composite i t))
      target-reflect


#def restriction-counit-index-map uses (B C P k a b x z)
  : restriction-counit-upper-indices → restriction-counit-base-indices
  := \ ((c , _) , (f , g)) → (c , (\ t → first (f t) , \ t → first (g t)))

#def restriction-counit-upper-composite uses (B C P inner-P k a b x z)
  : restriction-counit-upper-indices → hom (total-type B P) (a , x) (b , z)
  :=
    let E := total-type B P in
    let seg-E := is-segal-total-type-is-inner B P inner-P in
    \ ((c , y) , (f , g)) → comp-is-segal E seg-E (a , x) (k c , y) (b , z) f g

#def restriction-counit-composition-square uses (B C P inner-P k a b x z)
  ( j : restriction-counit-upper-indices)
  : restriction-counit-projection (restriction-counit-upper-composite j) =
    restriction-counit-base-composite (restriction-counit-index-map j)
  :=
    let E := total-type B P in
    let seg-E := is-segal-total-type-is-inner B P inner-P in
    let seg-B := is-segal-base-is-inner B P inner-P in
    let ((c , y) , (f , g)) := j in
    rev-functors-pres-comp E B seg-E seg-B (\ e → first e) (a , x) (k c , y) (b , z) f g

#def restriction-counit-composition-gap uses (B C P inner-P k a b x z)
  : restriction-counit-upper-indices → restriction-counit-hom-pullback
  :=
    gap-map-comm-square (hom B a b) (hom (total-type B P) (a , x) (b , z)) restriction-counit-projection
      restriction-counit-base-indices restriction-counit-base-composite restriction-counit-upper-indices
      restriction-counit-upper-composite restriction-counit-index-map restriction-counit-composition-square

#def restriction-counit-composition-gap-agrees-with-normalized-gap
  uses (B C P inner-P k a b x z)
  ( j : restriction-counit-upper-indices)
  : restriction-counit-composition-gap j = restriction-counit-normalized-gap j
  :=
    let E := total-type B P in
    let seg-E := is-segal-total-type-is-inner B P inner-P in
    let seg-B := is-segal-base-is-inner B P inner-P in
    let D := hom B a b in
    let M := hom E (a , x) (b , z) in
    let Q := restriction-counit-hom-pullback in
    let q := restriction-counit-projection in
    let ((c , y) , (f , g)) := j in
    let u : hom B a (k c) := \ t → first (f t) in
    let v : hom B (k c) b := \ t → first (g t) in
    let i := restriction-counit-index-map j in
    let w := comp-is-segal B seg-B a (k c) b u v in
    let sigma := witness-comp-is-segal B seg-B a (k c) b u v in
    let (d , T) := first (is-contr-dependent-composites-over-triangle B P inner-P a (k c) b u v w sigma x y z
      (\ t → second (f t)) (\ t → second (g t))) in
    let normalized : M := \ t → (w t , d t) in
    let C-E := Σ (h : M) , hom2 E (a , x) (k c , y) (b , z) f g h in
    let C-B := Σ (h : D) , hom2 B a (k c) b u v h in
    let contr-E := seg-E (a , x) (k c , y) (b , z) f g in
    let contr-B := seg-B a (k c) b u v in
    let e0 := first contr-E in
    let e1 : C-E := (normalized , \ ts → (sigma ts , T ts)) in
    let push : C-E → C-B := \ (h , A) → (\ t → first (h t) , \ ts → first (A ts)) in
    let b0 := first contr-B in
    let b1 := push e0 in
    let p-E := homotopy-contraction C-E contr-E e1 in
    let p-B := homotopy-contraction C-B contr-B b1 in
    let project-M : C-E → M := \ h → first h in
    let project-D : C-B → D := \ h → first h in
    let canonical := restriction-counit-composition-square j in
    let raw := ap C-E M e0 e1 project-M p-E in
    let selected := ap M D (first e0) normalized q raw in
    let via-composite := ap C-E D e0 e1 (\ h → q (project-M h)) p-E in
    let image := ap C-E C-B e0 e1 push p-E in
    let via-base := ap C-B D b1 b0 project-D image in
    let rev-p-B := rev C-B b0 b1 p-B in
    let via-reversed := ap C-B D b1 b0 project-D rev-p-B in
    let path-type := q (first e0) =_{D} w in
    let to-base := concat path-type selected via-composite via-base
      (rev-ap-comp C-E M D e0 e1 project-M q p-E)
      (ap-comp C-E C-B D e0 e1 push project-D p-E) in
    let compare := triple-concat path-type selected via-base via-reversed canonical to-base
      (ap (b1 = b0) path-type image rev-p-B (ap C-B D b1 b0 project-D)
        (all-paths-equal-is-contr C-B contr-B b1 b0 image rev-p-B))
      (ap-rev C-B D b0 b1 project-D p-B) in
    concat Q (restriction-counit-composition-gap j) (((first e0 , i) , selected))
      (restriction-counit-normalized-gap j)
      (ap path-type Q canonical selected (\ p → ((first e0 , i) , p))
        (rev path-type selected canonical compare))
      (ind-path-end M normalized
        (\ h p → ((h , i) , ap M D h normalized q p) =_{Q} restriction-counit-normalized-gap j)
        refl (first e0) raw)

#def is-discrete-reflection-representable-restriction-counit
  uses (funext extext B C P inner-P k a b x z)
  ( disc-C : is-discrete C)
  ( lifts : has-cocartesian-lifts B P)
  : is-discrete-reflection restriction-counit-upper-indices restriction-counit-hom-pullback
      restriction-counit-composition-gap
  :=
    let F := restriction-counit-upper-indices in
    let Q := restriction-counit-hom-pullback in
    let reflected := is-discrete-reflection-representable-restriction-counit-normalized disc-C lifts in
    (first reflected , \ S disc-S →
      is-equiv-homotopy (Q → S) (F → S)
        (\ f j → f (restriction-counit-composition-gap j))
        (\ f j → f (restriction-counit-normalized-gap j))
        (\ f → eq-htpy funext F (\ _ → S)
          (\ j → f (restriction-counit-composition-gap j))
          (\ j → f (restriction-counit-normalized-gap j))
          (\ j → ap Q S (restriction-counit-composition-gap j) (restriction-counit-normalized-gap j)
            f (restriction-counit-composition-gap-agrees-with-normalized-gap j)))
        (second reflected S disc-S))

#def equiv-chosen-pointwise-representable-restriction-counit
  uses (funext extext B C P inner-P k a b x z)
  ( disc-C : is-discrete C)
  ( lifts : has-cocartesian-lifts B P)
  ( L : U)
  ( eta : restriction-counit-upper-indices → L)
  ( reflect : is-discrete-reflection restriction-counit-upper-indices L eta)
  : Σ (e : Equiv L restriction-counit-hom-pullback) ,
    (j : restriction-counit-upper-indices) → first e (eta j) = restriction-counit-composition-gap j
  :=
    equiv-between-discrete-reflections funext restriction-counit-upper-indices L restriction-counit-hom-pullback
      eta restriction-counit-composition-gap reflect (is-discrete-reflection-representable-restriction-counit disc-C lifts)

#end restriction-counit
```
