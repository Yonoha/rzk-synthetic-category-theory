# Colimits in Artin gluing

For an indexing type \(I\), a diagram in the Artin gluing of
\(p:A\to B\) is a pair of diagrams with a natural transformation
from the \(B\)-diagram to the image of the \(A\)-diagram. The
diagonal functors of \(A\) and \(B\) form a strictly commuting
square. Applying the gluing adjunction to this square constructs
the colimit of a diagram in the gluing. Both projections preserve
colimits, as in [Sattler–Wärn, Lemma 4.1](https://arxiv.org/pdf/2603.28688#page=12).

```rzk
#lang rzk-1

#def artin-gluing-diagram-map
  ( I A B : U)
  ( p : A → B)
  : (I → A) → (I → B)
  := \ F i → p (F i)

#def pack-artin-gluing-diagram
  ( I A B : U)
  ( p : A → B)
  ( F : I → artin-gluing A B p)
  : artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p)
  :=
    ((\ i → first (F i)) , ((\ i → first (second (F i))) , (\ t i → second (second (F i)) t)))

#def unpack-artin-gluing-diagram
  ( I A B : U)
  ( p : A → B)
  ( (G , (F , h)) : artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p))
  : I → artin-gluing A B p
  := \ i → (G i , (F i , \ t → h t i))

#def equiv-hom-unpack-artin-gluing-diagram
  ( I A B : U)
  ( p : A → B)
  ( F G : artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p))
  : Equiv
      (hom (artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p)) F G)
      (hom (I → artin-gluing A B p)
        (unpack-artin-gluing-diagram I A B p F) (unpack-artin-gluing-diagram I A B p G))
  :=
    let unpack := unpack-artin-gluing-diagram I A B p in
    let pack := pack-artin-gluing-diagram I A B p in
    ((\ h t → unpack (h t)) , (((\ h t → pack (h t)) , \ _ → refl) , ((\ h t → pack (h t)) , \ _ → refl)))

#def artin-gluing-replace-target-arrow
  ( A B : U)
  ( p : A → B)
  ( x : artin-gluing A B p)
  ( b : B)
  ( a : A)
  ( h h' : hom B b (p a))
  ( equality : h = h')
  : Equiv (hom (artin-gluing A B p) x (b , (a , h))) (hom (artin-gluing A B p) x (b , (a , h')))
  :=
    equiv-transport (hom B b (p a)) (\ k → hom (artin-gluing A B p) x (b , (a , k))) h h' equality

#def artin-gluing-replace-target-arrow-projections
  ( A B : U)
  ( p : A → B)
  ( x : artin-gluing A B p)
  ( b : B)
  ( a : A)
  ( h h' : hom B b (p a))
  ( equality : h = h')
  ( w : hom (artin-gluing A B p) x (b , (a , h)))
  : let w' := first (artin-gluing-replace-target-arrow A B p x b a h h' equality) w in
    product
      ((\ t → first (w' t)) =_{hom B (first x) b} (\ t → first (w t)))
      ((\ t → first (second (w' t))) =_{hom A (first (second x)) a} (\ t → first (second (w t))))
  :=
    ind-path (hom B b (p a)) h
      (\ k path →
        let w' := first (artin-gluing-replace-target-arrow A B p x b a h k path) w in
        product
          ((\ t → first (w' t)) =_{hom B (first x) b} (\ t → first (w t)))
          ((\ t → first (second (w' t))) =_{hom A (first (second x)) a} (\ t → first (second (w t)))))
      (refl , refl) h' equality



#def colimit-representing-map-evaluates-at-leg
  ( funext : FunExt)
  ( I C : U)
  ( seg-C : is-segal C)
  ( D : I → C)
  ( c : colimit I C D)
  ( b : C)
  ( h : hom C (first (first c)) b)
  ( i : I)
  : (\ t → first (second (representing-element-family-cocone-colimit funext I C seg-C D c) b) h t i)
    =_{hom C (D i) b} comp-is-segal C seg-C (D i) (first (first c)) b (\ t → second (first c) t i) h
  :=
    let q := first (first c) in
    let P := family-cocone I C D in
    let rep := second (representing-element-family-cocone-colimit funext I C seg-C D c) in
    let Phi : (z : C) → hom C q z → hom C (D i) z := \ z k t → first (rep z) k t i in
    let e : first (rep q) (id-hom C q) = second (first c) :=
      evid-yon C seg-C q P (is-covariant-family-cone-is-segal funext I C seg-C D) (second (first c)) in
    let compute-unit := ap (P q) (hom C (D i) q) (first (rep q) (id-hom C q)) (second (first c))
      (\ k t → k t i) e in
    let first-leg := Phi q (id-hom C q) in
    let canonical : hom C (D i) q := \ t → second (first c) t i in
    let post : hom C (D i) q → hom C (D i) b := \ k → comp-is-segal C seg-C (D i) q b k h in
    let yoneda := yon-evid-twice-pointwise C seg-C q (hom C (D i))
      (is-covariant-representable-is-segal C seg-C (D i)) Phi b h in
    concat (hom C (D i) b) (Phi b h) (post first-leg) (post canonical)
      (rev (hom C (D i) b) (post first-leg) (Phi b h) yoneda)
      (ap (hom C (D i) q) (hom C (D i) b) first-leg canonical post compute-unit)

#def postcompose-cocone-with-map
  ( I X Y : U)
  ( F : I → X)
  ( f : X → Y)
  ( (x , k) : cocone I X F)
  : cocone I Y (\ i → f (F i))
  := (f x , \ t i → f (k t i))

#def is-initial-postcompose-cocone-from-chosen-colimit
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I X Y : U)
  ( seg-X : is-segal X)
  ( seg-Y : is-segal Y)
  ( F : I → X)
  ( f : X → Y)
  ( chosen : colimit I X F)
  ( preserved : is-initial (cocone I Y (\ i → f (F i)))
      (postcompose-cocone-with-map I X Y F f (first chosen)))
  ( W : colimit I X F)
  : is-initial (cocone I Y (\ i → f (F i))) (postcompose-cocone-with-map I X Y F f (first W))
  :=
    let U-X := cocone I X F in
    let U-Y := cocone I Y (\ i → f (F i)) in
    let K := postcompose-cocone-with-map I X Y F f in
    let seg-U-X := is-segal-cocone-is-segal funext extext I X seg-X F in
    let seg-U-Y := is-segal-cocone-is-segal funext extext I Y seg-Y (\ i → f (F i)) in
    let e := iso-colimit-is-segal funext extext I X seg-X F chosen W in
    let k := ap-hom U-X U-Y K (first chosen) (first W) (first e) in
    is-initial-iso-is-initial extext U-Y seg-U-Y (K (first chosen)) (K (first W)) preserved
      (k , ap-hom-is-iso-arrow U-X U-Y seg-U-X seg-U-Y K (first chosen) (first W) (first e) (second e))

#section artin-gluing-colimits

#variables I A B : U
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable p : A → B
#variable colims-A : (F : I → A) → colimit I A F
#variable colims-B : (F : I → B) → colimit I B F

#def colimit-gluing-square
  uses (I A B p)
  : hom (A → (I → B))
      (\ a → artin-gluing-diagram-map I A B p (constant I A a))
      (\ a → constant I B (p a))
  := \ _ a i → p a

#def is-iso-colimit-gluing-square
  uses (I A B funext seg-B p)
  ( a : A)
  : is-iso-arrow (I → B) (is-segal-function-type funext I (\ _ → B) (\ _ → seg-B))
      (constant I B (p a)) (constant I B (p a)) (\ t → colimit-gluing-square t a)
  := is-iso-arrow-id-hom (I → B) (is-segal-function-type funext I (\ _ → B) (\ _ → seg-B)) (constant I B (p a))

#def artin-gluing-diagonal-on-pairs
  uses (I A B funext extext seg-B p)
  : artin-gluing A B p → artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p)
  :=
    right-map-artin-gluing extext A B (I → A) (I → B)
      (is-segal-function-type funext I (\ _ → B) (\ _ → seg-B)) p (artin-gluing-diagram-map I A B p)
      (constant I A) (constant I B) colimit-gluing-square is-iso-colimit-gluing-square

#def artin-gluing-diagonal-on-pairs-arrow
  uses (I A B funext extext seg-B p)
  ( x : artin-gluing A B p)
  : second (second (artin-gluing-diagonal-on-pairs x)) =
    second (second (pack-artin-gluing-diagram I A B p (constant I (artin-gluing A B p) x)))
  :=
    let seg := is-segal-function-type funext I (\ _ → B) (\ _ → seg-B) in
    let b := constant I B (first x) in
    let c := constant I B (p (first (second x))) in
    let h : hom (I → B) b c := \ t i → second (second x) t in
    comp-id-is-segal (I → B) seg b c h

#def artin-gluing-colimit-on-pairs
  uses (I A B funext seg-A seg-B p colims-A colims-B)
  : artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p) → artin-gluing A B p
  :=
    left-map-artin-gluing A B (I → A) (I → B)
      (is-segal-function-type funext I (\ _ → B) (\ _ → seg-B))
      p (artin-gluing-diagram-map I A B p) (constant I A) (constant I B)
      (chosen-colimit-functor I A colims-A) (chosen-colimit-functor I B colims-B)
      (is-transposing-adj-chosen-colimits funext I A seg-A colims-A)
      (is-transposing-adj-chosen-colimits funext I B seg-B colims-B) colimit-gluing-square

#def artin-gluing-colimit-functor
  uses (I A B funext seg-A seg-B p colims-A colims-B)
  : (I → artin-gluing A B p) → artin-gluing A B p
  := \ F → artin-gluing-colimit-on-pairs (pack-artin-gluing-diagram I A B p F)

#def artin-gluing-colimit-adjunction-on-pairs
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  : is-transposing-adj (artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p))
      (artin-gluing A B p) artin-gluing-colimit-on-pairs artin-gluing-diagonal-on-pairs
  :=
    transposing-adjunction-artin-gluing extext A B (I → A) (I → B) seg-A seg-B
      (is-segal-function-type funext I (\ _ → A) (\ _ → seg-A))
      (is-segal-function-type funext I (\ _ → B) (\ _ → seg-B))
      p (artin-gluing-diagram-map I A B p) (constant I A) (constant I B)
      (chosen-colimit-functor I A colims-A) (chosen-colimit-functor I B colims-B)
      (is-transposing-adj-chosen-colimits funext I A seg-A colims-A)
      (is-transposing-adj-chosen-colimits funext I B seg-B colims-B) colimit-gluing-square is-iso-colimit-gluing-square

#def is-transposing-adj-artin-gluing-colimit
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  : is-transposing-adj (I → artin-gluing A B p) (artin-gluing A B p)
      artin-gluing-colimit-functor (constant I (artin-gluing A B p))
  :=
    let G := artin-gluing A B p in
    let D := artin-gluing (I → A) (I → B) (artin-gluing-diagram-map I A B p) in
    \ F x →
      let packed := pack-artin-gluing-diagram I A B p F in
      let right := artin-gluing-diagonal-on-pairs x in
      let normalized := pack-artin-gluing-diagram I A B p (constant I G x) in
      equiv-triple-comp (hom G (artin-gluing-colimit-functor F) x)
        (hom D packed right) (hom D packed normalized) (hom (I → G) F (constant I G x))
        (artin-gluing-colimit-adjunction-on-pairs packed x)
        (artin-gluing-replace-target-arrow (I → A) (I → B) (artin-gluing-diagram-map I A B p) packed
          (first normalized) (first (second normalized)) (second (second right)) (second (second normalized))
          (artin-gluing-diagonal-on-pairs-arrow x))
        (equiv-hom-unpack-artin-gluing-diagram I A B p packed normalized)

#def chosen-artin-gluing-colimit
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  ( F : I → artin-gluing A B p)
  : colimit I (artin-gluing A B p) F
  :=
    let P : B → U := comma-under A B p in
    let seg-G := is-segal-total-type-is-inner B P (is-inner-family-relative-comma-under extext A B seg-A seg-B p) in
    colimit-from-diagonal-adjunction extext I (artin-gluing A B p) seg-G
      artin-gluing-colimit-functor is-transposing-adj-artin-gluing-colimit F


#def artin-gluing-colimit-projects-to-base
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  ( F : I → artin-gluing A B p)
  : postcompose-cocone-with-map I (artin-gluing A B p) B F (\ x → first x)
      (first (chosen-artin-gluing-colimit F)) =
    first (colims-B (\ i → first (F i)))
  :=
    let G := artin-gluing A B p in
    let q := artin-gluing-diagram-map I A B p in
    let D := artin-gluing (I → A) (I → B) q in
    let packed := pack-artin-gluing-diagram I A B p F in
    let x := artin-gluing-colimit-functor F in
    let right := artin-gluing-diagonal-on-pairs x in
    let normalized := pack-artin-gluing-diagram I A B p (constant I G x) in
    let unit-pairs := transposing-unit-component D G
      artin-gluing-colimit-on-pairs artin-gluing-diagonal-on-pairs artin-gluing-colimit-adjunction-on-pairs packed in
    let normalize := artin-gluing-replace-target-arrow-projections (I → A) (I → B) q packed
      (first normalized) (first (second normalized)) (second (second right)) (second (second normalized))
      (artin-gluing-diagonal-on-pairs-arrow x) unit-pairs in
    let H : I → B := \ i → first (F i) in
    let b := first x in
    let C := family-cocone I B H b in
    let projected : C := \ t i → first (second (first (chosen-artin-gluing-colimit F)) t i) in
    let component : C := \ t → first (unit-pairs t) in
    let chosen : C := second (first (colims-B H)) in
    ap C (cocone I B H) projected chosen (\ k → (b , k))
      (concat C projected component chosen (first normalize)
        (chosen-colimit-unit-is-cocone funext I B seg-B colims-B H))

#def artin-gluing-base-projection-preserves-colimits
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  ( F : I → artin-gluing A B p)
  ( W : colimit I (artin-gluing A B p) F)
  : is-initial (cocone I B (\ i → first (F i)))
      (postcompose-cocone-with-map I (artin-gluing A B p) B F (\ x → first x) (first W))
  :=
    let G := artin-gluing A B p in
    let P : B → U := comma-under A B p in
    let seg-G := is-segal-total-type-is-inner B P (is-inner-family-relative-comma-under extext A B seg-A seg-B p) in
    let H : I → B := \ i → first (F i) in
    let chosen := chosen-artin-gluing-colimit F in
    let projected := postcompose-cocone-with-map I G B F (\ x → first x) (first chosen) in
    let preserved := transport-rev (cocone I B H) (is-initial (cocone I B H))
      projected (first (colims-B H)) (artin-gluing-colimit-projects-to-base F) (second (colims-B H)) in
    is-initial-postcompose-cocone-from-chosen-colimit funext extext I G B seg-G seg-B F
      (\ x → first x) chosen preserved W


#def artin-gluing-colimit-projects-to-domain
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  ( F : I → artin-gluing A B p)
  : postcompose-cocone-with-map I (artin-gluing A B p) A F (\ x → first (second x))
      (first (chosen-artin-gluing-colimit F)) =
    first (colims-A (\ i → first (second (F i))))
  :=
    let G := artin-gluing A B p in
    let q := artin-gluing-diagram-map I A B p in
    let D := artin-gluing (I → A) (I → B) q in
    let packed := pack-artin-gluing-diagram I A B p F in
    let x := artin-gluing-colimit-functor F in
    let right := artin-gluing-diagonal-on-pairs x in
    let normalized := pack-artin-gluing-diagram I A B p (constant I G x) in
    let unit-pairs := transposing-unit-component D G
      artin-gluing-colimit-on-pairs artin-gluing-diagonal-on-pairs artin-gluing-colimit-adjunction-on-pairs packed in
    let normalize := artin-gluing-replace-target-arrow-projections (I → A) (I → B) q packed
      (first normalized) (first (second normalized)) (second (second right)) (second (second normalized))
      (artin-gluing-diagonal-on-pairs-arrow x) unit-pairs in
    let H : I → A := \ i → first (second (F i)) in
    let b := first (second x) in
    let C := family-cocone I A H b in
    let projected : C := \ t i → first (second (second (first (chosen-artin-gluing-colimit F)) t i)) in
    let component : C := \ t → first (second (unit-pairs t)) in
    let chosen : C := second (first (colims-A H)) in
    ap C (cocone I A H) projected chosen (\ k → (b , k))
      (concat C projected component chosen (second normalize)
        (chosen-colimit-unit-is-cocone funext I A seg-A colims-A H))

#def artin-gluing-domain-projection-preserves-colimits
  uses (I A B funext extext seg-A seg-B p colims-A colims-B)
  ( F : I → artin-gluing A B p)
  ( W : colimit I (artin-gluing A B p) F)
  : is-initial (cocone I A (\ i → first (second (F i))))
      (postcompose-cocone-with-map I (artin-gluing A B p) A F (\ x → first (second x)) (first W))
  :=
    let G := artin-gluing A B p in
    let P : B → U := comma-under A B p in
    let seg-G := is-segal-total-type-is-inner B P (is-inner-family-relative-comma-under extext A B seg-A seg-B p) in
    let H : I → A := \ i → first (second (F i)) in
    let chosen := chosen-artin-gluing-colimit F in
    let projected := postcompose-cocone-with-map I G A F (\ x → first (second x)) (first chosen) in
    let preserved := transport-rev (cocone I A H) (is-initial (cocone I A H))
      projected (first (colims-A H)) (artin-gluing-colimit-projects-to-domain F) (second (colims-A H)) in
    is-initial-postcompose-cocone-from-chosen-colimit funext extext I G A seg-G seg-A F
      (\ x → first (second x)) chosen preserved W

#end artin-gluing-colimits
```
