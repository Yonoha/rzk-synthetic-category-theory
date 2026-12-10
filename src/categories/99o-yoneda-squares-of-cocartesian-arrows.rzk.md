# Yoneda squares of cocartesian arrows

Precomposition by a cocartesian arrow gives a pullback square of
mapping types over the corresponding precomposition in the base.
We use the selected dependent composite to compare the projections
of the two composites. This is the pointwise cocartesian calculation
used for the restriction of the Yoneda gluing in
[Sattler–Wärn, Lemma 5.4](https://arxiv.org/pdf/2603.28688#page=20).

```rzk
#lang rzk-1

#def equiv-hom-total-and-dependent-arrows
  ( B : U)
  ( P : B → U)
  ( a b : B)
  ( x : P a)
  ( y : P b)
  : Equiv (hom (total-type B P) (a , x) (b , y))
      (Σ (u : hom B a b) , dhom B a b u P x y)
  :=
    let S := hom (total-type B P) (a , x) (b , y) in
    let T := Σ (u : hom B a b) , dhom B a b u P x y in
    let split : S → T := \ f → (\ t → first (f t) , \ t → second (f t)) in
    let assemble : T → S := \ (u , f) t → (u t , f t) in
    (split , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))

#section representable-square-of-cocartesian-arrow

#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variables a b c : B
#variable u : hom B a b
#variable x : P a
#variable y : P b
#variable z : P c
#variable f : dhom B a b u P x y
#variable cocart : is-cocartesian-arrow B a b u P x y f

#def cocartesian-yoneda-base-composite
  uses (B P inner-P a b c u)
  : hom B b c → hom B a c
  := precomp-is-segal B (is-segal-base-is-inner B P inner-P) a b u c

#def equiv-cocartesian-yoneda-dependent-composite
  uses (B P inner-P a b c u x y z f cocart)
  ( v : hom B b c)
  : Equiv (dhom B b c v P y z) (dhom B a c (cocartesian-yoneda-base-composite v) P x z)
  :=
    let seg-B := is-segal-base-is-inner B P inner-P in
    let w := cocartesian-yoneda-base-composite v in
    let sigma := witness-comp-is-segal B seg-B a b c u v in
    equiv-relation-with-contractible-fibers
      (dhom B b c v P y z) (dhom B a c w P x z)
      (\ g h → dhom2 B a b c u v w sigma P x y z f g h)
      (\ g → is-contr-dependent-composites-over-triangle B P inner-P a b c u v w sigma x y z f g)
      (cocart c v w sigma z)

#def comp-in-total-cocartesian-yoneda
  uses (B P inner-P a b c u x y z f)
  : hom (total-type B P) (b , y) (c , z) → hom (total-type B P) (a , x) (c , z)
  :=
    let E := total-type B P in
    precomp-is-segal E (is-segal-total-type-is-inner B P inner-P)
      (a , x) (b , y) (\ t → (u t , f t)) (c , z)

#def cocartesian-yoneda-composition-compatibility
  uses (B P inner-P a b c u x y z f cocart)
  ( j : hom (total-type B P) (b , y) (c , z))
  : let split := first (equiv-hom-total-and-dependent-arrows B P a c x z) in
    let v : hom B b c := \ t → first (j t) in
    let g : dhom B b c v P y z := \ t → second (j t) in
    split (comp-in-total-cocartesian-yoneda j) =
      (cocartesian-yoneda-base-composite v , first (equiv-cocartesian-yoneda-dependent-composite v) g)
  :=
    let E := total-type B P in
    let seg-B := is-segal-base-is-inner B P inner-P in
    let seg-E := is-segal-total-type-is-inner B P inner-P in
    let H := hom E (a , x) (c , z) in
    let T := Σ (w : hom B a c) , dhom B a c w P x z in
    let split := first (equiv-hom-total-and-dependent-arrows B P a c x z) in
    let total-f : hom E (a , x) (b , y) := \ t → (u t , f t) in
    let v : hom B b c := \ t → first (j t) in
    let g : dhom B b c v P y z := \ t → second (j t) in
    let w := cocartesian-yoneda-base-composite v in
    let sigma := witness-comp-is-segal B seg-B a b c u v in
    let (h , witness) := first (is-contr-dependent-composites-over-triangle B P inner-P
      a b c u v w sigma x y z f g) in
    let other : H := \ t → (w t , h t) in
    ap H T (comp-in-total-cocartesian-yoneda j) other split
      (uniqueness-comp-is-segal E seg-E (a , x) (b , y) (c , z) total-f j other
        (\ ts → (sigma ts , witness ts)))

#def cocartesian-yoneda-square-homotopy
  uses (B P inner-P a b c u x y z f cocart)
  ( j : hom (total-type B P) (b , y) (c , z))
  : (\ t → first (comp-in-total-cocartesian-yoneda j t)) =_{hom B a c}
    cocartesian-yoneda-base-composite (\ t → first (j t))
  :=
    let T := Σ (w : hom B a c) , dhom B a c w P x z in
    let split := first (equiv-hom-total-and-dependent-arrows B P a c x z) in
    let v : hom B b c := \ t → first (j t) in
    ap T (hom B a c) (split (comp-in-total-cocartesian-yoneda j))
      (cocartesian-yoneda-base-composite v ,
        first (equiv-cocartesian-yoneda-dependent-composite v) (\ t → second (j t)))
      (\ s → first s) (cocartesian-yoneda-composition-compatibility j)

#def is-equiv-gap-of-cocartesian-yoneda-square
  uses (B P inner-P a b c u x y z f cocart)
  : let E := total-type B P in
    let D := hom B a c in
    let M := hom E (a , x) (c , z) in
    let K := hom B b c in
    let H := hom E (b , y) (c , z) in
    let q : M → D := \ h t → first (h t) in
    let k : H → K := \ j t → first (j t) in
    let r := cocartesian-yoneda-base-composite in
    is-equiv H (relative-product D M q K r)
      (gap-map-comm-square D M q K r H comp-in-total-cocartesian-yoneda k cocartesian-yoneda-square-homotopy)
  :=
    let E := total-type B P in
    let D := hom B a c in
    let M := hom E (a , x) (c , z) in
    let K := hom B b c in
    let H := hom E (b , y) (c , z) in
    let q : M → D := \ h t → first (h t) in
    let k : H → K := \ j t → first (j t) in
    let r := cocartesian-yoneda-base-composite in
    let dep-M : D → U := \ w → dhom B a c w P x z in
    let dep-H : K → U := \ v → dhom B b c v P y z in
    let H' := total-type K (\ v → dep-M (r v)) in
    let e-H := equiv-hom-total-and-dependent-arrows B P b c y z in
    let lift := total-equiv-family-of-equiv K dep-H (\ v → dep-M (r v))
      equiv-cocartesian-yoneda-dependent-composite in
    let e := equiv-comp H (total-type K dep-H) H' e-H lift in
    let V := total-type D dep-M in
    let project : V → D := \ v → first v in
    let e-M := equiv-hom-total-and-dependent-arrows B P a c x z in
    let Q := relative-product D M q K r in
    let T := relative-product D V project K r in
    let e-prod := equiv-product-equivs M V e-M K K (equiv-identity K) in
    let compare := equiv-total-pullback-is-equiv (product M K) (product V K)
      (first e-prod) (second e-prod) (\ (v , h) → project v = r h) in
    let model := equiv-relative-product-of-a-total-type-and-a-pullback-family D K dep-M r in
    let gap := gap-map-comm-square D M q K r H comp-in-total-cocartesian-yoneda k
      cocartesian-yoneda-square-homotopy in
    let equiv-to-model := equiv-comp H H' T e model in
    let agree : (j : H) → first compare (gap j) = first equiv-to-model j :=
      \ j →
        let v := k j in
        let dep := second (first e j) in
        ind-path-end V (r v , dep)
          (\ w p → ((w , v) , ap V D w (r v , dep) project p) =_{T} first equiv-to-model j)
          refl (first e-M (comp-in-total-cocartesian-yoneda j)) (cocartesian-yoneda-composition-compatibility j) in
    is-equiv-right-factor H Q T gap (first compare) (second compare)
      (is-equiv-homotopy H T (\ j → first compare (gap j)) (first equiv-to-model) agree (second equiv-to-model))

#end representable-square-of-cocartesian-arrow
```

## The canonical composition homotopy

The path in the pullback criterion agrees with the usual composition
law of the projection functor. In the type of base composites, the
image of the comparison of total composites and the inverse of the
contraction give paths with the same endpoints. Contractibility of
the base composite type identifies the paths before projection to Hom.

```rzk
#section projection-coherence-for-cocartesian-yoneda-square

#variable B : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variables a b c : B
#variable u : hom B a b
#variable x : P a
#variable y : P b
#variable z : P c
#variable f : dhom B a b u P x y

#def projection-coherence-of-cocartesian-yoneda-square
  uses (B P inner-P a b c u x y z f)
  ( j : hom (total-type B P) (b , y) (c , z))
  : (\ t → first (comp-in-total-cocartesian-yoneda B P inner-P a b c u x y z f j t)) =_{hom B a c}
    cocartesian-yoneda-base-composite B P inner-P a b c u (\ t → first (j t))
  :=
    let E := total-type B P in
    rev-functors-pres-comp E B (is-segal-total-type-is-inner B P inner-P)
      (is-segal-base-is-inner B P inner-P) (\ e → first e) (a , x) (b , y) (c , z)
      (\ t → (u t , f t)) j

#variable cocart : is-cocartesian-arrow B a b u P x y f

#def cocartesian-yoneda-square-homotopy-agrees-with-projection
  uses (B P inner-P a b c u x y z f cocart)
  ( j : hom (total-type B P) (b , y) (c , z))
  : cocartesian-yoneda-square-homotopy B P inner-P a b c u x y z f cocart j =
    projection-coherence-of-cocartesian-yoneda-square j
  :=
    let E := total-type B P in
    let seg-E := is-segal-total-type-is-inner B P inner-P in
    let seg-B := is-segal-base-is-inner B P inner-P in
    let H := hom E (a , x) (c , z) in
    let D := hom B a c in
    let V := Σ (w : D) , dhom B a c w P x z in
    let total-f : hom E (a , x) (b , y) := \ t → (u t , f t) in
    let v : hom B b c := \ t → first (j t) in
    let g : dhom B b c v P y z := \ t → second (j t) in
    let w := comp-is-segal B seg-B a b c u v in
    let sigma := witness-comp-is-segal B seg-B a b c u v in
    let (h , witness) := first (is-contr-dependent-composites-over-triangle B P inner-P
      a b c u v w sigma x y z f g) in
    let C-E := Σ (k : H) , hom2 E (a , x) (b , y) (c , z) total-f j k in
    let C-B := Σ (k : D) , hom2 B a b c u v k in
    let contr-E := seg-E (a , x) (b , y) (c , z) total-f j in
    let contr-B := seg-B a b c u v in
    let e0 := first contr-E in
    let e1 : C-E := (\ t → (w t , h t) , \ ts → (sigma ts , witness ts)) in
    let b0 := first contr-B in
    let F : C-E → C-B := \ (k , T) → (\ t → first (k t) , \ ts → first (T ts)) in
    let b1 := F e0 in
    let p-E := homotopy-contraction C-E contr-E e1 in
    let p-B := homotopy-contraction C-B contr-B b1 in
    let compare := ap C-E C-B e0 e1 F p-E in
    let project-H : C-E → H := \ c' → first c' in
    let project-D : C-B → D := \ c' → first c' in
    let project : H → D := \ k t → first (k t) in
    let split := first (equiv-hom-total-and-dependent-arrows B P a c x z) in
    let pr : V → D := \ k → first k in
    let m := first b1 in
    let n := first b0 in
    let via-H := ap C-E H e0 e1 project-H p-E in
    let selected := cocartesian-yoneda-square-homotopy B P inner-P a b c u x y z f cocart j in
    let image-H := ap H D (first e0) (first e1) project via-H in
    let image-composite := ap C-E D e0 e1 (\ p → project (project-H p)) p-E in
    let image-B := ap C-B D b1 b0 project-D compare in
    let chosen-to-image := triple-concat (m = n) selected image-H image-composite image-B
      (rev-ap-comp H V D (first e0) (first e1) split pr via-H)
      (rev-ap-comp C-E H D e0 e1 project-H project p-E)
      (ap-comp C-E C-B D e0 e1 F project-D p-E) in
    let rev-p-B := rev C-B b0 b1 p-B in
    let comparison := all-paths-equal-is-contr C-B contr-B b1 b0 compare rev-p-B in
    let from-reversed := ap C-B D b1 b0 project-D rev-p-B in
    triple-concat (m = n) selected image-B from-reversed (projection-coherence-of-cocartesian-yoneda-square j)
      chosen-to-image
      (ap (b1 = b0) (m = n) compare rev-p-B (ap C-B D b1 b0 project-D) comparison)
      (ap-rev C-B D b0 b1 project-D p-B)

#def is-equiv-gap-of-cocartesian-yoneda-square-with-projection-coherence
  uses (B P inner-P a b c u x y z f cocart)
  : let E := total-type B P in
    let D := hom B a c in
    let M := hom E (a , x) (c , z) in
    let K := hom B b c in
    let H := hom E (b , y) (c , z) in
    let q : M → D := \ h t → first (h t) in
    let k : H → K := \ j t → first (j t) in
    let r := cocartesian-yoneda-base-composite B P inner-P a b c u in
    let g := comp-in-total-cocartesian-yoneda B P inner-P a b c u x y z f in
    is-equiv H (relative-product D M q K r)
      (gap-map-comm-square D M q K r H g k projection-coherence-of-cocartesian-yoneda-square)
  :=
    let E := total-type B P in
    let D := hom B a c in
    let M := hom E (a , x) (c , z) in
    let K := hom B b c in
    let H := hom E (b , y) (c , z) in
    let q : M → D := \ h t → first (h t) in
    let k : H → K := \ j t → first (j t) in
    let r := cocartesian-yoneda-base-composite B P inner-P a b c u in
    let g := comp-in-total-cocartesian-yoneda B P inner-P a b c u x y z f in
    let chosen := cocartesian-yoneda-square-homotopy B P inner-P a b c u x y z f cocart in
    let R := relative-product D M q K r in
    is-equiv-rev-homotopy H R
      (gap-map-comm-square D M q K r H g k chosen)
      (gap-map-comm-square D M q K r H g k projection-coherence-of-cocartesian-yoneda-square)
      (\ j → ap (q (g j) = r (k j)) R
        (chosen j) (projection-coherence-of-cocartesian-yoneda-square j) (\ p → ((g j , k j) , p))
        (cocartesian-yoneda-square-homotopy-agrees-with-projection j))
      (is-equiv-gap-of-cocartesian-yoneda-square B P inner-P a b c u x y z f cocart)

#end projection-coherence-for-cocartesian-yoneda-square
```

## Sections of the representable square

A pointwise pullback square gives a pullback square on sections. The
commutativity path on sections is obtained from the pointwise paths
by function extensionality. This allows the cocartesian calculation
to be used for families of marked arrows, including after
reindexing by the total type of a representable right family.

```rzk
#section pullback-on-sections

#variable funext : FunExt
#variable I : U
#variables D M K H : I → U
#variable q : (i : I) → M i → D i
#variable r : (i : I) → K i → D i
#variable b : (i : I) → H i → M i
#variable k : (i : I) → H i → K i
#variable square : (i : I) → (h : H i) → q i (b i h) = r i (k i h)

#def map-on-sections
  ( X Y : I → U)
  ( f : (i : I) → X i → Y i)
  : ((i : I) → X i) → ((i : I) → Y i)
  := \ s i → f i (s i)

#def equiv-pullback-of-sections-and-sections-of-pullback
  uses (I funext D M K q r)
  :
    let S : (I → U) → U := \ X → (i : I) → X i in
    Equiv (relative-product (S D) (S M) (map-on-sections M D q) (S K) (map-on-sections K D r))
      ((i : I) → relative-product (D i) (M i) (q i) (K i) (r i))
  :=
    let S : (I → U) → U := \ X → (i : I) → X i in
    let T := relative-product (S D) (S M) (map-on-sections M D q) (S K) (map-on-sections K D r) in
    let point : I → U := \ i → product (M i) (K i) in
    let paths : (i : I) → point i → U := \ i (m , n) → q i m = r i n in
    let A := product (S M) (S K) in
    let C : A → U := \ (m , n) → (\ i → q i (m i)) =_{S D} (\ i → r i (n i)) in
    let B := S point in
    let assemble : A → B := \ (m , n) i → (m i , n i) in
    let unpack : B → A := \ mn → (\ i → first (mn i) , \ i → second (mn i)) in
    let is-equiv-assemble : is-equiv A B assemble := ((unpack , \ _ → refl) , (unpack , \ _ → refl)) in
    let V : B → U := \ mn → (i : I) → paths i (mn i) in
    let middle := total-type A (\ a → V (assemble a)) in
    let expand-paths : Equiv T middle := total-equiv-family-of-equiv A C (\ a → V (assemble a))
      (\ (m , n) → equiv-FunExt funext I D (\ i → q i (m i)) (\ i → r i (n i))) in
    equiv-triple-comp T middle (total-type B V) ((i : I) → Σ (p : point i) , paths i p)
      expand-paths (equiv-total-pullback-is-equiv A B assemble is-equiv-assemble V)
      (inv-equiv-choice I point paths)

#def pullback-on-sections-square
  uses (I funext D M K H q r b k square)
  ( h : (i : I) → H i)
  : (\ i → q i (b i (h i))) =_{(i : I) → D i} (\ i → r i (k i (h i)))
  :=
    let left : (i : I) → D i := \ i → q i (b i (h i)) in
    let right : (i : I) → D i := \ i → r i (k i (h i)) in
    let e := equiv-FunExt funext I D left right in
    first (inv-equiv (left = right) ((i : I) → left i = right i) e) (\ i → square i (h i))

#def is-equiv-gap-on-sections-from-pointwise-pullback
  uses (I funext D M K H q r b k square)
  ( pointwise : (i : I) → is-equiv (H i) (relative-product (D i) (M i) (q i) (K i) (r i))
      (gap-map-comm-square (D i) (M i) (q i) (K i) (r i) (H i) (b i) (k i) (square i)))
  :
    let S : (I → U) → U := \ X → (i : I) → X i in
    let T := relative-product (S D) (S M) (map-on-sections M D q) (S K) (map-on-sections K D r) in
    is-equiv (S H) T (gap-map-comm-square (S D) (S M) (map-on-sections M D q)
      (S K) (map-on-sections K D r) (S H) (map-on-sections H M b) (map-on-sections H K k)
      pullback-on-sections-square)
  :=
    let S : (I → U) → U := \ X → (i : I) → X i in
    let T := relative-product (S D) (S M) (map-on-sections M D q) (S K) (map-on-sections K D r) in
    let P : I → U := \ i → relative-product (D i) (M i) (q i) (K i) (r i) in
    let map-pointwise : S H → S P :=
      \ h i → gap-map-comm-square (D i) (M i) (q i) (K i) (r i) (H i) (b i) (k i) (square i) (h i) in
    let g := gap-map-comm-square (S D) (S M) (map-on-sections M D q)
      (S K) (map-on-sections K D r) (S H) (map-on-sections H M b) (map-on-sections H K k)
      pullback-on-sections-square in
    let e := equiv-pullback-of-sections-and-sections-of-pullback in
    let agree : (h : S H) → first e (g h) = map-pointwise h :=
      \ h →
        let left : S D := \ i → q i (b i (h i)) in
        let right : S D := \ i → r i (k i (h i)) in
        let path := pullback-on-sections-square h in
        let beta := inv-equiv-cancel' (left = right) ((i : I) → left i = right i)
          (equiv-FunExt funext I D left right) (\ i → square i (h i)) in
        ap ((i : I) → left i = right i) (S P)
          (htpy-eq I D left right path) (\ i → square i (h i))
          (\ paths i → ((b i (h i) , k i (h i)) , paths i)) beta in
    is-equiv-right-factor (S H) T (S P) g (first e) (second e)
      (is-equiv-homotopy (S H) (S P) (comp (S H) T (S P) (first e) g) map-pointwise agree
        (is-equiv-function-is-equiv-family funext I H P (\ i →
          gap-map-comm-square (D i) (M i) (q i) (K i) (r i) (H i) (b i) (k i) (square i)) pointwise))

#end pullback-on-sections
```

## Restricting the Yoneda gluing along marked arrows

For each index in a family of base arrows, choose a cocartesian lift.
Restrict the two representables associated to a fixed target along
the two endpoint maps. The square between these restrictions
induces a pullback on maps out of every test family. When the test
family is contravariant these maps are maps of right families in
the sense of the previous module. No category of all right families
is needed for this square.

```rzk
#def is-equiv-gap-on-family-maps-of-cocartesian-yoneda-restrictions
  ( funext : FunExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( W : U)
  ( a b : W → B)
  ( u : hom (W → B) a b)
  ( x : (w : W) → P (a w))
  ( y : (w : W) → P (b w))
  ( f : (w : W) → dhom B (a w) (b w) (\ t → u t w) P (x w) (y w))
  ( cocart : (w : W) → is-cocartesian-arrow B (a w) (b w) (\ t → u t w) P (x w) (y w) (f w))
  ( c : B)
  ( z : P c)
  ( R : W → U)
  :
    let E := total-type B P in
    let I := total-type W R in
    let D : I → U := \ (w , _) → hom B (a w) c in
    let M : I → U := \ (w , _) → hom E (a w , x w) (c , z) in
    let K : I → U := \ (w , _) → hom B (b w) c in
    let H : I → U := \ (w , _) → hom E (b w , y w) (c , z) in
    let q : (i : I) → M i → D i := \ _ h t → first (h t) in
    let k : (i : I) → H i → K i := \ _ h t → first (h t) in
    let r : (i : I) → K i → D i :=
      \ (w , _) → cocartesian-yoneda-base-composite B P inner-P (a w) (b w) c (\ t → u t w) in
    let g : (i : I) → H i → M i :=
      \ (w , _) → comp-in-total-cocartesian-yoneda B P inner-P (a w) (b w) c (\ t → u t w) (x w) (y w) z (f w) in
    let h : (i : I) → (j : H i) → q i (g i j) = r i (k i j) :=
      \ (w , _) j → projection-coherence-of-cocartesian-yoneda-square B P inner-P (a w) (b w) c
        (\ t → u t w) (x w) (y w) z (f w) j in
    let S : (I → U) → U := \ X → (i : I) → X i in
    is-equiv (S H)
      (relative-product (S D) (S M) (map-on-sections I M D q) (S K) (map-on-sections I K D r))
      (gap-map-comm-square (S D) (S M) (map-on-sections I M D q) (S K) (map-on-sections I K D r)
        (S H) (map-on-sections I H M g) (map-on-sections I H K k)
        (pullback-on-sections-square funext I D M K H q r g k h))
  :=
    let E := total-type B P in
    let I := total-type W R in
    let D : I → U := \ (w , _) → hom B (a w) c in
    let M : I → U := \ (w , _) → hom E (a w , x w) (c , z) in
    let K : I → U := \ (w , _) → hom B (b w) c in
    let H : I → U := \ (w , _) → hom E (b w , y w) (c , z) in
    let q : (i : I) → M i → D i := \ _ h t → first (h t) in
    let k : (i : I) → H i → K i := \ _ h t → first (h t) in
    let r : (i : I) → K i → D i :=
      \ (w , _) → cocartesian-yoneda-base-composite B P inner-P (a w) (b w) c (\ t → u t w) in
    let g : (i : I) → H i → M i :=
      \ (w , _) → comp-in-total-cocartesian-yoneda B P inner-P (a w) (b w) c (\ t → u t w) (x w) (y w) z (f w) in
    let h : (i : I) → (j : H i) → q i (g i j) = r i (k i j) :=
      \ (w , _) j → projection-coherence-of-cocartesian-yoneda-square B P inner-P (a w) (b w) c
        (\ t → u t w) (x w) (y w) z (f w) j in
    is-equiv-gap-on-sections-from-pointwise-pullback funext I D M K H q r g k h
      (\ (w , _) → is-equiv-gap-of-cocartesian-yoneda-square-with-projection-coherence B P inner-P (a w) (b w) c
        (\ t → u t w) (x w) (y w) z (f w) (cocart w))
```
