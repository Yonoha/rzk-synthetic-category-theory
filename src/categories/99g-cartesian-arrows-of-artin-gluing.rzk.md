# The second projection of Artin gluing

Over \(a:A\), the second projection of the gluing of \(p:A\to B\)
has fiber \(B/p(a)\). Its cocartesian arrows are obtained by
postcomposing with the image of a base arrow. The same relative
slice construction works for arbitrary base triangles. The criterion
for cartesian arrows is the one used by
[Sattler–Wärn, §4.1](https://arxiv.org/pdf/2603.28688#page=13).

```rzk
#lang rzk-1

#def artin-gluing-over-domain
  ( A B : U)
  ( p : A → B)
  : A → U
  := \ a → comma-over B B (identity B) (p a)

#def equiv-artin-gluing-total-over-domain
  ( A B : U)
  ( p : A → B)
  : Equiv (artin-gluing A B p) (total-type A (artin-gluing-over-domain A B p))
  :=
    let X := artin-gluing A B p in
    let Y := total-type A (artin-gluing-over-domain A B p) in
    let swap : X → Y := \ (b , (a , h)) → (a , (b , h)) in
    let unswap : Y → X := \ (a , (b , h)) → (b , (a , h)) in
    (swap , ((unswap , \ _ → refl) , (unswap , \ _ → refl)))

#def is-inner-artin-gluing-over-domain
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  : is-inner-family A (artin-gluing-over-domain A B p)
  :=
    let Q : B → U := comma-over B B (identity B) in
    let P : A → U := artin-gluing-over-domain A B p in
    let inner-Q := is-inner-family-relative-comma-over extext B B seg-B seg-B (identity B) in
    ((seg-A , is-segal-total-type-from-relative-inner-horn-filling A P seg-A
      (\ base boundary → relative-inner-horn-filling-from-segal-total-type B Q seg-B
        (is-segal-total-type-is-inner B Q inner-Q) (\ t → p (base t)) boundary))
    , \ a → second inner-Q (p a))


#def is-rezk-artin-gluing-over-domain
  ( extext : ExtExt)
  ( A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( p : A → B)
  : is-rezk (total-type A (artin-gluing-over-domain A B p))
  :=
    let P := artin-gluing-over-domain A B p in
    let seg-B := first rezk-B in
    let inner-P := is-inner-artin-gluing-over-domain extext A B (first rezk-A) seg-B p in
    is-rezk-total-type-from-segal extext A P rezk-A (is-segal-total-type-is-inner A P inner-P)
      (\ a →
        let Q : B → U := \ b → hom B b (p a) in
        is-rezk-total-type-from-segal extext B Q rezk-B (second inner-P a)
          (\ b → is-rezk-is-discrete extext (Q b) (is-discrete-hom-is-segal B seg-B b (p a))))

#def has-cocartesian-lifts-artin-gluing-over-domain
  ( extext : ExtExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( p : A → B)
  : has-cocartesian-lifts A (artin-gluing-over-domain A B p)
  :=
    \ a a' u x →
      let v := ap-hom A B p a a' u in
      let y := push-comma-over B B seg-B (identity B) (p a) (p a') v x in
      let f := push-comma-over-arrow B B seg-B (identity B) (p a) (p a') v x in
      (y , (f , \ a'' u' w T z h →
        push-comma-over-arrow-is-cocartesian extext B B seg-B seg-B (identity B) (p a) (p a') v x
          (p a'') (ap-hom A B p a' a'' u') (ap-hom A B p a a'' w)
          (ap-hom2 A B p a a' a'' u u' w T) z h))
```


## Testing against objects in the source fiber

For an inner family with cocartesian lifts, cartesianness of an edge
can be tested on factorizations whose first base edge is the identity
at its source. The proof starts by moving an arbitrary test object
to the source fiber by a cocartesian lift. A relative tetrahedron
then compares factorization before and after this lift.

```rzk
#def is-cartesian-arrow-from-source-fiber-tests
  ( extext : ExtExt)
  ( A : U)
  ( P : A → U)
  ( inner-P : is-inner-family A P)
  ( lifts : has-cocartesian-lifts A P)
  ( b c : A)
  ( v : hom A b c)
  ( y : P b)
  ( z : P c)
  ( g : dhom A b c v P y z)
  ( tests : (x' : P b) → (h' : dhom A b c v P x' z) →
      is-contr (Σ (f' : hom (P b) x' y) ,
        dhom2 A b b c (id-hom A b) v v (\ (t , s) → v s) P x' y z f' g h'))
  : is-cartesian-arrow A b c v P y z g
  :=
    \ a u w sigma x h →
      let (x' , (lift , cocart-lift)) := lifts a b u x in
      let I := id-hom A b in
      let base : Δ³ → A := \ ((t , s) , r) → sigma (t , r) in
      let base-012 : hom2 A a b b u I u := \ (t , s) → u t in
      let base-123 : hom2 A b b c I v v := \ (t , s) → v s in
      let source-test : U :=
        Σ (h' : dhom A b c v P x' z) , dhom2 A a b c u v w sigma P x x' z lift h' h in
      let middle-test : source-test → U := \ (h' , _) →
        Σ (f' : hom (P b) x' y) , dhom2 A b b c I v v base-123 P x' y z f' g h' in
      let left-test : (i : source-test) → middle-test i → U := \ i (f' , _) →
        Σ (f : dhom A a b u P x y) , dhom2 A a b b u I u base-012 P x x' y lift f' f in
      let left-horn : (i : source-test) → (j : middle-test i) → left-test i j → (q : Λ³₁) → P (base q) :=
        \ (_, T013) (_, T123) (_, T012) ((t , s) , r) →
          recOR (r ≡ 0₂ ↦ T012 (t , s), s ≡ r ↦ T013 (t , s), t ≡ 1₂ ↦ T123 (s , r)) in
      let fill : (i : source-test) → (j : middle-test i) → left-test i j → U :=
        \ i j k → (q : Δ³) → P (base q)[Λ³₁ q ↦ left-horn i j k q] in
      let full : U :=
        Σ (i : source-test) , Σ (j : middle-test i) , Σ (k : left-test i j) , fill i j k in
      let factors : U :=
        Σ (f : dhom A a b u P x y) , dhom2 A a b c u v w sigma P x y z f g h in
      let forget : full → factors :=
        \ (_ , (_ , ((f , _) , T))) → (f , \ (t , r) → T ((t , t) , r)) in
      let extend : factors → full := \ (f , T023) →
        let factor-f := cocart-lift b I u base-012 y f in
        let (f' , T012) := first factor-f in
        let (h' , T123) := first
          (is-contr-dependent-composites-over-triangle A P inner-P b b c I v v base-123 x' y z f' g) in
        let right-horn : (q : Λ³₂) → P (base q) := \ ((t , s) , r) →
          recOR (r ≡ 0₂ ↦ T012 (t , s), t ≡ s ↦ T023 (t , r), t ≡ 1₂ ↦ T123 (s , r)) in
        let T : (q : Δ³) → P (base q)[Λ³₂ q ↦ right-horn q] :=
          first (is-contr-fill-dependent-second-inner-horn extext A P inner-P base right-horn) in
        let i : source-test := (h' , \ (t , s) → T ((t , s) , s)) in
        let j : middle-test i := (f' , T123) in
        let k : left-test i j := (f , T012) in
        (i , (j , (k , \ q → T q))) in
      is-contr-is-retract-of-is-contr factors full (extend , (forget , \ _ → refl))
        (is-contr-sum-of-contractible-fibers source-test
          (\ i → Σ (j : middle-test i) , Σ (k : left-test i j) , fill i j k)
          (cocart-lift c v w sigma z h)
          (\ i → is-contr-sum-of-contractible-fibers (middle-test i)
            (\ j → Σ (k : left-test i j) , fill i j k)
            (tests x' (first i))
            (\ j → is-contr-sum-of-contractible-fibers (left-test i j) (fill i j)
              (is-contr-dependent-composites-over-triangle A P inner-P a b b u I u base-012 x x' y lift (first j))
              (\ k → is-contr-fill-dependent-first-inner-horn extext A P inner-P base (left-horn i j k)))))
```


## Mapping out of a fixed object

The sum of vertical arrows into \((b,h:b\to y)\), over all source
structure arrows \(m:d\to y\), projects equivalently to
\(\operatorname{Hom}_B(d,b)\). The inverse used here pastes the
composition triangle for \(h\) and the chosen arrow into \(b\).

```rzk
#def equiv-artin-gluing-vertical-arrows-to-bottom-arrows
  ( B : U)
  ( seg-B : is-segal B)
  ( d b y : B)
  ( h : hom B b y)
  : Equiv
      (Σ (m : hom B d y) , hom (comma-over B B (identity B) y) (d , m) (b , h))
      (hom B d b)
  :=
    let V := Σ (m : hom B d y) , hom (comma-over B B (identity B) y) (d , m) (b , h) in
    let H := hom B d b in
    let K := hom B d y in
    let J : H → U := \ j → Σ (n : K) , hom2 B d b y j h n in
    let T : K → U := \ n → Σ (m : K) , hom2 B d y y m (id-hom B y) n in
    let F : H → U := \ j → Σ (k : J j) , T (first k) in
    let unpack : V → total-type H F := \ (m , arrow) →
      let j : H := \ t → first (arrow t) in
      let n : K := \ t → second (arrow t) t in
      (j , ((n , \ (t , s) → second (arrow t) s) , (m , \ (t , s) → second (arrow s) t))) in
    let pack : total-type H F → V := \ (j , ((n , right) , (m , left))) →
      let S := hom2-pushout-to-square B d y b y m (id-hom B y) j h (n , (left , right)) in
      (m , \ t → (j t , \ r → S (t , r))) in
    equiv-comp V (total-type H F) H
      (unpack , ((pack , \ _ → refl) , (pack , \ _ → refl)))
      (equiv-projection-contractible-fibers H F
        (\ j → is-contr-sum-of-contractible-fibers (J j) (\ k → T (first k)) (seg-B d b y j h)
          (\ k → is-contr-factorization-through-target-identity B seg-B d y (first k))))

#def equiv-artin-gluing-bottom-arrows-to-vertical-arrows
  ( B : U)
  ( seg-B : is-segal B)
  ( d b y : B)
  ( h : hom B b y)
  : Equiv (hom B d b)
      (Σ (m : hom B d y) , hom (comma-over B B (identity B) y) (d , m) (b , h))
  :=
    let H := hom B d b in
    let V := Σ (m : hom B d y) , hom (comma-over B B (identity B) y) (d , m) (b , h) in
    let project := equiv-artin-gluing-vertical-arrows-to-bottom-arrows B seg-B d b y h in
    let lift : H → V := \ j →
      ( comp-is-segal B seg-B d b y j h
      , \ t → (j t , second (pull-comma-under-arrow B B seg-B (identity B) d b j (y , h) t))) in
    let project-equiv : is-equiv V H (first project) :=
      (first (second project) , (lift , \ _ → refl)) in
    (lift , is-equiv-section-is-equiv V H (first project) project-equiv)
```


## Source-fiber composition

The dependent composition over the degenerate triangle sends a
vertical arrow to an arrow over the specified base edge. Its fibers
are the factorization types used in the source-fiber test.

```rzk
#def postcomposition-from-source-fiber
  ( A : U)
  ( P : A → U)
  ( inner-P : is-inner-family A P)
  ( b c : A)
  ( v : hom A b c)
  ( x y : P b)
  ( z : P c)
  ( g : dhom A b c v P y z)
  : hom (P b) x y → dhom A b c v P x z
  :=
    \ f → first (first
      (is-contr-dependent-composites-over-triangle A P inner-P b b c (id-hom A b) v v
        (\ (t , s) → v s) x y z f g))

#def equiv-source-fiber-composition-fiber-to-factorizations
  ( A : U)
  ( P : A → U)
  ( inner-P : is-inner-family A P)
  ( b c : A)
  ( v : hom A b c)
  ( x y : P b)
  ( z : P c)
  ( g : dhom A b c v P y z)
  ( h : dhom A b c v P x z)
  : Equiv
      (fib (hom (P b) x y) (dhom A b c v P x z)
        (postcomposition-from-source-fiber A P inner-P b c v x y z g) h)
      (Σ (f : hom (P b) x y) , dhom2 A b b c (id-hom A b) v v (\ (t , s) → v s) P x y z f g h)
  :=
    let D := dhom A b c v P x z in
    let V := hom (P b) x y in
    let C := postcomposition-from-source-fiber A P inner-P b c v x y z g in
    let T : V → D → U := \ f k → dhom2 A b b c (id-hom A b) v v (\ (t , s) → v s) P x y z f g k in
    total-equiv-family-of-equiv V (\ f → C f = h) (\ f → T f h)
      (\ f →
        let contr := is-contr-dependent-composites-over-triangle A P inner-P b b c (id-hom A b)
          v v (\ (t , s) → v s) x y z f g in
        let from-path : (k : D) → (C f = k) → T f k :=
          \ k path → transport D (T f) (C f) k path (second (first contr)) in
        (from-path h , are-equiv-from-paths-is-contr-total D (C f) (T f) from-path contr h))

#def is-cartesian-arrow-iff-source-fiber-postcomposition-is-equiv
  ( extext : ExtExt)
  ( A : U)
  ( P : A → U)
  ( inner-P : is-inner-family A P)
  ( lifts : has-cocartesian-lifts A P)
  ( b c : A)
  ( v : hom A b c)
  ( y : P b)
  ( z : P c)
  ( g : dhom A b c v P y z)
  : iff
      (is-cartesian-arrow A b c v P y z g)
      ((x : P b) → is-equiv (hom (P b) x y) (dhom A b c v P x z)
        (postcomposition-from-source-fiber A P inner-P b c v x y z g))
  :=
    let from : P b → U := \ x → hom (P b) x y in
    let to : P b → U := \ x → dhom A b c v P x z in
    let C : (x : P b) → from x → to x := \ x → postcomposition-from-source-fiber A P inner-P b c v x y z g in
    let F : (x : P b) → to x → U :=
      \ x h → Σ (f : from x) , dhom2 A b b c (id-hom A b) v v (\ (t , s) → v s) P x y z f g h in
    let compare := equiv-source-fiber-composition-fiber-to-factorizations A P inner-P b c v in
    ( \ cart x → is-equiv-is-contr-map (from x) (to x) (C x)
        (\ h → is-contr-equiv-is-contr' (fib (from x) (to x) (C x) h) (F x h)
          (compare x y z g h) (cart b (id-hom A b) v (\ (t , s) → v s) x h))
    , \ equiv → is-cartesian-arrow-from-source-fiber-tests extext A P inner-P lifts b c v y z g
        (\ x h → is-contr-equiv-is-contr (fib (from x) (to x) (C x) h) (F x h)
          (compare x y z g h) (is-contr-map-is-equiv (from x) (to x) (C x) (equiv x) h)))
```


## Pullback comparison

For a fixed test object \(d:B\), mapping \(d\) into the defining
square gives a cospan of Hom types. A cone is a pair of arrows
from \(d\) with an equality of composites. The gap map is made by
pasting a vertical arrow with the given square. This specifies its
commutativity witness as well as its two legs.

```rzk
#section artin-gluing-pullback-comparison

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable p : A → B
#variables a a' : A
#variable v : hom A a a'
#variable y : artin-gluing-over-domain A B p a
#variable z : artin-gluing-over-domain A B p a'
#variable g : dhom A a a' v (artin-gluing-over-domain A B p) y z

#def artin-gluing-cones
  uses (A B seg-B p a a' v z)
  ( d : B)
  : U
  :=
    Σ (m : hom B d (p a)) , Σ (j : hom B d (first z)) ,
      comp-is-segal B seg-B d (p a) (p a') m (ap-hom A B p a a' v) =
      comp-is-segal B seg-B d (first z) (p a') j (second z)

#def equiv-artin-gluing-arrows-over-base-to-cones
  uses (A B seg-B p a a' v z)
  ( d : B)
  : Equiv
      (Σ (m : hom B d (p a)) , dhom A a a' v (artin-gluing-over-domain A B p) (d , m) z)
      (artin-gluing-cones d)
  :=
    let P := artin-gluing-over-domain A B p in
    let M := hom B d (p a) in
    let J := hom B d (first z) in
    let w := ap-hom A B p a a' v in
    let D : M → U := \ m → dhom A a a' v P (d , m) z in
    let S : M → J → U := \ m j → arrow-square-with-boundary B d (first z) (p a) (p a') j w m (second z) in
    let E : M → J → U := \ m j →
      comp-is-segal B seg-B d (p a) (p a') m w =
      comp-is-segal B seg-B d (first z) (p a') j (second z) in
    total-equiv-family-of-equiv M D (\ m → total-type J (E m))
      (\ m →
        let unpack : D m → total-type J (S m) :=
          \ k → ((\ t → first (k t)) , (\ (t , r) → second (k t) r)) in
        let pack : total-type J (S m) → D m :=
          \ (j , sq) t → (j t , \ r → sq (t , r)) in
        equiv-comp (D m) (total-type J (S m)) (total-type J (E m))
          (unpack , ((pack , \ _ → refl) , (pack , \ _ → refl)))
          (total-equiv-family-of-equiv J (S m) (E m)
            (\ j → equiv-arrow-square-equality-of-composites B seg-B d (first z) (p a) (p a')
              j w m (second z))))

#def artin-gluing-square-gap
  uses (extext A B seg-A seg-B p a a' v y z g)
  ( d : B)
  : hom B d (first y) → artin-gluing-cones d
  :=
    let P := artin-gluing-over-domain A B p in
    let inner-P := is-inner-artin-gluing-over-domain extext A B seg-A seg-B p in
    \ j →
      let (m , f) := first (equiv-artin-gluing-bottom-arrows-to-vertical-arrows B seg-B d (first y) (p a) (second y)) j in
      let x : P a := (d , m) in
      let h := postcomposition-from-source-fiber A P inner-P a a' v x y z g f in
      first (equiv-artin-gluing-arrows-over-base-to-cones d) (m , h)

#def artin-gluing-square-gap-first-leg
  uses (extext A B seg-A seg-B p a a' v y z g)
  ( d : B)
  ( j : hom B d (first y))
  : first (artin-gluing-square-gap d j) =
    comp-is-segal B seg-B d (first y) (p a) j (second y)
  := refl

#def artin-gluing-square-gap-second-leg
  uses (extext A B seg-A seg-B p a a' v y z g)
  ( d : B)
  ( j : hom B d (first y))
  : comp-is-segal B seg-B d (first y) (first z) j (\ t → first (g t)) =
    first (second (artin-gluing-square-gap d j))
  :=
    let P := artin-gluing-over-domain A B p in
    let inner-P := is-inner-artin-gluing-over-domain extext A B seg-A seg-B p in
    let (m , f) := first (equiv-artin-gluing-bottom-arrows-to-vertical-arrows B seg-B d (first y) (p a) (second y)) j in
    let (h , T) := first (is-contr-dependent-composites-over-triangle A P inner-P a a a'
      (id-hom A a) v v (\ (t , s) → v s) (d , m) y z f g) in
    uniqueness-comp-is-segal B seg-B d (first y) (first z) j (\ t → first (g t))
      (\ t → first (h t)) (\ ts → first (T ts))

#def is-cartesian-artin-gluing-iff-square-gap-is-equiv
  uses (extext A B seg-A seg-B p a a' v y z g)
  : iff
      (is-cartesian-arrow A a a' v (artin-gluing-over-domain A B p) y z g)
      ((d : B) → is-equiv (hom B d (first y)) (artin-gluing-cones d) (artin-gluing-square-gap d))
  :=
    let P := artin-gluing-over-domain A B p in
    let inner-P := is-inner-artin-gluing-over-domain extext A B seg-A seg-B p in
    let lifts := has-cocartesian-lifts-artin-gluing-over-domain extext A B seg-B p in
    let test := is-cartesian-arrow-iff-source-fiber-postcomposition-is-equiv
      extext A P inner-P lifts a a' v y z g in
    let tests-at-d : (d : B) → iff
        ((m : hom B d (p a)) → is-equiv (hom (P a) (d , m) y) (dhom A a a' v P (d , m) z)
          (postcomposition-from-source-fiber A P inner-P a a' v (d , m) y z g))
        (is-equiv (hom B d (first y)) (artin-gluing-cones d) (artin-gluing-square-gap d)) :=
      \ d →
        let M := hom B d (p a) in
        let V : M → U := \ m → hom (P a) (d , m) y in
        let D : M → U := \ m → dhom A a a' v P (d , m) z in
        let F : (m : M) → V m → D m :=
          \ m → postcomposition-from-source-fiber A P inner-P a a' v (d , m) y z g in
        let from := equiv-artin-gluing-bottom-arrows-to-vertical-arrows B seg-B d (first y) (p a) (second y) in
        let to := equiv-artin-gluing-arrows-over-base-to-cones d in
        let H := hom B d (first y) in
        let C := artin-gluing-cones d in
        let vf := total-type M V in
        let df := total-type M D in
        let total := total-map M V D F in
        let middle-and-left := comp H vf df total (first from) in
        ( \ fiberwise →
            is-equiv-comp H df C middle-and-left
              (is-equiv-comp H vf df (first from) (second from) total
                (is-equiv-total-is-equiv-fiberwise M V D F fiberwise))
              (first to) (second to)
        , \ gap-is-equiv →
            is-equiv-fiberwise-is-equiv-total M V D F
              (is-equiv-left-factor H vf df (first from) (second from) total
                (is-equiv-right-factor H df C middle-and-left (first to) (second to) gap-is-equiv))) in
    ( \ cart d → first (tests-at-d d) (\ m → first test cart (d , m))
    , \ gap → second test (\ (d , m) → second (tests-at-d d) (gap d) m))


#def artin-gluing-square-homotopy-on-homs
  uses (extext A B seg-A seg-B p a a' v y z g)
  ( d : B)
  ( j : hom B d (first y))
  : comp-is-segal B seg-B d (p a) (p a')
      (comp-is-segal B seg-B d (first y) (p a) j (second y)) (ap-hom A B p a a' v) =
    comp-is-segal B seg-B d (first z) (p a')
      (comp-is-segal B seg-B d (first y) (first z) j (\ t → first (g t))) (second z)
  :=
    let K := hom B d (first z) in
    let m := comp-is-segal B seg-B d (first y) (p a) j (second y) in
    let l : K := first (second (artin-gluing-square-gap d j)) in
    let k : K := comp-is-segal B seg-B d (first y) (first z) j (\ t → first (g t)) in
    let P : K → U := \ n → comp-is-segal B seg-B d (p a) (p a') m (ap-hom A B p a a' v) =
      comp-is-segal B seg-B d (first z) (p a') n (second z) in
    transport-rev K P k l (artin-gluing-square-gap-second-leg d j)
      (second (second (artin-gluing-square-gap d j)))

#def is-cartesian-artin-gluing-iff-representable-pullback
  uses (extext A B seg-A seg-B p a a' v y z g)
  : iff
      (is-cartesian-arrow A a a' v (artin-gluing-over-domain A B p) y z g)
      ((d : B) →
        let H := hom B d (first y) in
        let M := hom B d (p a) in
        let K := hom B d (first z) in
        let D := hom B d (p a') in
        let q := postcomp-is-segal B seg-B (p a) (p a') (ap-hom A B p a a' v) d in
        let r := postcomp-is-segal B seg-B (first z) (p a') (second z) d in
        let b := postcomp-is-segal B seg-B (first y) (p a) (second y) d in
        let k := postcomp-is-segal B seg-B (first y) (first z) (\ t → first (g t)) d in
        is-equiv H (relative-product D M q K r)
          (gap-map-comm-square D M q K r H b k (artin-gluing-square-homotopy-on-homs d)))
  :=
    let comparisons : (d : B) →
      let H := hom B d (first y) in
      let M := hom B d (p a) in
      let K := hom B d (first z) in
      let D := hom B d (p a') in
      let q := postcomp-is-segal B seg-B (p a) (p a') (ap-hom A B p a a' v) d in
      let r := postcomp-is-segal B seg-B (first z) (p a') (second z) d in
      let b := postcomp-is-segal B seg-B (first y) (p a) (second y) d in
      let k := postcomp-is-segal B seg-B (first y) (first z) (\ t → first (g t)) d in
      iff (is-equiv H (artin-gluing-cones d) (artin-gluing-square-gap d))
        (is-equiv H (relative-product D M q K r)
          (gap-map-comm-square D M q K r H b k (artin-gluing-square-homotopy-on-homs d))) :=
      \ d →
        let H := hom B d (first y) in
        let M := hom B d (p a) in
        let K := hom B d (first z) in
        let D := hom B d (p a') in
        let q := postcomp-is-segal B seg-B (p a) (p a') (ap-hom A B p a a' v) d in
        let r := postcomp-is-segal B seg-B (first z) (p a') (second z) d in
        let b := postcomp-is-segal B seg-B (first y) (p a) (second y) d in
        let k := postcomp-is-segal B seg-B (first y) (first z) (\ t → first (g t)) d in
        let R := relative-product D M q K r in
        let source := artin-gluing-cones d in
        let assoc := associative-Σ M (\ _ → K) (\ m n → q m = r n) in
        let chosen := gap-map-comm-square D M q K r H b k (artin-gluing-square-homotopy-on-homs d) in
        let pasted := comp H source R (first assoc) (artin-gluing-square-gap d) in
        let compare : (j : H) → chosen j = pasted j :=
          \ j →
            let P : K → U := \ n → q (b j) = r n in
            let lift : (n : K) → P n → R := \ n e → ((b j , n) , e) in
            let l := first (second (artin-gluing-square-gap d j)) in
            ind-path K (k j)
              (\ n path → (e : P n) → lift (k j) (transport-rev K P (k j) n path e) = lift n e)
              (\ _ → refl) l (artin-gluing-square-gap-second-leg d j)
              (second (second (artin-gluing-square-gap d j))) in
        ( \ equiv → is-equiv-homotopy H R chosen pasted compare
            (is-equiv-comp H source R (artin-gluing-square-gap d) equiv (first assoc) (second assoc))
        , \ equiv → is-equiv-right-factor H source R (artin-gluing-square-gap d) (first assoc) (second assoc)
            (is-equiv-rev-homotopy H R chosen pasted compare equiv)) in
    ( \ cart d → first (comparisons d) (first is-cartesian-artin-gluing-iff-square-gap-is-equiv cart d)
    , \ gap-is-equiv → second is-cartesian-artin-gluing-iff-square-gap-is-equiv
        (\ d → second (comparisons d) (gap-is-equiv d)))

#end artin-gluing-pullback-comparison
```
