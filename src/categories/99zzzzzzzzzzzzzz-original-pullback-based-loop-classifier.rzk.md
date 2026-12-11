# Based loops of the actual original pullback classifier

At each test object, the actual classifier of a pullback identifies
loops at the canonical zero arrow with loops at the actual normalized
zero cone. The comparison is pointed using the full zero-cone path
and retains the canonical zero absorption paths in each projection.
See Cnossen, Definitions 1.3.13 and 4.1.1 and Theorem 4.2.2, and HoTT
Book, §§2.2 and 2.7.

```rzk
#lang rzk-1

#def ap-constant-path
  ( X V : U)
  ( a b : X)
  ( c : V)
  ( p : a = b)
  : ap X V a b (\ _ → c) p = refl
  := ind-path X a (\ b' p' → ap X V a b' (\ _ → c) p' = refl) refl b p

#def source-projection-of-path-in-homotopy-fiber
  ( D W : U)
  ( F : D → W)
  ( b : W)
  ( u v : D)
  ( r : u = v)
  ( p : F u = b)
  ( q : F v = b)
  ( e : p = concat W (F u) (F v) b (ap D W u v F r) q)
  : let H := fib D W F b in
    ap H D (u , p) (v , q) (\ l → first l)
      (path-in-homotopy-fiber-from-source-path D W F b u v r p q e) = r
  :=
    let H := fib D W F b in
    let proj := \ (l : H) → first l in
    let Motive := \ (v' : D) (r' : u = v') →
      (q' : F v' = b) → (e' : p = concat W (F u) (F v') b (ap D W u v' F r') q') →
      ap H D (u , p) (v' , q') proj
        (path-in-homotopy-fiber-from-source-path D W F b u v' r' p q' e') = r' in
    let Base := \ (q' : F u = b) (e' : p = concat W (F u) (F u) b refl q') →
      let e0 := concat (F u = b) p (concat W (F u) (F u) b refl q') q' e'
        (left-unit-concat W (F u) b q') in
      let insert : (F u = b) → H := \ (l : F u = b) → (u , l) in
      let actual := ap H D (u , p) (u , q') proj (ap (F u = b) H p q' insert e0) in
      let step := ap (F u = b) D p q' (\ _ → u) e0 in
      concat (u = u) actual step refl
        (rev-ap-comp (F u = b) H D p q' insert proj e0)
        (ap-constant-path (F u = b) D p q' u e0) in
    ind-path D u Motive Base v r q e

#def top-projection-of-total-fiber-path-at-fixed-index
  ( S D W : U)
  ( target : S → W)
  ( post : D → W)
  ( v : S)
  ( a b : fib D W post (target v))
  ( p : a = b)
  : let F := \ (s : S) → fib D W post (target s) in
    let Cone := Σ (s : S) , F s in
    ap Cone D (v , a) (v , b) (\ c → first (second c))
      (eq-pair S F (v , a) (v , b) (refl , p)) =
    ap (F v) D a b (\ h → first h) p
  :=
    let F := \ (s : S) → fib D W post (target s) in
    let Cone := Σ (s : S) , F s in
    ind-path (F v) a
      (\ b' p' → ap Cone D (v , a) (v , b') (\ c → first (second c))
        (eq-pair S F (v , a) (v , b') (refl , p')) =
        ap (F v) D a b' (\ h → first h) p')
      refl b p

#section leg-projections-of-specified-pullback-path

#variables D S W : U
#variable post : D → W
#variable target : S → W
#variables u u' : D
#variable v : S
#variable p : u = u'
#variable start : post u = target v

#def top-projection-of-specified-pullback-path uses (D S W post target u u' v p start)
  ( v' : S)
  ( q : v = v')
  ( finish : post u' = target v')
  ( square : concat W (post u) (target v) (target v') start (ap S W v v' target q) =
    concat W (post u) (post u') (target v') (ap D W u u' post p) finish)
  : let Cone := Σ (a : S) , fib D W post (target a) in
    ap Cone D (v , (u , start)) (v' , (u' , finish)) (\ c → first (second c))
      (path-in-homotopy-pullback-from-leg-paths D S W post target u u' v v' p q start finish square) = p
  :=
    let F := \ (a : S) → fib D W post (target a) in
    let Cone := Σ (a : S) , F a in
    let proj := \ (c : Cone) → first (second c) in
    let Motive := \ (w : S) (r : v = w) → (j : post u' = target w) →
      (e : concat W (post u) (target v) (target w) start (ap S W v w target r) =
        concat W (post u) (post u') (target w) (ap D W u u' post p) j) →
      ap Cone D (v , (u , start)) (w , (u' , j)) proj
        (path-in-homotopy-pullback-from-leg-paths D S W post target u u' v w p r start j e) = p in
    let Base := \ (j : post u' = target v)
      (e : start = concat W (post u) (post u') (target v) (ap D W u u' post p) j) →
      let a0 : F v := (u , start) in
      let a1 : F v := (u' , j) in
      let q0 := path-in-homotopy-fiber-from-source-path D W post (target v) u u' p start j e in
      let q1 := concat (F v) a0 a0 a1 refl q0 in
      let view := \ (l : a0 = a1) →
        ap Cone D (v , a0) (v , a1) proj (eq-pair S F (v , a0) (v , a1) (refl , l)) in
      triple-concat (u = u') (view q1) (view q0)
        (ap (F v) D a0 a1 (\ c → first c) q0) p
        (ap (a0 = a1) (u = u') q1 q0 view (left-unit-concat (F v) a0 a1 q0))
        (top-projection-of-total-fiber-path-at-fixed-index S D W target post v a0 a1 q0)
        (source-projection-of-path-in-homotopy-fiber D W post (target v) u u' p start j e) in
    ind-path S v Motive Base v' q finish square

#def left-projection-of-specified-pullback-path uses (D S W post target u u' v p start)
  ( v' : S)
  ( q : v = v')
  ( finish : post u' = target v')
  ( square : concat W (post u) (target v) (target v') start (ap S W v v' target q) =
    concat W (post u) (post u') (target v') (ap D W u u' post p) finish)
  : let Cone := Σ (a : S) , fib D W post (target a) in
    ap Cone S (v , (u , start)) (v' , (u' , finish)) (\ c → first c)
      (path-in-homotopy-pullback-from-leg-paths D S W post target u u' v v' p q start finish square) = q
  :=
    let F := \ (a : S) → fib D W post (target a) in
    let transported := transport S F v v' q (u , start) in
    let new-path := concat W (post u) (target v) (target v') start (ap S W v v' target q) in
    let face := concat (F v') transported (u , new-path) (u' , finish)
      (transport-fiber-over-target-computation S D W target post v v' q u start)
      (path-in-homotopy-fiber-from-source-path D W post (target v') u u' p new-path finish square) in
    first-path-Σ-eq-pair S F (v , (u , start)) (v' , (u' , finish)) (q , face)

#end leg-projections-of-specified-pullback-path

#def equiv-conjugate-based-loop
  ( X : U)
  ( u v : X)
  ( p : u = v)
  : Equiv (v = v) (u = u)
  := equiv-comp (v = v) (v = u) (u = u)
    (equiv-postconcat X v v u (rev X u v p)) (equiv-preconcat X u v u p)

#def ap-conjugate-based-loop
  ( X Y : U)
  ( F : X → Y)
  ( u v : X)
  ( p : u = v)
  ( q : v = v)
  : ap X Y u u F (conjugate-loop-along-path X u v p q) =
    conjugate-loop-along-path Y (F u) (F v) (ap X Y u v F p) (ap X Y v v F q)
  :=
    ind-path X u
      (\ v' p' → (q' : v' = v') →
        ap X Y u u F (conjugate-loop-along-path X u v' p' q') =
        conjugate-loop-along-path Y (F u) (F v') (ap X Y u v' F p') (ap X Y v' v' F q'))
      (\ q' →
        let input := conjugate-loop-along-path X u u refl q' in
        let step := ap X Y u u F q' in
        let last := conjugate-loop-along-path Y (F u) (F u) refl step in
        concat (F u = F u) (ap X Y u u F input) step last
          (ap (u = u) (F u = F u) input q' (ap X Y u u F) (left-unit-concat X u u q'))
          (rev (F u = F u) last step (left-unit-concat Y (F u) (F u) step)))
      v p q

#def project-based-classifier-loop-with-mark
  ( X C D : U)
  ( F : X → C)
  ( proj : C → D)
  ( a : X)
  ( c : C)
  ( e : F a = c)
  ( m : proj (F a) = proj c)
  ( marked : ap C D (F a) c proj e = m)
  ( p : a = a)
  : ap C D c c proj (conjugate-loop-along-path C c (F a) (rev C (F a) c e) (ap X C a a F p)) =
    conjugate-loop-along-path D (proj c) (proj (F a)) (rev D (proj (F a)) (proj c) m)
      (ap X D a a (\ x → proj (F x)) p)
  :=
    let pole := proj (F a) in
    let base := proj c in
    let shift := ap C D c (F a) proj (rev C (F a) c e) in
    let projected := ap C D (F a) c proj e in
    let correct := rev D pole base m in
    let direct := ap X D a a (\ x → proj (F x)) p in
    let nested := ap C D (F a) (F a) proj (ap X C a a F p) in
    let eq-shift := concat (base = pole) shift (rev D pole base projected) correct
      (ap-rev C D (F a) c proj e)
      (ap (pole = base) (base = pole) projected m (rev D pole base) marked) in
    let conj := conjugate-loop-along-path D base pole in
    let initial := ap C D c c proj (conjugate-loop-along-path C c (F a) (rev C (F a) c e) (ap X C a a F p)) in
    triple-concat (base = base) initial (conj shift nested) (conj correct nested) (conj correct direct)
      (ap-conjugate-based-loop C D proj c (F a) (rev C (F a) c e) (ap X C a a F p))
      (ap (base = pole) (base = base) shift correct (\ q → conj q nested) eq-shift)
      (ap (pole = pole) (base = base) nested direct (conj correct) (rev-ap-comp X C D a a F proj p))

#section actual-original-pullback-loop-classifier

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p

#def normalized-zero-cone-of-original-pullback uses (extext A seg-A z zero-z y w v r s)
  ( t : A)
  : pullback-hom-cones A seg-A y w v r s t
  :=
    let zero := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let absorption := postcompose-zero-morphism extext A seg-A z zero-z t in
    (zero w , (zero y , zig-zag-concat (hom A t v) (R (zero y)) (zero v) (S (zero w))
      (absorption y v r) (absorption w v s)))

#def equiv-based-loops-of-original-pullback-classifier
  uses (extext A seg-A z zero-z x y w v f g r s p universal)
  ( t : A)
  : let at-zero := zero-morphism A seg-A z zero-z t x in
    let zero-cone := normalized-zero-cone-of-original-pullback t in
    Equiv (at-zero = at-zero) (zero-cone = zero-cone)
  :=
    let X := hom A t x in
    let C := pullback-hom-cones A seg-A y w v r s t in
    let at-zero := zero-morphism A seg-A z zero-z t x in
    let zero-cone := normalized-zero-cone-of-original-pullback t in
    let restrict := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let raw := restrict at-zero in
    let e := restrict-hom-to-pullback-cone-at-zero extext A seg-A z zero-z x y w v f g r s p t in
    equiv-comp (at-zero = at-zero) (raw = raw) (zero-cone = zero-cone)
      (equiv-ap-is-equiv X C restrict (universal t) at-zero at-zero)
      (equiv-conjugate-based-loop C zero-cone raw (rev C raw zero-cone e))

#def projections-of-original-pullback-based-loop-classifier
  uses (extext A seg-A z zero-z x y w v f g r s p universal)
  ( t : A)
  ( ell : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let C := pullback-hom-cones A seg-A y w v r s t in
    let zero := zero-morphism A seg-A z zero-z t in
    let zero-cone := normalized-zero-cone-of-original-pullback t in
    let restrict := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let raw := restrict (zero x) in
    let top := postcomp-is-segal A seg-A x y f t in
    let left := postcomp-is-segal A seg-A x w g t in
    let right := postcomp-is-segal A seg-A y v r t in
    let bottom := postcomp-is-segal A seg-A w v s t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let top-mark := absorb x y f in
    let left-mark := absorb x w g in
    let path := first (equiv-based-loops-of-original-pullback-classifier t) ell in
    product
      (ap C Y zero-cone zero-cone (\ d → first (second d)) path =
        conjugate-loop-along-path Y (zero y) (top (zero x)) (rev Y (top (zero x)) (zero y) top-mark)
          (ap X Y (zero x) (zero x) top ell))
      (ap C W zero-cone zero-cone (\ d → first d) path =
        conjugate-loop-along-path W (zero w) (left (zero x)) (rev W (left (zero x)) (zero w) left-mark)
          (ap X W (zero x) (zero x) left ell))
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let C := pullback-hom-cones A seg-A y w v r s t in
    let zero := zero-morphism A seg-A z zero-z t in
    let zero-cone := normalized-zero-cone-of-original-pullback t in
    let restrict := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let raw := restrict (zero x) in
    let top := postcomp-is-segal A seg-A x y f t in
    let left := postcomp-is-segal A seg-A x w g t in
    let right := postcomp-is-segal A seg-A y v r t in
    let bottom := postcomp-is-segal A seg-A w v s t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let top-mark := absorb x y f in
    let left-mark := absorb x w g in
    let path := first (equiv-based-loops-of-original-pullback-classifier t) ell in
    let e := restrict-hom-to-pullback-cone-at-zero extext A seg-A z zero-z x y w v f g r s p t in
    let raw-face := second (second raw) in
    let zero-face := second (second zero-cone) in
    let square := restrict-hom-to-pullback-cone-at-zero-commutes extext A seg-A z zero-z x y w v f g r s p t in
    let top-proj := top-projection-of-specified-pullback-path Y W V right bottom
      (top (zero x)) (zero y) (left (zero x)) top-mark raw-face (zero w) left-mark zero-face square in
    let left-proj := left-projection-of-specified-pullback-path Y W V right bottom
      (top (zero x)) (zero y) (left (zero x)) top-mark raw-face (zero w) left-mark zero-face square in
    ( project-based-classifier-loop-with-mark X C Y restrict (\ d → first (second d)) (zero x)
        zero-cone e top-mark top-proj ell
    , project-based-classifier-loop-with-mark X C W restrict (\ d → first d) (zero x)
        zero-cone e left-mark left-proj ell)

#end actual-original-pullback-loop-classifier
```
