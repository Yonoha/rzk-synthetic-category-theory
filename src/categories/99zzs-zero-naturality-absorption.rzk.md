# The zero naturality square and the two absorption paths

The pasting from the zero composition prism is computed by the two
zero absorption paths. A degenerate tetrahedron supplies the unit
triangle relation used to cancel the middle identity of the prism.
This gives the standard basepoint change for the loop map in Cnossen,
Definition 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def segal-associator-middle-identity-coherence
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x y z : A)
  ( f : hom A x y)
  ( g : hom A y z)
  : let W := hom A x z in
    let pre := comp-is-segal A seg-A x y z f in
    let post := postcomp-is-segal A seg-A y z g x in
    let f-id := comp-is-segal A seg-A x y y f (id-hom A y) in
    let id-g := comp-is-segal A seg-A y y z (id-hom A y) g in
    let base := pre g in
    concat W (post f-id) (pre id-g) base
      (associative-is-segal extext A seg-A x y y z f (id-hom A y) g)
      (ap (hom A y z) W id-g g pre (id-comp-is-segal A seg-A y z g)) =
    ap (hom A x y) W f-id f post (comp-id-is-segal A seg-A x y f)
  :=
    let W := hom A x z in
    let pre := comp-is-segal A seg-A x y z f in
    let post := postcomp-is-segal A seg-A y z g x in
    let f-id := comp-is-segal A seg-A x y y f (id-hom A y) in
    let id-g := comp-is-segal A seg-A y y z (id-hom A y) g in
    let base := pre g in
    let T : tetrahedra-on-spine A x y y z f (id-hom A y) g :=
      \ ((t , _) , r) → witness-comp-is-segal A seg-A x y z f g (t , r) in
    let R := ap (hom A x y) W f-id f post (comp-id-is-segal A seg-A x y f) in
    let L := ap (hom A y z) W id-g g pre (id-comp-is-segal A seg-A y z g) in
    let assoc := associative-is-segal extext A seg-A x y y z f (id-hom A y) g in
    let self := uniqueness-comp-is-segal A seg-A x y z f g base (witness-comp-is-segal A seg-A x y z f g) in
    let Goal := \ (p : base = base) →
      concat W (post f-id) (pre id-g) base assoc (concat W (pre id-g) base base L p) =
        concat W (post f-id) base base R p in
    transport (base = base) Goal self refl (uniqueness-comp-is-segal-chosen-is-refl A seg-A x y z f g)
      (tetrahedron-comparisons-agree-along-associator extext A seg-A x y y z f (id-hom A y) g T)

#def path-through-coherent-middle-identity
  ( W : U)
  ( x a b c y : W)
  ( p : x = a)
  ( right-unit : b = a)
  ( left-unit : c = a)
  ( q : a = y)
  ( assoc : b = c)
  ( h : concat W b c a assoc left-unit = right-unit)
  : triple-concat W x b c y (concat W x a b p (rev W b a right-unit)) assoc
      (concat W c a y left-unit q) = concat W x a y p q
  :=
    let Goal := \ (b' c' y' : W) (right' : b' = a) (left' : c' = a)
      (q' : a = y') (assoc' : b' = c') →
      triple-concat W x b' c' y' (concat W x a b' p (rev W b' a right')) assoc'
        (concat W c' a y' left' q') = concat W x a y' p q' in
    let at-right := \ (c' y' : W) (left' : c' = a) (q' : a = y') (assoc' : a = c')
      (h' : concat W a c' a assoc' left' = refl) →
      ind-path-end W a
        (\ c'' left'' → (assoc'' : a = c'') → (h'' : concat W a c'' a assoc'' left'' = refl) →
          Goal a c'' y' refl left'' q' assoc'')
        (\ assoc'' h'' → ind-path W a
          (\ y'' q'' → Goal a a y'' refl refl q'' assoc'')
          (ap (a = a) (x = a) assoc'' refl (concat W x a a p) h'') y' q') c' left' assoc' h' in
    ind-path-end W a
      (\ b' right' → (c' y' : W) → (left' : c' = a) → (q' : a = y') → (assoc' : b' = c') →
        (h' : concat W b' c' a assoc' left' = right') → Goal b' c' y' right' left' q' assoc')
      at-right b right-unit c y left-unit q assoc h

#def ap-of-path-in-contractible-type-composite
  ( D W : U)
  ( contraction : is-contr D)
  ( F : D → W)
  ( a b c : D)
  ( r : a = c)
  ( p : a = b)
  ( q : b = c)
  : ap D W a c F r = concat W (F a) (F b) (F c) (ap D W a b F p) (ap D W b c F q)
  :=
    let through-b := concat D a b c p q in
    concat (F a = F c) (ap D W a c F r) (ap D W a c F through-b)
      (concat W (F a) (F b) (F c) (ap D W a b F p) (ap D W b c F q))
      (ap (a = c) (F a = F c) r through-b (ap D W a c F)
        (all-paths-equal-is-contr D contraction a c r through-b))
      (ap-concat D W a b c F p q)

#def group-prism-pasting-with-reflexivity
  ( W : U)
  ( a b c d e f : W)
  ( l : a = b)
  ( p : b = c)
  ( q : c = d)
  ( r : d = e)
  ( s : e = f)
  : quintuple-concat W a a b c d f refl l p q (triple-concat W d e f f r s refl) =
      triple-concat W a b e f l (triple-concat W b c d e p q r) s
  :=
    ind-path W e
      (\ f' s' → quintuple-concat W a a b c d f' refl l p q
          (triple-concat W d e f' f' r s' refl) =
        triple-concat W a b e f' l (triple-concat W b c d e p q r) s')
      (left-unit-concat W a e (concat W a b e l (triple-concat W b c d e p q r))) f s

#section zero-naturality-absorption

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables F G : A → A
#variables x y : A
#variable k : hom A x y

#def zero-naturality-path-agrees-with-absorption uses (extext A seg-A z zero-z F G x y k)
  : let fx := F x in
    let fy := F y in
    let gx := G x in
    let gy := G y in
    let fk := ap-hom A A F x y k in
    let gk := ap-hom A A G x y k in
    let lhs := comp-is-segal A seg-A fx fy gy fk (zero-morphism A seg-A z zero-z fy gy) in
    let rhs := comp-is-segal A seg-A fx gx gy (zero-morphism A seg-A z zero-z fx gx) gk in
    let base := zero-morphism A seg-A z zero-z fx gy in
    naturality-nat-trans-is-segal A A seg-A F G
      (\ s obj → zero-morphism A seg-A z zero-z (F obj) (G obj) s) x y k =
      zig-zag-concat (hom A fx gy) lhs base rhs
        (precompose-zero-morphism extext A seg-A z zero-z fx fy gy fk)
        (postcompose-zero-morphism extext A seg-A z zero-z fx gx gy gk)
  :=
    let fx := F x in
    let fy := F y in
    let gx := G x in
    let gy := G y in
    let fk := ap-hom A A F x y k in
    let gk := ap-hom A A G x y k in
    let W := hom A fx gy in
    let D := hom A fx z in
    let E := hom A z gy in
    let terminal := second zero-z fx in
    let initial := first zero-z gy in
    let u := first terminal in
    let v := first initial in
    let u' := first (second zero-z fy) in
    let v' := first (first zero-z gx) in
    let h := comp-is-segal A seg-A fx fy z fk u' in
    let i := comp-is-segal A seg-A z gx gy v' gk in
    let uid := comp-is-segal A seg-A fx z z u (id-hom A z) in
    let idv := comp-is-segal A seg-A z z gy (id-hom A z) v in
    let post := postcomp-is-segal A seg-A z gy v fx in
    let pre := comp-is-segal A seg-A fx z gy u in
    let base := pre v in
    let left-mid := post h in
    let unit-left := post uid in
    let unit-right := pre idv in
    let right-mid := pre i in
    let lhs := comp-is-segal A seg-A fx fy gy fk (zero-morphism A seg-A z zero-z fy gy) in
    let rhs := comp-is-segal A seg-A fx gx gy (zero-morphism A seg-A z zero-z fx gx) gk in
    let a0 := rev-associative-is-segal extext A seg-A fx fy z gy fk u' v in
    let a1 := associative-is-segal extext A seg-A fx z z gy u (id-hom A z) v in
    let a2 := rev-associative-is-segal extext A seg-A fx z gx gy u v' gk in
    let terminal-path := all-elements-equal-is-contr D terminal h u in
    let initial-path := all-elements-equal-is-contr E initial i v in
    let term-unit := comp-id-is-segal A seg-A fx z u in
    let init-unit := id-comp-is-segal A seg-A z gy v in
    let q1 := all-elements-equal-is-contr D terminal h uid in
    let q2 := all-elements-equal-is-contr E initial idv i in
    let p1 := ap D W h uid post q1 in
    let p2 := ap E W idv i pre q2 in
    let p-term := ap D W h u post terminal-path in
    let p-init := ap E W i v pre initial-path in
    let right-unit := ap D W uid u post term-unit in
    let left-unit := ap E W idv v pre init-unit in
    let rev-init := ap E W v i pre (rev E i v initial-path) in
    let normalized-1 := concat W left-mid base unit-left p-term (rev W unit-left base right-unit) in
    let normalized-2 := concat W unit-right base right-mid left-unit rev-init in
    let compare-1 := concat (left-mid = unit-left) p1
      (concat W left-mid base unit-left p-term (ap D W u uid post (rev D uid u term-unit))) normalized-1
      (ap-of-path-in-contractible-type-composite D W terminal post h u uid q1 terminal-path (rev D uid u term-unit))
      (ap (base = unit-left) (left-mid = unit-left)
        (ap D W u uid post (rev D uid u term-unit)) (rev W unit-left base right-unit)
        (concat W left-mid base unit-left p-term) (ap-rev D W uid u post term-unit)) in
    let compare-2 := ap-of-path-in-contractible-type-composite E W initial pre idv v i q2
      init-unit (rev E i v initial-path) in
    let middle := triple-concat W left-mid unit-left unit-right right-mid p1 a1 p2 in
    let normalized-middle := triple-concat W left-mid unit-left unit-right right-mid normalized-1 a1 normalized-2 in
    let add-right := \ (l : left-mid = unit-left) → triple-concat W left-mid unit-left unit-right right-mid l a1 p2 in
    let add-left := triple-concat W left-mid unit-left unit-right right-mid normalized-1 a1 in
    let through-base := concat W left-mid base right-mid p-term rev-init in
    let aligned := zig-zag-concat W left-mid base right-mid p-term p-init in
    let factor-left := zero-morphism-factorization A seg-A z zero-z fx gy h v in
    let factor-right := zero-morphism-factorization A seg-A z zero-z fx gy u i in
    let factor-zig := zig-zag-concat W left-mid base right-mid factor-left factor-right in
    let self-v := all-elements-equal-is-contr E initial v v in
    let self-u := all-elements-equal-is-contr D terminal u u in
    let post-self := postcomp-is-segal A seg-A z gy i fx in
    let ap-self-v := ap E W v v pre self-v in
    let ap-self-u := ap D W u u post-self self-u in
    let left-reduce := ap (base = base) (left-mid = base) ap-self-v refl (concat W left-mid base base p-term)
      (ap (v = v) (base = base) self-v refl (ap E W v v pre)
        (all-paths-equal-is-contr E initial v v self-v refl)) in
    let right-reduce := concat (right-mid = base) factor-right
      (concat W right-mid right-mid base refl p-init) p-init
      (ap (right-mid = right-mid) (right-mid = base) ap-self-u refl (\ j → concat W right-mid right-mid base j p-init)
        (ap (u = u) (right-mid = right-mid) self-u refl (ap D W u u post-self)
          (all-paths-equal-is-contr D terminal u u self-u refl)))
      (left-unit-concat W right-mid base p-init) in
    let mid-compare := quintuple-concat (left-mid = right-mid) middle (add-right normalized-1)
      normalized-middle through-base aligned factor-zig
      (ap (left-mid = unit-left) (left-mid = right-mid) p1 normalized-1 add-right compare-1)
      (ap (unit-right = right-mid) (left-mid = right-mid) p2 normalized-2 add-left compare-2)
      (path-through-coherent-middle-identity W left-mid base unit-left unit-right right-mid p-term
        right-unit left-unit rev-init a1 (segal-associator-middle-identity-coherence extext A seg-A fx z gy u v))
      (ap (base = right-mid) (left-mid = right-mid) rev-init (rev W right-mid base p-init)
        (concat W left-mid base right-mid p-term) (ap-rev E W i v pre initial-path))
      (concat (left-mid = right-mid) aligned (zig-zag-concat W left-mid base right-mid factor-left p-init) factor-zig
        (ap (left-mid = base) (left-mid = right-mid) p-term factor-left
          (\ j → zig-zag-concat W left-mid base right-mid j p-init)
          (rev (left-mid = base) factor-left p-term left-reduce))
        (ap (right-mid = base) (left-mid = right-mid) p-init factor-right
          (zig-zag-concat W left-mid base right-mid factor-left)
          (rev (right-mid = base) factor-right p-init right-reduce))) in
    let actual := naturality-nat-trans-is-segal A A seg-A F G
      (\ s obj → zero-morphism A seg-A z zero-z (F obj) (G obj) s) x y k in
    let contracted := zero-naturality-path-from-contractions extext A seg-A z zero-z F G x y k in
    let wrap := \ (p : left-mid = right-mid) → triple-concat W lhs left-mid right-mid rhs a0 p a2 in
    let pre-zero := precompose-zero-morphism extext A seg-A z zero-z fx fy gy fk in
    let post-zero := postcompose-zero-morphism extext A seg-A z zero-z fx gx gy gk in
    let absorption := zig-zag-concat W lhs base rhs pre-zero post-zero in
    quadruple-concat (lhs = rhs) actual contracted (wrap middle) (wrap factor-zig) absorption
      (zero-naturality-path-agrees-with-contractions extext A seg-A z zero-z F G x y k)
      (group-prism-pasting-with-reflexivity W lhs left-mid unit-left unit-right right-mid rhs a0 p1 a1 p2 a2)
      (ap (left-mid = right-mid) (lhs = rhs) middle factor-zig wrap mid-compare)
      (rev (lhs = rhs) absorption (wrap factor-zig)
        (zig-zag-concat-with-input-comparisons W lhs left-mid base right-mid rhs a0 factor-left factor-right
          (associative-is-segal extext A seg-A fx z gx gy u v' gk)))

#end zero-naturality-absorption
```
