# Artin gluing and adjunctions

The objects of the Artin gluing of a map \(p:A\to B\) are triples
\((b,a,h:b\to p(a))\). A map between triples is a pair of arrows in
\(B\) and \(A\) with a commuting square in \(B\). The two triangular
faces of the square give an equality of composites when \(B\) is Segal.

```rzk
#lang rzk-1

#def artin-gluing
  ( A B : U)
  ( p : A → B)
  : U
  := Σ (b : B) , Σ (a : A) , hom B b (p a)

#def artin-gluing-square-homs
  ( A B : U)
  ( p : A → B)
  ( (b , (a , h)) (b' , (a' , h')) : artin-gluing A B p)
  : U
  :=
    Σ (j : hom B b b') , Σ (k : hom A a a') ,
      arrow-square-with-boundary B b b' (p a) (p a') j (ap-hom A B p a a' k) h h'

#def equiv-artin-gluing-square-homs
  ( A B : U)
  ( p : A → B)
  ( x y : artin-gluing A B p)
  : Equiv (hom (artin-gluing A B p) x y) (artin-gluing-square-homs A B p x y)
  :=
    let unpack : hom (artin-gluing A B p) x y → artin-gluing-square-homs A B p x y :=
      \ w → ((\ t → first (w t)) , ((\ t → first (second (w t))) , (\ (t , r) → second (second (w t)) r))) in
    let pack : artin-gluing-square-homs A B p x y → hom (artin-gluing A B p) x y :=
      \ (j , (k , sq)) t → (j t , (k t , \ r → sq (t , r))) in
    (unpack , ((pack , \ _ → refl) , (pack , \ _ → refl)))

#def equiv-arrow-square-equality-of-composites
  ( B : U)
  ( seg-B : is-segal B)
  ( a b c d : B)
  ( j : hom B a b)
  ( w : hom B c d)
  ( f : hom B a c)
  ( h : hom B b d)
  : Equiv
      (arrow-square-with-boundary B a b c d j w f h)
      (comp-is-segal B seg-B a c d f w = comp-is-segal B seg-B a b d j h)
  :=
    let D := hom B a d in
    let L : D → U := \ k → hom2 B a c d f w k in
    let R : D → U := \ k → hom2 B a b d j h k in
    let l := comp-is-segal B seg-B a c d f w in
    let r := comp-is-segal B seg-B a b d j h in
    let square := arrow-square-with-boundary B a b c d j w f h in
    let triangles := Σ (k : D) , Σ (_ : L k) , R k in
    let first-triangle := Σ (k : D) , L k in
    let second-face : first-triangle → U := \ y → R (first y) in
    let left := equiv-comp square triangles (total-type first-triangle second-face)
      (equiv-square-hom2-pushout B a c b d f w j h)
      (associative-Σ D L (\ k _ → R k)) in
    let reduce := equiv-comp square (total-type first-triangle second-face) (R l) left
      (equiv-center-fiber-total-type-is-contr-base first-triangle (seg-B a c d f w) second-face) in
    let from-paths := second (first (fundamental-theorem-of-identity-types D R) (seg-B a b d j h)) l in
    equiv-comp square (R l) (l = r) reduce
      (equiv-comp (R l) (r = l) (l = r)
        (inv-equiv (r = l) (R l) from-paths)
        (equiv-rev D r l))

#def artin-gluing-composites
  ( A B : U)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( (b , (a , h)) (b' , (a' , h')) : artin-gluing A B p)
  : U
  :=
    Σ (j : hom B b b') , Σ (k : hom A a a') ,
      comp-is-segal B seg-B b (p a) (p a') h (ap-hom A B p a a' k) =
      comp-is-segal B seg-B b b' (p a') j h'

#def equiv-hom-artin-gluing
  ( A B : U)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( (b , (a , h)) (b' , (a' , h')) : artin-gluing A B p)
  : Equiv
      (hom (artin-gluing A B p) (b , (a , h)) (b' , (a' , h')))
      (artin-gluing-composites A B seg-B p (b , (a , h)) (b' , (a' , h')))
  :=
    let x : artin-gluing A B p := (b , (a , h)) in
    let y : artin-gluing A B p := (b' , (a' , h')) in
    equiv-comp
      (hom (artin-gluing A B p) x y)
      (artin-gluing-square-homs A B p x y)
      (artin-gluing-composites A B seg-B p x y)
      (equiv-artin-gluing-square-homs A B p x y)
      (total-equiv-family-of-equiv
        (hom B b b')
        (\ j → Σ (k : hom A a a') ,
          arrow-square-with-boundary B b b' (p a) (p a') j (ap-hom A B p a a' k) h h')
        (\ j → Σ (k : hom A a a') ,
          comp-is-segal B seg-B b (p a) (p a') h (ap-hom A B p a a' k) =
          comp-is-segal B seg-B b b' (p a') j h')
        (\ j → total-equiv-family-of-equiv
          (hom A a a')
          (\ k → arrow-square-with-boundary B b b' (p a) (p a') j (ap-hom A B p a a' k) h h')
          (\ k → comp-is-segal B seg-B b (p a) (p a') h (ap-hom A B p a a' k) =
            comp-is-segal B seg-B b b' (p a') j h')
          (\ k → equiv-arrow-square-equality-of-composites B seg-B b b' (p a) (p a')
            j (ap-hom A B p a a' k) h h')))
```


The adjunction construction is the Hom-type comparison in
[Sattler–Wärn, Lemma 4.3](https://arxiv.org/pdf/2603.28688#page=13).
Suppose \(q u\to v p\) is a pointwise isomorphism and \(f\dashv u\),
\(g\dashv v\). The right map of gluings sends a structure arrow \(h\)
to \(v(h)\) followed by the inverse of the comparison. The left map
transposes the composite of the structure arrow, the image of the
unit for \(f\dashv u\), and the comparison.

```rzk
#section artin-gluing-adjunction

#variable extext : ExtExt
#variables A B C D : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable seg-C : is-segal C
#variable seg-D : is-segal D
#variable p : A → B
#variable q : C → D
#variable u : A → C
#variable v : B → D
#variable f : C → A
#variable g : D → B
#variable adj-f : is-transposing-adj C A f u
#variable adj-g : is-transposing-adj D B g v
#variable comparison : hom (A → D) (\ a → q (u a)) (\ a → v (p a))
#variable iso-comparison : (a : A) → is-iso-arrow D seg-D (q (u a)) (v (p a)) (\ t → comparison t a)

#def artin-gluing-comparison-is-equiv
  uses (extext A B C D seg-D p q u v comparison iso-comparison)
  ( a : A)
  ( d : D)
  : Equiv (hom D d (q (u a))) (hom D d (v (p a)))
  :=
    let k : hom D (q (u a)) (v (p a)) := \ t → comparison t a in
    let ((r , hr) , (s , hs)) := iso-comparison a in
    (postcomp-is-segal D seg-D (q (u a)) (v (p a)) k d ,
      is-equiv-postcomp-is-iso extext D seg-D (q (u a)) (v (p a)) k r hr s hs d)

#def right-map-artin-gluing
  uses (extext A B C D seg-D p q u v comparison iso-comparison)
  : artin-gluing A B p → artin-gluing C D q
  :=
    \ (b , (a , h)) →
      (v b , (u a , first (inv-equiv (hom D (v b) (q (u a))) (hom D (v b) (v (p a)))
        (artin-gluing-comparison-is-equiv a (v b))) (ap-hom B D v b (p a) h)))

#def left-map-artin-gluing
  uses (A B C D seg-D p q u v f g adj-f adj-g comparison)
  : artin-gluing C D q → artin-gluing A B p
  :=
    \ (d , (c , k)) →
      let unit-f := transposing-unit-component C A f u adj-f c in
      let q-unit := ap-hom C D q c (u (f c)) unit-f in
      let h := comp-is-segal D seg-D d (q (u (f c))) (v (p (f c)))
        (comp-is-segal D seg-D d (q c) (q (u (f c))) k q-unit)
        (\ t → comparison t (f c)) in
      (g d , (f c , first (inv-equiv (hom B (g d) (p (f c))) (hom D d (v (p (f c))))
        (adj-g d (p (f c)))) h))

#def transpose-artin-gluing-composite-on-base
  uses (extext A B C D seg-B seg-D p q u v g adj-g comparison iso-comparison)
  ( (b , (a , h)) : artin-gluing A B p)
  ( d : D)
  ( j : hom B (g d) b)
  : first (adj-g d (p a)) (comp-is-segal B seg-B (g d) b (p a) j h) =
    comp-is-segal D seg-D d (q (u a)) (v (p a))
      (comp-is-segal D seg-D d (v b) (q (u a)) (first (adj-g d b) j)
        (second (second (right-map-artin-gluing (b , (a , h))))))
      (\ t → comparison t a)
  :=
    let j' := first (adj-g d b) j in
    let h' := second (second (right-map-artin-gluing (b , (a , h)))) in
    let w : hom D (q (u a)) (v (p a)) := \ t → comparison t a in
    let I := hom D (v b) (v (p a)) in
    let J := hom D d (v (p a)) in
    let v-h := ap-hom B D v b (p a) h in
    let hw := comp-is-segal D seg-D (v b) (q (u a)) (v (p a)) h' w in
    let compat := inv-equiv-cancel' (hom D (v b) (q (u a))) I
      (artin-gluing-comparison-is-equiv a (v b)) v-h in
    let first-leg : comp-is-segal D seg-D d (v b) (v (p a)) j' v-h =
      first (adj-g d (p a)) (comp-is-segal B seg-B (g d) b (p a) j h) :=
        transposing-adj-postcompose D B seg-D seg-B g v adj-g d b (p a) j h in
    let second-leg : comp-is-segal D seg-D d (v b) (v (p a)) j' hw =
      comp-is-segal D seg-D d (v b) (v (p a)) j' v-h :=
        ap I J hw v-h (\ arrow → comp-is-segal D seg-D d (v b) (v (p a)) j' arrow) compat in
    let last-leg := associative-is-segal extext D seg-D d (v b) (q (u a)) (v (p a)) j' h' w in
    let result := comp-is-segal D seg-D d (q (u a)) (v (p a))
      (comp-is-segal D seg-D d (v b) (q (u a)) j' h') w in
    let transposed := first (adj-g d (p a)) (comp-is-segal B seg-B (g d) b (p a) j h) in
    rev J result transposed
      (triple-concat J result
        (comp-is-segal D seg-D d (v b) (v (p a)) j' hw)
        (comp-is-segal D seg-D d (v b) (v (p a)) j' v-h)
        transposed last-leg second-leg first-leg)


#def transpose-artin-gluing-composite-on-domain
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison)
  ( y : artin-gluing C D q)
  ( a : A)
  ( j : hom A (f (first (second y))) a)
  : let d := first y in
    let c := first (second y) in
    let k := second (second y) in
    first (adj-g d (p a))
      (comp-is-segal B seg-B (g d) (p (f c)) (p a)
        (second (second (left-map-artin-gluing y))) (ap-hom A B p (f c) a j)) =
    comp-is-segal D seg-D d (q (u a)) (v (p a))
      (comp-is-segal D seg-D d (q c) (q (u a)) k
        (ap-hom C D q c (u a) (first (adj-f c a) j)))
      (\ t → comparison t a)
  :=
    let d := first y in
    let c := first (second y) in
    let k := second (second y) in
    let unit-f := transposing-unit-component C A f u adj-f c in
    let q-unit := ap-hom C D q c (u (f c)) unit-f in
    let q-j := ap-hom A D (\ x → q (u x)) (f c) a j in
    let v-j := ap-hom A D (\ x → v (p x)) (f c) a j in
    let w-c : hom D (q (u (f c))) (v (p (f c))) := \ t → comparison t (f c) in
    let w-a : hom D (q (u a)) (v (p a)) := \ t → comparison t a in
    let left-arrow := second (second (left-map-artin-gluing y)) in
    let k-unit := comp-is-segal D seg-D d (q c) (q (u (f c))) k q-unit in
    let before-transpose := comp-is-segal D seg-D d (q (u (f c))) (v (p (f c))) k-unit w-c in
    let actual := first (adj-g d (p (f c))) left-arrow in
    let transposed := first (adj-g d (p a))
      (comp-is-segal B seg-B (g d) (p (f c)) (p a) left-arrow (ap-hom A B p (f c) a j)) in
    let start := comp-is-segal D seg-D d (v (p (f c))) (v (p a)) actual v-j in
    let after-cancel := comp-is-segal D seg-D d (v (p (f c))) (v (p a)) before-transpose v-j in
    let before-naturality := comp-is-segal D seg-D d (q (u (f c))) (v (p a)) k-unit
      (comp-is-segal D seg-D (q (u (f c))) (v (p (f c))) (v (p a)) w-c v-j) in
    let after-naturality := comp-is-segal D seg-D d (q (u (f c))) (v (p a)) k-unit
      (comp-is-segal D seg-D (q (u (f c))) (q (u a)) (v (p a)) q-j w-a) in
    let post := postcomp-is-segal D seg-D (q (u a)) (v (p a)) w-a d in
    let before-functor := comp-is-segal D seg-D d (q (u (f c))) (q (u a)) k-unit q-j in
    let q-composite := comp-is-segal D seg-D (q c) (q (u (f c))) (q (u a)) q-unit q-j in
    let after-assoc := comp-is-segal D seg-D d (q c) (q (u a)) k q-composite in
    let apply-q := ap-hom C D q c (u a) in
    let composite := comp-is-segal C seg-C c (u (f c)) (u a) unit-f (ap-hom A C u (f c) a j) in
    let result := comp-is-segal D seg-D d (q c) (q (u a)) k (apply-q (first (adj-f c a) j)) in
    let X := hom D d (v (p a)) in
    let Y := hom D d (q (u a)) in
    let begin : transposed = before-naturality :=
      triple-concat X transposed start after-cancel before-naturality
        (rev X start transposed
          (transposing-adj-postcompose D B seg-D seg-B g v adj-g d (p (f c)) (p a)
            left-arrow (ap-hom A B p (f c) a j)))
        (ap (hom D d (v (p (f c)))) X actual before-transpose
          (\ arrow → comp-is-segal D seg-D d (v (p (f c))) (v (p a)) arrow v-j)
          (inv-equiv-cancel' (hom B (g d) (p (f c))) (hom D d (v (p (f c)))) (adj-g d (p (f c))) before-transpose))
        (associative-is-segal extext D seg-D d (q (u (f c))) (v (p (f c))) (v (p a)) k-unit w-c v-j) in
    let natural := naturality-nat-trans-is-segal A D seg-D (\ x → q (u x)) (\ x → v (p x)) comparison (f c) a j in
    let middle : before-naturality = post before-functor :=
      concat X before-naturality after-naturality (post before-functor)
        (ap (hom D (q (u (f c))) (v (p a))) X
          (comp-is-segal D seg-D (q (u (f c))) (v (p (f c))) (v (p a)) w-c v-j)
          (comp-is-segal D seg-D (q (u (f c))) (q (u a)) (v (p a)) q-j w-a)
          (\ arrow → comp-is-segal D seg-D d (q (u (f c))) (v (p a)) k-unit arrow)
          (rev (hom D (q (u (f c))) (v (p a)))
            (comp-is-segal D seg-D (q (u (f c))) (q (u a)) (v (p a)) q-j w-a)
            (comp-is-segal D seg-D (q (u (f c))) (v (p (f c))) (v (p a)) w-c v-j) natural))
        (rev-associative-is-segal extext D seg-D d (q (u (f c))) (q (u a)) (v (p a)) k-unit q-j w-a) in
    let q-result : q-composite = apply-q (first (adj-f c a) j) :=
      concat (hom D (q c) (q (u a))) q-composite (apply-q composite) (apply-q (first (adj-f c a) j))
        (functors-pres-comp C D seg-C seg-D q c (u (f c)) (u a) unit-f (ap-hom A C u (f c) a j))
        (ap (hom C c (u a)) (hom D (q c) (q (u a))) composite (first (adj-f c a) j) apply-q
          (transposition-by-unit C A seg-C seg-A f u adj-f c a j)) in
    let finish : before-functor = result :=
      concat Y before-functor after-assoc result
        (associative-is-segal extext D seg-D d (q c) (q (u (f c))) (q (u a)) k q-unit q-j)
        (ap (hom D (q c) (q (u a))) Y q-composite (apply-q (first (adj-f c a) j))
          (\ arrow → comp-is-segal D seg-D d (q c) (q (u a)) k arrow) q-result) in
    triple-concat X transposed before-naturality (post before-functor) (post result) begin middle
      (ap Y X before-functor result post finish)


#def equiv-artin-gluing-square-transposition
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  ( x : artin-gluing A B p)
  ( j : hom B (g (first y)) (first x))
  ( l : hom A (f (first (second y))) (first (second x)))
  : let d := first y in
    let c := first (second y) in
    let b := first x in
    let a := first (second x) in
    let j' := first (adj-g d b) j in
    let l' := first (adj-f c a) l in
    Equiv
      (comp-is-segal B seg-B (g d) (p (f c)) (p a)
        (second (second (left-map-artin-gluing y))) (ap-hom A B p (f c) a l) =
        comp-is-segal B seg-B (g d) b (p a) j (second (second x)))
      (comp-is-segal D seg-D d (q c) (q (u a)) (second (second y)) (ap-hom C D q c (u a) l') =
        comp-is-segal D seg-D d (v b) (q (u a)) j' (second (second (right-map-artin-gluing x))))
  :=
    let d := first y in
    let c := first (second y) in
    let b := first x in
    let a := first (second x) in
    let j' := first (adj-g d b) j in
    let l' := first (adj-f c a) l in
    let X := hom B (g d) (p a) in
    let Y := hom D d (v (p a)) in
    let Z := hom D d (q (u a)) in
    let trans := adj-g d (p a) in
    let post := artin-gluing-comparison-is-equiv a d in
    let L := comp-is-segal B seg-B (g d) (p (f c)) (p a)
      (second (second (left-map-artin-gluing y))) (ap-hom A B p (f c) a l) in
    let R := comp-is-segal B seg-B (g d) b (p a) j (second (second x)) in
    let L' := comp-is-segal D seg-D d (q c) (q (u a)) (second (second y)) (ap-hom C D q c (u a) l') in
    let R' := comp-is-segal D seg-D d (v b) (q (u a)) j' (second (second (right-map-artin-gluing x))) in
    let at-left : first trans L = first post L' :=
      transpose-artin-gluing-composite-on-domain y a l in
    let at-right : first trans R = first post R' :=
      transpose-artin-gluing-composite-on-base x d j in
    let e := equiv-comp (L = R) (first trans L = first trans R)
      (first post L' = first trans R)
      (equiv-ap-is-equiv X Y (first trans) (second trans) L R)
      (equiv-preconcat Y (first post L') (first trans L) (first trans R)
        (rev Y (first trans L) (first post L') at-left)) in
    let e' := equiv-comp (L = R) (first post L' = first trans R)
      (first post L' = first post R') e
      (equiv-postconcat Y (first post L') (first trans R) (first post R') at-right) in
    equiv-comp (L = R) (first post L' = first post R') (L' = R') e'
      (inv-equiv (L' = R') (first post L' = first post R')
        (equiv-ap-is-equiv Z Y (first post) (second post) L' R'))

#def transposing-adjunction-artin-gluing
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  : is-transposing-adj (artin-gluing C D q) (artin-gluing A B p)
      left-map-artin-gluing right-map-artin-gluing
  :=
    \ y x →
      let d := first y in
      let c := first (second y) in
      let b := first x in
      let a := first (second x) in
      let H := hom B (g d) b in
      let K := hom A (f c) a in
      let H' := hom D d (v b) in
      let K' := hom C c (u a) in
      let trans-H := adj-g d b in
      let trans-K := adj-f c a in
      let G := artin-gluing A B p in
      let G' := artin-gluing C D q in
      let left := left-map-artin-gluing y in
      let right := right-map-artin-gluing x in
      let P : H → K → U := \ j l →
        comp-is-segal B seg-B (g d) (p (f c)) (p a)
          (second (second left)) (ap-hom A B p (f c) a l) =
        comp-is-segal B seg-B (g d) b (p a) j (second (second x)) in
      let Q : H' → K' → U := \ j l →
        comp-is-segal D seg-D d (q c) (q (u a)) (second (second y)) (ap-hom C D q c (u a) l) =
        comp-is-segal D seg-D d (v b) (q (u a)) j (second (second right)) in
      let source : H → U := \ j → Σ (l : K) , P j l in
      let target : H' → U := \ j → Σ (l : K') , Q j l in
      let inner : (j : H) → Equiv (source j) (target (first trans-H j)) :=
        \ j →
          equiv-comp
            (source j)
            (Σ (l : K) , Q (first trans-H j) (first trans-K l))
            (target (first trans-H j))
            (total-equiv-family-of-equiv K (P j) (\ l → Q (first trans-H j) (first trans-K l))
              (equiv-artin-gluing-square-transposition y x j))
            (equiv-total-pullback-is-equiv K K' (first trans-K) (second trans-K) (Q (first trans-H j))) in
      let squares := equiv-comp (total-type H source) (total-type H (\ j → target (first trans-H j)))
        (total-type H' target)
        (total-equiv-family-of-equiv H source (\ j → target (first trans-H j)) inner)
        (equiv-total-pullback-is-equiv H H' (first trans-H) (second trans-H) target) in
      let forward := equiv-comp (hom G left x) (total-type H source) (total-type H' target)
        (equiv-hom-artin-gluing A B seg-B p left x) squares in
      equiv-comp (hom G left x) (total-type H' target) (hom G' y right) forward
        (inv-equiv (hom G' y right) (total-type H' target)
          (equiv-hom-artin-gluing C D seg-D q y right))


#def project-artin-gluing-unit-to-base
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  : (\ t → first (transposing-unit-component (artin-gluing C D q) (artin-gluing A B p)
        left-map-artin-gluing right-map-artin-gluing transposing-adjunction-artin-gluing y t))
    =_{hom D (first y) (v (g (first y)))}
      transposing-unit-component D B g v adj-g (first y)
  := refl

#def project-artin-gluing-unit-to-domain
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  : (\ t → first (second (transposing-unit-component (artin-gluing C D q) (artin-gluing A B p)
        left-map-artin-gluing right-map-artin-gluing transposing-adjunction-artin-gluing y t)))
    =_{hom C (first (second y)) (u (f (first (second y))))}
      transposing-unit-component C A f u adj-f (first (second y))
  := refl


#def artin-gluing-base-projection-mate
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  : hom B (g (first y)) (first (left-map-artin-gluing y))
  :=
    let d := first y in
    let e := first (left-map-artin-gluing y) in
    let eta := transposing-unit-component (artin-gluing C D q) (artin-gluing A B p)
      left-map-artin-gluing right-map-artin-gluing transposing-adjunction-artin-gluing y in
    first (inv-equiv (hom B (g d) e) (hom D d (v e)) (adj-g d e)) (\ t → first (eta t))

#def artin-gluing-domain-projection-mate
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  : hom A (f (first (second y))) (first (second (left-map-artin-gluing y)))
  :=
    let c := first (second y) in
    let e := first (second (left-map-artin-gluing y)) in
    let eta := transposing-unit-component (artin-gluing C D q) (artin-gluing A B p)
      left-map-artin-gluing right-map-artin-gluing transposing-adjunction-artin-gluing y in
    first (inv-equiv (hom A (f c) e) (hom C c (u e)) (adj-f c e)) (\ t → first (second (eta t)))

#def artin-gluing-base-projection-mate-is-identity
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  : artin-gluing-base-projection-mate y = id-hom B (g (first y))
  :=
    let d := first y in
    inv-equiv-cancel (hom B (g d) (g d)) (hom D d (v (g d))) (adj-g d (g d)) (id-hom B (g d))

#def artin-gluing-domain-projection-mate-is-identity
  uses (extext A B C D seg-A seg-B seg-C seg-D p q u v f g adj-f adj-g comparison iso-comparison)
  ( y : artin-gluing C D q)
  : artin-gluing-domain-projection-mate y = id-hom A (f (first (second y)))
  :=
    let c := first (second y) in
    inv-equiv-cancel (hom A (f c) (f c)) (hom C c (u (f c))) (adj-f c (f c)) (id-hom A (f c))

#end artin-gluing-adjunction
```

The gluing has the same underlying type as the total type of the
relative coslice. Its fibers over the product of the two inputs are
Hom types, which are discrete in a Segal type.

```rzk
#def is-rezk-artin-gluing
  ( extext : ExtExt)
  ( A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( p : A → B)
  : is-rezk (artin-gluing A B p)
  :=
    let seg-A := first rezk-A in
    let seg-B := first rezk-B in
    let P : B → U := \ b → comma-under A B p b in
    is-rezk-total-type-from-segal extext B P rezk-B
      (is-segal-total-type-is-inner B P (is-inner-family-relative-comma-under extext A B seg-A seg-B p))
      (\ b →
        let Q : A → U := \ a → hom B b (p a) in
        is-rezk-total-type-from-segal extext A Q rezk-A
          (is-segal-total-type-is-inner A Q
            (is-inner-family-of-arrows-between-maps extext A B seg-A seg-B (\ _ → b) p))
          (\ a → is-rezk-is-discrete extext (Q a) (is-discrete-hom-is-segal B seg-B b (p a))))
```
