# A pushout step towards localization of presheaves

Sattler and Wärn compute representable presheaves of a localization
using a sequence of pointed pushout steps. One step has the same maps
into any object that is already local. This file proves that step
from its two adjunctions and the mapping property of the categorical
pushout. It also shows that after applying the right adjoint, the
pointing factors through the image of the reflector. The input is a pushout in the Segal type under consideration.
See [Construction 3.1 and Lemma 3.2](https://arxiv.org/pdf/2603.28688#page=11).

```rzk
#lang rzk-1

#def transposing-adj-precompose
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a a' : A)
  ( u : hom A a a')
  ( b : B)
  ( h : hom B (L a') b)
  : comp-is-segal A seg-A a a' (R b) u (first (adj a' b) h) =
      first (adj a b) (comp-is-segal B seg-B (L a) (L a') b (ap-hom A B L a a' u) h)
  :=
    let X := hom B (L a') b in
    let Y := hom B (L a) b in
    let X' := hom A a' (R b) in
    let Y' := hom A a (R b) in
    let f := precomp-is-segal B seg-B (L a) (L a') (ap-hom A B L a a' u) b in
    let g := precomp-is-segal A seg-A a a' u (R b) in
    let e := adj a' b in
    let d := adj a b in
    let from-X' := first (inv-equiv X X' e) in
    let from-Y' := first (inv-equiv Y Y' d) in
    let transposed := g (first e h) in
    let direct := first d (f h) in
    let back : from-Y' transposed = f (from-X' (first e h)) :=
      rev Y (f (from-X' (first e h))) (from-Y' transposed)
        (inverse-transposing-adj-precompose A B seg-A seg-B L R adj a' a b u (first e h)) in
    eq-from-equivalence-image Y' Y (inv-equiv Y Y' d) transposed direct
      (triple-concat Y (from-Y' transposed) (f (from-X' (first e h))) (f h) (from-Y' direct)
        back
        (ap X Y (from-X' (first e h)) h f (inv-equiv-cancel X X' e h))
        (rev Y (from-Y' direct) (f h) (inv-equiv-cancel Y Y' d (f h))))

#def is-equiv-precomposition-under-left-adjoint
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( L : A → B)
  ( R : B → A)
  ( adj : is-transposing-adj A B L R)
  ( a a' : A)
  ( u : hom A a a')
  ( b : B)
  ( local : is-equiv (hom A a' (R b)) (hom A a (R b)) (precomp-is-segal A seg-A a a' u (R b)))
  : is-equiv (hom B (L a') b) (hom B (L a) b)
      (precomp-is-segal B seg-B (L a) (L a') (ap-hom A B L a a' u) b)
  :=
    let X := hom B (L a') b in
    let Y := hom B (L a) b in
    let X' := hom A a' (R b) in
    let Y' := hom A a (R b) in
    let f := precomp-is-segal B seg-B (L a) (L a') (ap-hom A B L a a' u) b in
    let g := precomp-is-segal A seg-A a a' u (R b) in
    let e := adj a' b in
    let d := adj a b in
    let commute := transposing-adj-precompose A B seg-A seg-B L R adj a a' u b in
    is-equiv-Equiv-is-equiv X Y f X' Y' g
      (((first e , first d) , commute) , (second e , second d)) local

#def is-equiv-precomposition-with-reflective-unit
  ( A C : U)
  ( seg-A : is-segal A)
  ( seg-C : is-segal C)
  ( L : A → C)
  ( R : C → A)
  ( adj : is-transposing-adj A C L R)
  ( a : A)
  ( c : C)
  ( full : is-equiv (hom C (L a) c) (hom A (R (L a)) (R c)) (ap-hom C A R (L a) c))
  : is-equiv (hom A (R (L a)) (R c)) (hom A a (R c))
      (precomp-is-segal A seg-A a (R (L a)) (transposing-unit-component A C L R adj a) (R c))
  :=
    let X := hom C (L a) c in
    let Y := hom A (R (L a)) (R c) in
    let Z := hom A a (R c) in
    let f := ap-hom C A R (L a) c in
    let g := precomp-is-segal A seg-A a (R (L a)) (transposing-unit-component A C L R adj a) (R c) in
    let e := adj a c in
    is-equiv-left-factor X Y Z f full g
      (is-equiv-homotopy X Z (\ h → g (f h)) (first e)
        (transposition-by-unit A C seg-A seg-C L R adj a c) (second e))

#section hom-test-for-pushout

#variable extext : ExtExt
#variable B : U
#variable seg-B : is-segal B
#variables a l r q : B
#variable left : hom B a l
#variable right : hom B a r
#variable left-in : hom B l q
#variable right-in : hom B r q
#variable commutes : comp-is-segal B seg-B a l q left left-in =
                     comp-is-segal B seg-B a r q right right-in

#def pushout-hom-cocones uses (B seg-B a l r left right)
  ( b : B)
  : U
  :=
    Σ (u : hom B l b) , Σ (v : hom B r b) ,
      comp-is-segal B seg-B a l b left u = comp-is-segal B seg-B a r b right v

#def restrict-hom-to-pushout-cocone
  uses (extext B seg-B a l r q left right left-in right-in commutes)
  ( b : B)
  ( h : hom B q b)
  : pushout-hom-cocones b
  :=
    let u := comp-is-segal B seg-B l q b left-in h in
    let v := comp-is-segal B seg-B r q b right-in h in
    let fl := comp-is-segal B seg-B a l q left left-in in
    let fr := comp-is-segal B seg-B a r q right right-in in
    let H := hom B a b in
    (u , (v ,
      triple-concat H
        (comp-is-segal B seg-B a l b left u)
        (comp-is-segal B seg-B a q b fl h)
        (comp-is-segal B seg-B a q b fr h)
        (comp-is-segal B seg-B a r b right v)
        (rev-associative-is-segal extext B seg-B a l q b left left-in h)
        (ap (hom B a q) H fl fr (\ k → comp-is-segal B seg-B a q b k h) commutes)
        (associative-is-segal extext B seg-B a r q b right right-in h)))

#def has-pushout-hom-mapping-property
  uses (extext B seg-B a l r q left right left-in right-in commutes)
  : U
  :=
    (b : B) → is-equiv (hom B q b) (pushout-hom-cocones b) (restrict-hom-to-pushout-cocone b)

#def is-equiv-precomposition-with-pushout-leg
  uses (extext B seg-B a l r q left right left-in right-in commutes)
  ( universal : has-pushout-hom-mapping-property)
  ( b : B)
  ( local : is-equiv (hom B r b) (hom B a b) (precomp-is-segal B seg-B a r right b))
  : is-equiv (hom B q b) (hom B l b) (precomp-is-segal B seg-B l q left-in b)
  :=
    let X := hom B q b in
    let Y := pushout-hom-cocones b in
    let Z := hom B l b in
    let F : Z → U := \ u → Σ (v : hom B r b) ,
      comp-is-segal B seg-B a l b left u = comp-is-segal B seg-B a r b right v in
    let contr-F : (u : Z) → is-contr (F u) :=
      \ u →
        let H := hom B a b in
        let res := precomp-is-segal B seg-B a r right b in
        let z := comp-is-segal B seg-B a l b left u in
        is-contr-equiv-is-contr (fib (hom B r b) H res z) (F u)
          (total-equiv-family-of-equiv (hom B r b) (\ v → res v = z) (\ v → z = res v)
            (\ v → equiv-rev H (res v) z))
          (is-contr-map-is-equiv (hom B r b) H res local z) in
    is-equiv-comp X Y Z (restrict-hom-to-pushout-cocone b) (universal b)
      (\ pair → first pair)
      (is-equiv-projection-total-type-is-contr-fiber Z F contr-F)

#end hom-test-for-pushout

#section reflective-pushout-step

#variables A B C : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable seg-C : is-segal C
#variable extext : ExtExt
#variable F : A → B
#variable G : A → C
#variable R : B → A
#variable V : C → A
#variable adj-F : is-transposing-adj A B F R
#variable adj-G : is-transposing-adj A C G V
#variable x : B

#def reflective-step-counit uses (A B F R adj-F x)
  : hom B (F (R x)) x
  := transposing-counit-component A B F R adj-F x

#def reflective-step-image-of-unit uses (A B C F G R V adj-G x)
  : hom B (F (R x)) (F (V (G (R x))))
  := ap-hom A B F (R x) (V (G (R x))) (transposing-unit-component A C G V adj-G (R x))

#def reflective-pushout-step-factors-after-right-adjoint
  uses (A B C seg-A seg-B F G R V adj-F adj-G x)
  ( q : B)
  ( left-in : hom B x q)
  ( right-in : hom B (F (V (G (R x)))) q)
  ( commutes : comp-is-segal B seg-B (F (R x)) x q reflective-step-counit left-in =
      comp-is-segal B seg-B (F (R x)) (F (V (G (R x)))) q reflective-step-image-of-unit right-in)
  : let a := R x in
    let d := V (G a) in
    let u := transposing-unit-component A C G V adj-G a in
    comp-is-segal A seg-A a d (R q) u (first (adj-F d q) right-in) =
      ap-hom B A R x q left-in
  :=
    let a := R x in
    let d := V (G a) in
    let u := transposing-unit-component A C G V adj-G a in
    let c := reflective-step-counit in
    let moved := ap-hom B A R x q left-in in
    let left-comp := comp-is-segal B seg-B (F a) x q c left-in in
    let right-comp := comp-is-segal B seg-B (F a) (F d) q reflective-step-image-of-unit right-in in
    let e := adj-F a x in
    let counit-transpose : first e c = id-hom A a :=
      inv-equiv-cancel' (hom B (F a) x) (hom A a a) e (id-hom A a) in
    let H := hom A a (R q) in
    let along := comp-is-segal A seg-A a d (R q) u (first (adj-F d q) right-in) in
    let left-action := comp-is-segal A seg-A a a (R q) (first e c) moved in
    let transpose := first (adj-F a q) in
    let to-action : along = left-action :=
      triple-concat H along (transpose right-comp) (transpose left-comp) left-action
        (transposing-adj-precompose A B seg-A seg-B F R adj-F a d u q right-in)
        (ap (hom B (F a) q) H right-comp left-comp transpose
          (rev (hom B (F a) q) left-comp right-comp commutes))
        (rev H left-action (transpose left-comp)
          (transposing-adj-postcompose A B seg-A seg-B F R adj-F a x q c left-in)) in
    triple-concat H along left-action (comp-is-segal A seg-A a a (R q) (id-hom A a) moved) moved
      to-action
      (ap (hom A a a) H (first e c) (id-hom A a)
        (\ j → comp-is-segal A seg-A a a (R q) j moved) counit-transpose)
      (id-comp-is-segal A seg-A a (R q) moved)

#def is-equiv-hom-from-reflective-pushout-step
  uses (A B C seg-A seg-B seg-C extext F G R V adj-F adj-G x)
  ( q : B)
  ( left-in : hom B x q)
  ( right-in : hom B (F (V (G (R x)))) q)
  ( commutes : comp-is-segal B seg-B (F (R x)) x q reflective-step-counit left-in =
      comp-is-segal B seg-B (F (R x)) (F (V (G (R x)))) q reflective-step-image-of-unit right-in)
  ( universal : has-pushout-hom-mapping-property extext B seg-B
      (F (R x)) x (F (V (G (R x)))) q reflective-step-counit reflective-step-image-of-unit left-in right-in commutes)
  ( y : B)
  ( c : C)
  ( local-y : R y = V c)
  ( full : is-equiv (hom C (G (R x)) c) (hom A (V (G (R x))) (V c))
      (ap-hom C A V (G (R x)) c))
  : is-equiv (hom B q y) (hom B x y) (precomp-is-segal B seg-B x q left-in y)
  :=
    let a := R x in
    let d := V (G a) in
    let u := transposing-unit-component A C G V adj-G a in
    let local : is-equiv (hom A d (R y)) (hom A a (R y)) (precomp-is-segal A seg-A a d u (R y)) :=
      transport A (\ z → is-equiv (hom A d z) (hom A a z) (precomp-is-segal A seg-A a d u z))
        (V c) (R y) (rev A (R y) (V c) local-y)
        (is-equiv-precomposition-with-reflective-unit A C seg-A seg-C G V adj-G a c full) in
    is-equiv-precomposition-with-pushout-leg extext B seg-B (F a) x (F d) q
      reflective-step-counit reflective-step-image-of-unit left-in right-in commutes universal y
      (is-equiv-precomposition-under-left-adjoint A B seg-A seg-B F R adj-F a d u y local)

#end reflective-pushout-step
```

## Hom into a local object along a sequence of pushout steps

The next argument uses the mapping property of a sequential colimit
in the Segal type. Its Hom into a fixed target is the limit of the
tower of Hom types. When every transition on Hom is invertible,
evaluation at the initial stage is invertible. Applied to the
pushout steps above, this proves the orthogonality half of
[Sattler–Wärn, Corollary 3.5](https://arxiv.org/pdf/2603.28688#page=11).

```rzk
#section tower-of-hom-types

#variable D : sequence-index → U
#variable r : (n : sequence-index) → D (sequence-next n) → D n

#def compatible-tower-values uses (D r) : U :=
  Σ (a : (n : sequence-index) → D n) ,
    (n : sequence-index) → a n = r n (a (sequence-next n))

#def tower-path-coherence uses (D r)
  ( a b : (n : sequence-index) → D n)
  ( alpha : (n : sequence-index) → a n = r n (a (sequence-next n)))
  ( beta : (n : sequence-index) → b n = r n (b (sequence-next n)))
  ( e : (n : sequence-index) → a n = b n)
  : U
  :=
    (n : sequence-index) →
      let m := sequence-next n in
      concat (D n) (a n) (r n (a m)) (r n (b m)) (alpha n)
        (ap (D m) (D n) (a m) (b m) (r n) (e m))
      = concat (D n) (a n) (b n) (r n (b m)) (e n) (beta n)

#def tower-path-from-component-paths uses (D r)
  ( funext : FunExt)
  ( (a , alpha) (b , beta) : compatible-tower-values)
  ( e : (n : sequence-index) → a n = b n)
  ( square : tower-path-coherence a b alpha beta e)
  : (a , alpha) =_{compatible-tower-values} (b , beta)
  :=
    let A : U := (n : sequence-index) → D n in
    let K : A → U := \ v → (n : sequence-index) → v n = r n (v (sequence-next n)) in
    let h := htpy-eq sequence-index D a b in
    let eq := funext sequence-index D a b in
    let p := section-is-equiv (a = b) ((n : sequence-index) → a n = b n) h eq e in
    let compute-path := second (second eq) e in
    let fixed := transport ((n : sequence-index) → a n = b n)
      (tower-path-coherence a b alpha beta) e (h p)
      (rev ((n : sequence-index) → a n = b n) (h p) e compute-path) square in
    let second-path : transport A K a b p alpha = beta :=
      ind-path A a
        (\ b' p' → (beta' : K b') →
          tower-path-coherence a b' alpha beta' (htpy-eq sequence-index D a b' p') →
          transport A K a b' p' alpha = beta')
        (\ beta' at-refl →
          eq-htpy funext sequence-index (\ n → a n = r n (a (sequence-next n))) alpha beta'
            (\ n →
              let w := r n (a (sequence-next n)) in
              concat (a n = w) (alpha n) (concat (D n) (a n) (a n) w refl (beta' n)) (beta' n)
                (at-refl n) (left-unit-concat (D n) (a n) w (beta' n))))
        b p beta fixed in
    eq-pair A K (a , alpha) (b , beta) (p , second-path)

#def tower-path-from-initial-value uses (D r)
  ( funext : FunExt)
  ( eq-r : (n : sequence-index) → is-equiv (D (sequence-next n)) (D n) (r n))
  ( (a , alpha) (b , beta) : compatible-tower-values)
  ( e0 : a sequence-zero = b sequence-zero)
  : (a , alpha) =_{compatible-tower-values} (b , beta)
  :=
    let lift : (n : sequence-index) → Equiv
        (a (sequence-next n) = b (sequence-next n)) (a n = r n (b (sequence-next n))) :=
      \ n →
        let m := sequence-next n in
        equiv-comp (a m = b m) (r n (a m) = r n (b m)) (a n = r n (b m))
          (equiv-ap-is-equiv (D m) (D n) (r n) (eq-r n) (a m) (b m))
          (equiv-preconcat (D n) (a n) (r n (a m)) (r n (b m)) (alpha n)) in
    let rhs : (n : sequence-index) → (a n = b n) → (a n = r n (b (sequence-next n))) :=
      \ n z → concat (D n) (a n) (b n) (r n (b (sequence-next n))) z (beta n) in
    let e := ind-sequence-index (\ n → a n = b n) e0
      (\ n z → first (second (second (lift n))) (rhs n z)) in
    tower-path-from-component-paths funext (a , alpha) (b , beta) e
      (\ n → second (second (second (lift n))) (rhs n (e n)))

#def is-equiv-evaluate-compatible-tower-at-zero uses (D r)
  ( funext : FunExt)
  ( eq-r : (n : sequence-index) → is-equiv (D (sequence-next n)) (D n) (r n))
  : is-equiv compatible-tower-values (D sequence-zero) (\ t → first t sequence-zero)
  :=
    let extend : D sequence-zero → compatible-tower-values :=
      \ x →
        let a := ind-sequence-index D x (\ n → first (second (eq-r n))) in
        (a , \ n →
          rev (D n) (r n (a (sequence-next n))) (a n) (second (second (eq-r n)) (a n))) in
    ((extend , \ t → tower-path-from-initial-value funext eq-r (extend (first t sequence-zero)) t refl) ,
     (extend , \ _ → refl))

#end tower-of-hom-types

#def is-equiv-initial-hom-restriction-of-local-sequential-cocone
  ( funext : FunExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( objects : sequence-index → B)
  ( arrows : (n : sequence-index) → hom B (objects n) (objects (sequence-next n)))
  ( b q : B)
  ( restrict : hom B q b → compatible-tower-values
    (\ n → hom B (objects n) b)
    (\ n → precomp-is-segal B seg-B (objects n) (objects (sequence-next n)) (arrows n) b))
  ( universal : is-equiv (hom B q b)
    (compatible-tower-values (\ n → hom B (objects n) b)
      (\ n → precomp-is-segal B seg-B (objects n) (objects (sequence-next n)) (arrows n) b)) restrict)
  ( local : (n : sequence-index) → is-equiv (hom B (objects (sequence-next n)) b) (hom B (objects n) b)
    (precomp-is-segal B seg-B (objects n) (objects (sequence-next n)) (arrows n) b))
  : is-equiv (hom B q b) (hom B (objects sequence-zero) b) (\ h → first (restrict h) sequence-zero)
  :=
    let D : sequence-index → U := \ n → hom B (objects n) b in
    let r := \ (n : sequence-index) → precomp-is-segal B seg-B (objects n) (objects (sequence-next n)) (arrows n) b in
    is-equiv-comp (hom B q b) (compatible-tower-values D r) (D sequence-zero) restrict universal
      (\ t → first t sequence-zero) (is-equiv-evaluate-compatible-tower-at-zero D r funext local)
```

## Interleaving through the reflecting subcategory

After applying the right adjoint, a sequence of pushout pointings
factors through objects in the image of the reflecting
subcategory. The following comparison identifies the types of
compatible values for the two ways of taking every other object
of an alternating tower. This is the tower calculation for the
interleaving argument in
[Sattler–Wärn, Lemma 3.4](https://arxiv.org/pdf/2603.28688#page=11).

```rzk
#section interleaved-towers

#variables A C : sequence-index → U
#variable i : (n : sequence-index) → C n → A n
#variable j : (n : sequence-index) → A (sequence-next n) → C n

#def interleaved-transition-A uses (A C i j)
  : (n : sequence-index) → A (sequence-next n) → A n
  := \ n v → i n (j n v)

#def interleaved-transition-C uses (A C i j)
  : (n : sequence-index) → C (sequence-next n) → C n
  := \ n v → j n (i (sequence-next n) v)

#def to-C-of-interleaved-tower uses (A C i j)
  ( (a , h) : compatible-tower-values A interleaved-transition-A)
  : compatible-tower-values C interleaved-transition-C
  :=
    (\ n → j n (a (sequence-next n)) ,
      \ n →
        let m := sequence-next n in
        ap (A m) (C n) (a m) (interleaved-transition-A m (a (sequence-next m))) (j n) (h m))

#def to-A-of-interleaved-tower uses (A C i j)
  ( (c , h) : compatible-tower-values C interleaved-transition-C)
  : compatible-tower-values A interleaved-transition-A
  :=
    (\ n → i n (c n) ,
      \ n → ap (C n) (A n) (c n) (interleaved-transition-C n (c (sequence-next n))) (i n) (h n))

#def equiv-compatible-values-of-interleaved-towers uses (A C i j)
  ( funext : FunExt)
  : Equiv (compatible-tower-values A interleaved-transition-A)
      (compatible-tower-values C interleaved-transition-C)
  :=
    let X := compatible-tower-values A interleaved-transition-A in
    let Y := compatible-tower-values C interleaved-transition-C in
    let f := to-C-of-interleaved-tower in
    let g := to-A-of-interleaved-tower in
    let on-A : (x : X) → x = g (f x) :=
      \ (a , h) →
        let b := first (g (f (a , h))) in
        let k := second (g (f (a , h))) in
        tower-path-from-component-paths A interleaved-transition-A funext (a , h) (b , k) h
          (\ n →
            let m := sequence-next n in
            let v := interleaved-transition-A n (b m) in
            let path := ap (A m) (A n) (a m) (b m) (interleaved-transition-A n) (h m) in
            ap (b n = v) (a n = v) path (k n) (\ p → concat (A n) (a n) (b n) v (h n) p)
              (ap-comp (A m) (C n) (A n) (a m) (b m) (j n) (i n) (h m))) in
    let on-C : (y : Y) → y = f (g y) :=
      \ (c , h) →
        let d := first (f (g (c , h))) in
        let k := second (f (g (c , h))) in
        tower-path-from-component-paths C interleaved-transition-C funext (c , h) (d , k) h
          (\ n →
            let m := sequence-next n in
            let v := interleaved-transition-C n (d m) in
            let path := ap (C m) (C n) (c m) (d m) (interleaved-transition-C n) (h m) in
            ap (d n = v) (c n = v) path (k n) (\ p → concat (C n) (c n) (d n) v (h n) p)
              (ap-comp (C m) (A m) (C n) (c m) (d m) (i m) (j n) (h m))) in
    (f , ((g , \ x → rev X x (g (f x)) (on-A x)) , (g , \ y → rev Y y (f (g y)) (on-C y))))

#end interleaved-towers
```

## Iterating chosen pushouts

For chosen pushouts the sequence starts at an arbitrary object.
Any colimit of this sequence has the same Hom into an object
whose right-adjoint image belongs to the reflective subcategory.

```rzk
#section chosen-reflective-pushout-sequence

#variables A B C : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable seg-C : is-segal C
#variable extext : ExtExt
#variable F : A → B
#variable G : A → C
#variable R : B → A
#variable V : C → A
#variable adj-F : is-transposing-adj A B F R
#variable adj-G : is-transposing-adj A C G V

#def reflective-step-pushout-object uses (A B C seg-B extext F G R V adj-F adj-G)
  ( x : B)
  : U
  :=
    let a := R x in
    let d := V (G a) in
    let left := reflective-step-counit A B F R adj-F x in
    let right := reflective-step-image-of-unit A B C F G R V adj-G x in
    Σ (q : B) , Σ (s : hom B x q) , Σ (t : hom B (F d) q) ,
      Σ (h : comp-is-segal B seg-B (F a) x q left s = comp-is-segal B seg-B (F a) (F d) q right t) ,
      has-pushout-hom-mapping-property extext B seg-B (F a) x (F d) q left right s t h

#variable choose : (x : B) → reflective-step-pushout-object x
#variable initial : B

#def reflective-pushout-sequence uses (A B C seg-B extext F G R V adj-F adj-G choose initial)
  : sequence-index → B
  := rec-sequence-index B initial (\ _ x → first (choose x))

#def reflective-pushout-sequence-arrow uses (A B C seg-B extext F G R V adj-F adj-G choose initial)
  ( n : sequence-index)
  : hom B (reflective-pushout-sequence n) (reflective-pushout-sequence (sequence-next n))
  := first (second (choose (reflective-pushout-sequence n)))

#def is-equiv-restrict-from-colimit-of-reflective-pushout-steps
  uses (A B C seg-A seg-B seg-C extext F G R V adj-F adj-G choose initial)
  ( funext : FunExt)
  ( q y : B)
  ( c : C)
  ( local-y : R y = V c)
  ( full : (a : A) → is-equiv (hom C (G a) c) (hom A (V (G a)) (V c)) (ap-hom C A V (G a) c))
  ( restrict : hom B q y → compatible-tower-values
      (\ n → hom B (reflective-pushout-sequence n) y)
      (\ n → precomp-is-segal B seg-B (reflective-pushout-sequence n)
        (reflective-pushout-sequence (sequence-next n)) (reflective-pushout-sequence-arrow n) y))
  ( universal : is-equiv (hom B q y)
      (compatible-tower-values (\ n → hom B (reflective-pushout-sequence n) y)
        (\ n → precomp-is-segal B seg-B (reflective-pushout-sequence n)
          (reflective-pushout-sequence (sequence-next n)) (reflective-pushout-sequence-arrow n) y)) restrict)
  : is-equiv (hom B q y) (hom B initial y) (\ h → first (restrict h) sequence-zero)
  :=
    is-equiv-initial-hom-restriction-of-local-sequential-cocone
      funext B seg-B reflective-pushout-sequence reflective-pushout-sequence-arrow y q restrict universal
      (\ n →
        let x := reflective-pushout-sequence n in
        let (z , (s , (t , (h , colimit)))) := choose x in
        is-equiv-hom-from-reflective-pushout-step A B C seg-A seg-B seg-C extext F G R V adj-F adj-G
          x z s t h colimit y c local-y (full (R x)))

#end chosen-reflective-pushout-sequence
```
