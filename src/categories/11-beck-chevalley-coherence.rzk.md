# Coherence of the Beck–Chevalley comparisons

## Identity squares

The horizontal identity square on a functor uses reflexivity for
commutativity. With the same Kan data on both sides, the restricted
counit and unit reduce to the original transformations. These are
the transposes of the identities, so the corresponding
Beck–Chevalley transformations are identities.

```rzk
#lang rzk-1

#section beck-chevalley-identity

#variables A B C : U
#variable u : A → B
#variable funext : FunExt
#variable segal-B : is-segal B
#variable segal-C : is-segal C
#variable limits : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable colimits : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)

#def right-beck-chevalley-identity-square uses (u funext segal-B segal-C limits)
  : right-beck-chevalley A A B B u u (identity A) (identity B) (\ _ → refl)
      C funext segal-C segal-B limits limits
    = id-hom ((A → C) → B → C) (pointwise-right-kan A B C u limits)
  :=
    let R : (A → C) → B → C := pointwise-right-kan A B C u limits in
    eq-natural-transformations-from-components funext (A → C) (B → C) R R
      (right-beck-chevalley A A B B u u (identity A) (identity B) (\ _ → refl)
        C funext segal-C segal-B limits limits)
      (id-hom ((A → C) → B → C) R)
      (\ F →
        let T : U := hom (B → C) (R F) (R F) in
        let S : U := hom (A → C) (right-kan-precompose A B C u (R F)) F in
        let transpose : Equiv T S :=
          equiv-right-kan-hom-to-restriction A B C u funext segal-B segal-C limits F (R F) in
        inv-equiv-cancel T S transpose (id-hom (B → C) (R F)))

#def left-beck-chevalley-identity-square uses (u funext segal-B segal-C colimits)
  : left-beck-chevalley A A B B u u (identity A) (identity B) (\ _ → refl)
      C funext segal-C segal-B colimits colimits
    = id-hom ((A → C) → B → C) (pointwise-left-kan A B C u colimits)
  :=
    let L : (A → C) → B → C := pointwise-left-kan A B C u colimits in
    eq-natural-transformations-from-components funext (A → C) (B → C) L L
      (left-beck-chevalley A A B B u u (identity A) (identity B) (\ _ → refl)
        C funext segal-C segal-B colimits colimits)
      (id-hom ((A → C) → B → C) L)
      (\ F →
        let T : U := hom (B → C) (L F) (L F) in
        let S : U := hom (A → C) F (right-kan-precompose A B C u (L F)) in
        let transpose : Equiv T S :=
          equiv-left-kan-hom-to-restriction A B C u funext segal-B segal-C colimits F (L F) in
        inv-equiv-cancel T S transpose (id-hom (B → C) (L F)))

#end beck-chevalley-identity
```

## Transposition at a component

The equalities below express the transposition formulas at an object of
the domain. They identify the transpose of a composite by composing
with the corresponding counit or unit.

```rzk
#section kan-transposition-at

#variables A B C : U
#variable u : A → B
#variable funext : FunExt
#variable segal-B : is-segal B
#variable segal-C : is-segal C
#variable limits : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable colimits : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)

#def right-kan-transpose-at uses (u funext segal-B segal-C limits)
  ( F : A → C)
  ( G : B → C)
  ( alpha : hom (B → C) G (pointwise-right-kan A B C u limits F))
  ( a : A)
  : comp-is-segal C segal-C (G (u a)) (pointwise-right-kan A B C u limits F (u a)) (F a)
      (\ t → alpha t (u a)) (\ t → right-kan-counit A B C u funext segal-C limits F t a)
    = (\ t → first (equiv-right-kan-hom-to-restriction A B C u funext segal-B segal-C limits F G) alpha t a)
  :=
    let R : B → C := pointwise-right-kan A B C u limits F in
    let G' : A → C := right-kan-precompose A B C u G in
    let R' : A → C := right-kan-precompose A B C u R in
    let eta : hom (A → C) G' R' := \ t x → alpha t (u x) in
    let eps : hom (A → C) R' F := right-kan-counit A B C u funext segal-C limits F in
    let compose : hom (A → C) G' F := right-kan-compose-with-counit A B C u funext segal-C limits F G alpha in
    let transpose : hom (A → C) G' F :=
      first (equiv-right-kan-hom-to-restriction A B C u funext segal-B segal-C limits F G) alpha in
    concat (hom C (G' a) (F a))
      (comp-is-segal C segal-C (G' a) (R' a) (F a) (\ t → eta t a) (\ t → eps t a))
      (\ t → compose t a) (\ t → transpose t a)
      (functors-pres-comp (A → C) C (is-segal-function-type funext A (\ _ → C) (\ _ → segal-C)) segal-C
        (\ K → K a) G' R' F eta eps)
      (ap (hom (A → C) G' F) (hom C (G' a) (F a)) compose transpose (\ k t → k t a)
        (right-kan-transposition-is-counit-composition A B C u funext segal-B segal-C limits F G alpha))

#def left-kan-transpose-at uses (u funext segal-B segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  ( alpha : hom (B → C) (pointwise-left-kan A B C u colimits F) G)
  ( a : A)
  : comp-is-segal C segal-C (F a) (pointwise-left-kan A B C u colimits F (u a)) (G (u a))
      (\ t → left-kan-unit A B C u funext segal-C colimits F t a) (\ t → alpha t (u a))
    = (\ t → first (equiv-left-kan-hom-to-restriction A B C u funext segal-B segal-C colimits F G) alpha t a)
  :=
    let L : B → C := pointwise-left-kan A B C u colimits F in
    let G' : A → C := right-kan-precompose A B C u G in
    let L' : A → C := right-kan-precompose A B C u L in
    let eta : hom (A → C) F L' := left-kan-unit A B C u funext segal-C colimits F in
    let beta : hom (A → C) L' G' := \ t x → alpha t (u x) in
    let compose : hom (A → C) F G' := left-kan-compose-with-unit A B C u funext segal-C colimits F G alpha in
    let transpose : hom (A → C) F G' :=
      first (equiv-left-kan-hom-to-restriction A B C u funext segal-B segal-C colimits F G) alpha in
    concat (hom C (F a) (G' a))
      (comp-is-segal C segal-C (F a) (L' a) (G' a) (\ t → eta t a) (\ t → beta t a))
      (\ t → compose t a) (\ t → transpose t a)
      (functors-pres-comp (A → C) C (is-segal-function-type funext A (\ _ → C) (\ _ → segal-C)) segal-C
        (\ K → K a) F L' G' eta beta)
      (ap (hom (A → C) F G') (hom C (F a) (G' a)) compose transpose (\ k t → k t a)
        (left-kan-transposition-is-unit-composition A B C u funext segal-B segal-C colimits F G alpha))

#def right-kan-inverse-transpose-at uses (u funext segal-B segal-C limits)
  ( F : A → C)
  ( G : B → C)
  ( theta : hom (A → C) (right-kan-precompose A B C u G) F)
  ( a : A)
  : comp-is-segal C segal-C (G (u a)) (pointwise-right-kan A B C u limits F (u a)) (F a)
      (\ t → first (is-transposing-adj-pointwise-right-kan A B C u funext segal-B segal-C limits G F) theta t (u a))
      (\ t → right-kan-counit A B C u funext segal-C limits F t a)
    = (\ t → theta t a)
  :=
    let R : B → C := pointwise-right-kan A B C u limits F in
    let T : U := hom (B → C) G R in
    let S : U := hom (A → C) (right-kan-precompose A B C u G) F in
    let trans : Equiv T S := equiv-right-kan-hom-to-restriction A B C u funext segal-B segal-C limits F G in
    let alpha : T := first (inv-equiv T S trans) theta in
    let eps : hom C (R (u a)) (F a) := \ t → right-kan-counit A B C u funext segal-C limits F t a in
    concat (hom C (G (u a)) (F a))
      (comp-is-segal C segal-C (G (u a)) (R (u a)) (F a) (\ t → alpha t (u a)) eps)
      (\ t → first trans alpha t a) (\ t → theta t a)
      (right-kan-transpose-at F G alpha a)
      (ap S (hom C (G (u a)) (F a)) (first trans alpha) theta (\ k t → k t a)
        (inv-equiv-cancel' T S trans theta))

#def left-kan-inverse-transpose-at uses (u funext segal-B segal-C colimits)
  ( F : A → C)
  ( G : B → C)
  ( theta : hom (A → C) F (right-kan-precompose A B C u G))
  ( a : A)
  : comp-is-segal C segal-C (F a) (pointwise-left-kan A B C u colimits F (u a)) (G (u a))
      (\ t → left-kan-unit A B C u funext segal-C colimits F t a)
      (\ t → first (inv-equiv (hom (B → C) (pointwise-left-kan A B C u colimits F) G)
        (hom (A → C) F (right-kan-precompose A B C u G))
        (equiv-left-kan-hom-to-restriction A B C u funext segal-B segal-C colimits F G)) theta t (u a))
    = (\ t → theta t a)
  :=
    let L : B → C := pointwise-left-kan A B C u colimits F in
    let T : U := hom (B → C) L G in
    let S : U := hom (A → C) F (right-kan-precompose A B C u G) in
    let trans : Equiv T S := equiv-left-kan-hom-to-restriction A B C u funext segal-B segal-C colimits F G in
    let alpha : T := first (inv-equiv T S trans) theta in
    let eta : hom C (F a) (L (u a)) := \ t → left-kan-unit A B C u funext segal-C colimits F t a in
    concat (hom C (F a) (G (u a)))
      (comp-is-segal C segal-C (F a) (L (u a)) (G (u a)) eta (\ t → alpha t (u a)))
      (\ t → first trans alpha t a) (\ t → theta t a)
      (left-kan-transpose-at F G alpha a)
      (ap S (hom C (F a) (G (u a))) (first trans alpha) theta (\ k t → k t a)
        (inv-equiv-cancel' T S trans theta))

#end kan-transposition-at

#def transport-source-composite
  ( X C : U)
  ( segal-C : is-segal C)
  ( G H : X → C)
  ( alpha : hom (X → C) G H)
  ( c : C)
  ( x y : X)
  ( p : x = y)
  ( d : hom C (H x) c)
  : comp-is-segal C segal-C (G y) (H y) c (\ t → alpha t y)
      (transport X (\ z → hom C (H z) c) x y p d)
    = transport X (\ z → hom C (G z) c) x y p
      (comp-is-segal C segal-C (G x) (H x) c (\ t → alpha t x) d)
  :=
    ind-path X x
      (\ z q → comp-is-segal C segal-C (G z) (H z) c (\ t → alpha t z)
          (transport X (\ k → hom C (H k) c) x z q d)
        = transport X (\ k → hom C (G k) c) x z q
          (comp-is-segal C segal-C (G x) (H x) c (\ t → alpha t x) d))
      refl y p

#def transport-target-composite
  ( X C : U)
  ( segal-C : is-segal C)
  ( G H : X → C)
  ( alpha : hom (X → C) G H)
  ( c : C)
  ( x y : X)
  ( p : x = y)
  ( d : hom C c (G x))
  : comp-is-segal C segal-C c (G y) (H y) (transport X (\ z → hom C c (G z)) x y p d)
      (\ t → alpha t y)
    = transport X (\ z → hom C c (H z)) x y p
      (comp-is-segal C segal-C c (G x) (H x) d (\ t → alpha t x))
  :=
    ind-path X x
      (\ z q → comp-is-segal C segal-C c (G z) (H z) (transport X (\ k → hom C c (G k)) x z q d)
          (\ t → alpha t z)
        = transport X (\ k → hom C c (H k)) x z q
          (comp-is-segal C segal-C c (G x) (H x) d (\ t → alpha t x)))
      refl y p
```

## Horizontal pasting

For two adjacent squares the path in the outer square concatenates the
inner paths after applying the lower horizontal map to the second path.
Both componentwise comparisons transpose to the same transported
(co)unit. Associativity and transport through a composite give the
component equalities used below.
The left-oriented composite agrees with the order of the two mates
in [Gratzer–Weinberger–Buchholtz, v4, Lemma 5.30](https://arxiv.org/pdf/2501.13229v4#page=38).
The equalities here use an arbitrary Segal coefficient type with the
specified (co)limits and include the right-oriented composite.

```rzk
#section beck-chevalley-horizontal

#variables A A' A'' B B' B'' C : U
#variable u : A → B
#variable u' : A' → B'
#variable u'' : A'' → B''
#variable f : A' → A
#variable g : B' → B
#variable k : A'' → A'
#variable h : B'' → B'
#variable square : (a' : A') → u (f a') = g (u' a')
#variable square' : (a'' : A'') → u' (k a'') = h (u'' a'')
#variable funext : FunExt
#variable extext : ExtExt
#variable segal-C : is-segal C
#variable segal-B' : is-segal B'
#variable segal-B'' : is-segal B''

#def horizontal-square-path uses (A A' B' B'' u' square square')
  ( a : A'')
  : u (f (k a)) = g (h (u'' a))
  :=
    concat B (u (f (k a))) (g (u' (k a))) (g (h (u'' a)))
      (square (k a)) (ap B' B (u' (k a)) (h (u'' a)) g (square' a))

#variable limits : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable limits' : (F : A' → C) → (b : B') →
  limit (comma-under A' B' u' b) C (right-kan-comma-diagram A' B' C u' F b)
#variable limits'' : (F : A'' → C) → (b : B'') →
  limit (comma-under A'' B'' u'' b) C (right-kan-comma-diagram A'' B'' C u'' F b)

#def right-horizontal-source uses (B B' u g h limits)
  : (A → C) → B'' → C
  := \ F b → pointwise-right-kan A B C u limits F (g (h b))

#def right-horizontal-middle uses (A' B' u' f h limits')
  : (A → C) → B'' → C
  := \ F b → pointwise-right-kan A' B' C u' limits' (\ a → F (f a)) (h b)

#def right-horizontal-target uses (A' A'' u'' f k limits'')
  : (A → C) → B'' → C
  := \ F → pointwise-right-kan A'' B'' C u'' limits'' (\ a → F (f (k a)))

#def right-horizontal-first
  uses (A' B B' u u' f g h square funext segal-C segal-B' limits limits')
  : hom ((A → C) → B'' → C) right-horizontal-source right-horizontal-middle
  :=
    \ t F b → right-beck-chevalley A A' B B' u u' f g square C funext segal-C segal-B' limits limits' t F (h b)

#def right-horizontal-second
  uses (A' A'' B' u' u'' f k h square' funext segal-C segal-B'' limits' limits'')
  : hom ((A → C) → B'' → C) right-horizontal-middle right-horizontal-target
  :=
    \ t F b → right-beck-chevalley A' A'' B' B'' u' u'' k h square' C funext segal-C segal-B'' limits' limits''
      t (\ a → F (f a)) b

#def right-beck-chevalley-horizontal
  uses (A' A'' B B' u u' u'' f g k h square square' funext extext segal-C segal-B' segal-B'' limits limits' limits'')
  : vertical-comp-nat-trans (A → C) (\ _ → B'' → C)
      (\ _ → is-segal-function-type funext B'' (\ _ → C) (\ _ → segal-C))
      right-horizontal-source right-horizontal-middle right-horizontal-target
      right-horizontal-first right-horizontal-second
    = right-beck-chevalley A A'' B B'' u u'' (\ a → f (k a)) (\ b → g (h b)) horizontal-square-path
        C funext segal-C segal-B'' limits limits''
  :=
    let segal-functors : is-segal (B'' → C) :=
      is-segal-function-type funext B'' (\ _ → C) (\ _ → segal-C) in
    let outer : hom ((A → C) → B'' → C) right-horizontal-source right-horizontal-target :=
      right-beck-chevalley A A'' B B'' u u'' (\ a → f (k a)) (\ b → g (h b)) horizontal-square-path
        C funext segal-C segal-B'' limits limits'' in
    eq-natural-transformations-from-components funext (A → C) (B'' → C)
      right-horizontal-source right-horizontal-target
      (vertical-comp-nat-trans (A → C) (\ _ → B'' → C) (\ _ → segal-functors)
        right-horizontal-source right-horizontal-middle right-horizontal-target right-horizontal-first right-horizontal-second)
      outer
      (\ F →
        let F' : A' → C := \ a → F (f a) in
        let F'' : A'' → C := \ a → F' (k a) in
        let R : B → C := pointwise-right-kan A B C u limits F in
        let R' : B' → C := pointwise-right-kan A' B' C u' limits' F' in
        let R'' : B'' → C := right-horizontal-target F in
        let G : B' → C := \ b → R (g b) in
        let G'' : B'' → C := right-horizontal-source F in
        let mid : B'' → C := right-horizontal-middle F in
        let alpha : hom (B' → C) G R' :=
          right-beck-chevalley-component A A' B B' u u' f g square C funext segal-C segal-B' limits limits' F in
        let beta : hom (B'' → C) mid R'' := \ t → right-horizontal-second t F in
        let delta : hom (B'' → C) G'' R'' :=
          comp-is-segal (B'' → C) segal-functors G'' mid R'' (\ t → right-horizontal-first t F) beta in
        let result : hom (B'' → C) G'' R'' := \ t → outer t F in
        let T : U := hom (B'' → C) G'' R'' in
        let S : U := hom (A'' → C) (\ a → G'' (u'' a)) F'' in
        let transpose : Equiv T S :=
          equiv-right-kan-hom-to-restriction A'' B'' C u'' funext segal-B'' segal-C limits'' F'' G'' in
        let theta : S := restricted-right-kan-counit A A'' B B'' u u'' (\ a → f (k a)) (\ b → g (h b))
          horizontal-square-path C funext segal-C limits F in
        let same : first transpose delta = theta :=
          eq-natural-transformations-from-components funext A'' C (\ a → G'' (u'' a)) F''
            (first transpose delta) theta
            (\ a →
              let x : B' := u' (k a) in
              let y : B' := h (u'' a) in
              let p : u (f (k a)) = g x := square (k a) in
              let q : x = y := square' a in
              let c : C := F'' a in
              let L : U := hom C (G y) c in
              let α : hom C (G y) (R' y) := \ t → alpha t y in
              let β : hom C (R' y) (R'' (u'' a)) := \ t → beta t (u'' a) in
              let e0 : hom C (R (u (f (k a)))) c :=
                \ t → right-kan-counit A B C u funext segal-C limits F t (f (k a)) in
              let e1 : hom C (R' x) c := \ t → right-kan-counit A' B' C u' funext segal-C limits' F' t (k a) in
              let e2 : hom C (R'' (u'' a)) c :=
                \ t → right-kan-counit A'' B'' C u'' funext segal-C limits'' F'' t a in
              let Q : B → U := \ b → hom C (R b) c in
              let from-x : Q (g x) := transport B Q (u (f (k a))) (g x) p e0 in
              let eps-at-y : hom C (R' y) c := transport B' (\ b → hom C (R' b) c) x y q e1 in
              let pair : hom C (G y) (R'' (u'' a)) := comp-is-segal C segal-C (G y) (R' y) (R'' (u'' a)) α β in
              let start : L := comp-is-segal C segal-C (G y) (R'' (u'' a)) c pair e2 in
              let βe2 : hom C (R' y) c := comp-is-segal C segal-C (R' y) (R'' (u'' a)) c β e2 in
              let αe1 : hom C (G x) c := comp-is-segal C segal-C (G x) (R' x) c (\ t → alpha t x) e1 in
              let transport-Q : Q (g x) → L := \ d → transport B' (\ b → Q (g b)) x y q d in
              let comp-α : hom C (R' y) c → L := comp-is-segal C segal-C (G y) (R' y) c α in
              let comp-e2 : hom C (G y) (R'' (u'' a)) → L :=
                \ d → comp-is-segal C segal-C (G y) (R'' (u'' a)) c d e2 in
              let from-first : αe1 = from-x :=
                right-kan-inverse-transpose-at A' B' C u' funext segal-B' segal-C limits' F' G
                  (restricted-right-kan-counit A A' B B' u u' f g square C funext segal-C limits F) (k a) in
              let from-second : βe2 = eps-at-y :=
                right-kan-inverse-transpose-at A'' B'' C u'' funext segal-B'' segal-C limits'' F'' mid
                  (restricted-right-kan-counit A' A'' B' B'' u' u'' k h square' C funext segal-C limits' F') a in
              let transposed-component : L := \ t → first transpose delta t a in
              let transpose-to-start : transposed-component = start :=
                rev L start (\ t → first transpose delta t a)
                  (concat L start (comp-e2 (\ t → delta t (u'' a))) (\ t → first transpose delta t a)
                    (ap (hom C (G y) (R'' (u'' a))) L pair (\ t → delta t (u'' a)) comp-e2
                      (comp-components-comp-nat-trans-is-segal funext B'' (\ _ → C) (\ _ → segal-C)
                        G'' mid R'' (\ t → right-horizontal-first t F) beta (u'' a)))
                    (right-kan-transpose-at A'' B'' C u'' funext segal-B'' segal-C limits'' F'' G'' delta a)) in
              let on-base : L := transport B Q (g x) (g y) (ap B' B x y g q) from-x in
              triple-concat L (\ t → first transpose delta t a) start (transport-Q from-x) (\ t → theta t a)
                transpose-to-start
                (quadruple-concat L start (comp-α βe2) (comp-α eps-at-y) (transport-Q αe1) (transport-Q from-x)
                  (associative-is-segal extext C segal-C (G y) (R' y) (R'' (u'' a)) c α β e2)
                  (ap (hom C (R' y) c) L βe2 eps-at-y comp-α from-second)
                  (transport-source-composite B' C segal-C G R' alpha c x y q e1)
                  (ap (Q (g x)) L αe1 from-x transport-Q from-first))
                (concat L (transport-Q from-x) on-base (\ t → theta t a)
                  (transport-substitution B' B Q g x y q from-x)
                  (rev L (\ t → theta t a) on-base
                    (transport-concat B Q (u (f (k a))) (g x) (g y) p (ap B' B x y g q) e0)))) in
        eq-from-equivalence-image T S transpose delta result
          (zig-zag-concat S (first transpose delta) theta (first transpose result) same
            (inv-equiv-cancel' T S transpose theta)))

#variable colimits : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)
#variable colimits' : (F : A' → C) → (b : B') →
  colimit (comma-over A' B' u' b) C (left-kan-comma-diagram A' B' C u' F b)
#variable colimits'' : (F : A'' → C) → (b : B'') →
  colimit (comma-over A'' B'' u'' b) C (left-kan-comma-diagram A'' B'' C u'' F b)

#def left-horizontal-source uses (A' A'' u'' f k colimits'')
  : (A → C) → B'' → C
  := \ F → pointwise-left-kan A'' B'' C u'' colimits'' (\ a → F (f (k a)))

#def left-horizontal-middle uses (A' B' u' f h colimits')
  : (A → C) → B'' → C
  := \ F b → pointwise-left-kan A' B' C u' colimits' (\ a → F (f a)) (h b)

#def left-horizontal-target uses (B B' u g h colimits)
  : (A → C) → B'' → C
  := \ F b → pointwise-left-kan A B C u colimits F (g (h b))

#def left-horizontal-first
  uses (A' A'' B' u' u'' f k h square' funext segal-C segal-B'' colimits' colimits'')
  : hom ((A → C) → B'' → C) left-horizontal-source left-horizontal-middle
  :=
    \ t F b → left-beck-chevalley A' A'' B' B'' u' u'' k h square' C funext segal-C segal-B'' colimits' colimits''
      t (\ a → F (f a)) b

#def left-horizontal-second
  uses (A' B B' u u' f g h square funext segal-C segal-B' colimits colimits')
  : hom ((A → C) → B'' → C) left-horizontal-middle left-horizontal-target
  :=
    \ t F b → left-beck-chevalley A A' B B' u u' f g square C funext segal-C segal-B' colimits colimits'
      t F (h b)

#def left-beck-chevalley-horizontal
  uses (A' A'' B B' u u' u'' f g k h square square' funext extext segal-C segal-B' segal-B'' colimits colimits' colimits'')
  : vertical-comp-nat-trans (A → C) (\ _ → B'' → C)
      (\ _ → is-segal-function-type funext B'' (\ _ → C) (\ _ → segal-C))
      left-horizontal-source left-horizontal-middle left-horizontal-target
      left-horizontal-first left-horizontal-second
    = left-beck-chevalley A A'' B B'' u u'' (\ a → f (k a)) (\ b → g (h b)) horizontal-square-path
        C funext segal-C segal-B'' colimits colimits''
  :=
    let segal-functors : is-segal (B'' → C) :=
      is-segal-function-type funext B'' (\ _ → C) (\ _ → segal-C) in
    let outer : hom ((A → C) → B'' → C) left-horizontal-source left-horizontal-target :=
      left-beck-chevalley A A'' B B'' u u'' (\ a → f (k a)) (\ b → g (h b)) horizontal-square-path
        C funext segal-C segal-B'' colimits colimits'' in
    eq-natural-transformations-from-components funext (A → C) (B'' → C)
      left-horizontal-source left-horizontal-target
      (vertical-comp-nat-trans (A → C) (\ _ → B'' → C) (\ _ → segal-functors)
        left-horizontal-source left-horizontal-middle left-horizontal-target left-horizontal-first left-horizontal-second)
      outer
      (\ F →
        let F' : A' → C := \ a → F (f a) in
        let F'' : A'' → C := \ a → F' (k a) in
        let L : B → C := pointwise-left-kan A B C u colimits F in
        let L' : B' → C := pointwise-left-kan A' B' C u' colimits' F' in
        let L'' : B'' → C := left-horizontal-source F in
        let G : B' → C := \ b → L (g b) in
        let G'' : B'' → C := left-horizontal-target F in
        let mid : B'' → C := left-horizontal-middle F in
        let alpha : hom (B' → C) L' G :=
          left-beck-chevalley-component A A' B B' u u' f g square C funext segal-C segal-B' colimits colimits' F in
        let beta : hom (B'' → C) L'' mid := \ t → left-horizontal-first t F in
        let delta : hom (B'' → C) L'' G'' :=
          comp-is-segal (B'' → C) segal-functors L'' mid G'' beta (\ t → left-horizontal-second t F) in
        let result : hom (B'' → C) L'' G'' := \ t → outer t F in
        let T : U := hom (B'' → C) L'' G'' in
        let S : U := hom (A'' → C) F'' (\ a → G'' (u'' a)) in
        let transpose : Equiv T S :=
          equiv-left-kan-hom-to-restriction A'' B'' C u'' funext segal-B'' segal-C colimits'' F'' G'' in
        let theta : S := restricted-left-kan-unit A A'' B B'' u u'' (\ a → f (k a)) (\ b → g (h b))
          horizontal-square-path C funext segal-C colimits F in
        let same : first transpose delta = theta :=
          eq-natural-transformations-from-components funext A'' C F'' (\ a → G'' (u'' a))
            (first transpose delta) theta
            (\ a →
              let x : B' := u' (k a) in
              let y : B' := h (u'' a) in
              let p : u (f (k a)) = g x := square (k a) in
              let q : x = y := square' a in
              let c : C := F'' a in
              let H : U := hom C c (G y) in
              let α : hom C (L' y) (G y) := \ t → alpha t y in
              let β : hom C (L'' (u'' a)) (L' y) := \ t → beta t (u'' a) in
              let e0 : hom C c (L (u (f (k a)))) :=
                \ t → left-kan-unit A B C u funext segal-C colimits F t (f (k a)) in
              let e1 : hom C c (L' x) := \ t → left-kan-unit A' B' C u' funext segal-C colimits' F' t (k a) in
              let e2 : hom C c (L'' (u'' a)) :=
                \ t → left-kan-unit A'' B'' C u'' funext segal-C colimits'' F'' t a in
              let Q : B → U := \ b → hom C c (L b) in
              let from-x : Q (g x) := transport B Q (u (f (k a))) (g x) p e0 in
              let eta-at-y : hom C c (L' y) := transport B' (\ b → hom C c (L' b)) x y q e1 in
              let pair : hom C (L'' (u'' a)) (G y) := comp-is-segal C segal-C (L'' (u'' a)) (L' y) (G y) β α in
              let start : H := comp-is-segal C segal-C c (L'' (u'' a)) (G y) e2 pair in
              let e2β : hom C c (L' y) := comp-is-segal C segal-C c (L'' (u'' a)) (L' y) e2 β in
              let e1α : hom C c (G x) := comp-is-segal C segal-C c (L' x) (G x) e1 (\ t → alpha t x) in
              let transport-Q : Q (g x) → H := \ d → transport B' (\ b → Q (g b)) x y q d in
              let comp-α : hom C c (L' y) → H := \ d → comp-is-segal C segal-C c (L' y) (G y) d α in
              let comp-e2 : hom C (L'' (u'' a)) (G y) → H := comp-is-segal C segal-C c (L'' (u'' a)) (G y) e2 in
              let from-first : e1α = from-x :=
                left-kan-inverse-transpose-at A' B' C u' funext segal-B' segal-C colimits' F' G
                  (restricted-left-kan-unit A A' B B' u u' f g square C funext segal-C colimits F) (k a) in
              let from-second : e2β = eta-at-y :=
                left-kan-inverse-transpose-at A'' B'' C u'' funext segal-B'' segal-C colimits'' F'' mid
                  (restricted-left-kan-unit A' A'' B' B'' u' u'' k h square' C funext segal-C colimits' F') a in
              let transposed-component : H := \ t → first transpose delta t a in
              let transpose-to-start : transposed-component = start :=
                rev H start (\ t → first transpose delta t a)
                  (concat H start (comp-e2 (\ t → delta t (u'' a))) (\ t → first transpose delta t a)
                    (ap (hom C (L'' (u'' a)) (G y)) H pair (\ t → delta t (u'' a)) comp-e2
                      (comp-components-comp-nat-trans-is-segal funext B'' (\ _ → C) (\ _ → segal-C)
                        L'' mid G'' beta (\ t → left-horizontal-second t F) (u'' a)))
                    (left-kan-transpose-at A'' B'' C u'' funext segal-B'' segal-C colimits'' F'' G'' delta a)) in
              let on-base : H := transport B Q (g x) (g y) (ap B' B x y g q) from-x in
              triple-concat H (\ t → first transpose delta t a) start (transport-Q from-x) (\ t → theta t a)
                transpose-to-start
                (quadruple-concat H start (comp-α e2β) (comp-α eta-at-y) (transport-Q e1α) (transport-Q from-x)
                  (rev-associative-is-segal extext C segal-C c (L'' (u'' a)) (L' y) (G y) e2 β α)
                  (ap (hom C c (L' y)) H e2β eta-at-y comp-α from-second)
                  (transport-target-composite B' C segal-C L' G alpha c x y q e1)
                  (ap (Q (g x)) H e1α from-x transport-Q from-first))
                (concat H (transport-Q from-x) on-base (\ t → theta t a)
                  (transport-substitution B' B Q g x y q from-x)
                  (rev H (\ t → theta t a) on-base
                    (transport-concat B Q (u (f (k a))) (g x) (g y) p (ap B' B x y g q) e0)))) in
        eq-from-equivalence-image T S transpose delta result
          (zig-zag-concat S (first transpose delta) theta (first transpose result) same
            (inv-equiv-cancel' T S transpose theta)))

#end beck-chevalley-horizontal
```
