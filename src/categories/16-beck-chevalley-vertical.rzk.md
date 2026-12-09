# Vertical pasting of Beck–Chevalley comparisons

We consider two squares with consecutive vertical maps $u,v$ and
$u',v'$. One pasting uses the comparison for the outer rectangle and
the other uses the comparisons for the two squares. The comparisons
between a composite of Kan extension functors and the chosen Kan
extension for the composite put both paths in the same hom type.
The right equation transposes both paths through the chosen adjunction
on the primed side. The left equation uses the composite adjunction
on the primed side. Both proofs compare the resulting arrows with
the transported composite of the appropriate units or counits.
The hypotheses are the chosen comma (co)limits, Segalness of the
coefficient and base types as indicated in the declarations, function
extensionality, and extension extensionality for associativity.
For the corresponding mates construction, see
[Gratzer–Weinberger–Buchholtz, v4, §5.5](https://arxiv.org/pdf/2501.13229v4#page=35).

```rzk
#lang rzk-1

#def compose-double-components
  ( X Y C : U)
  ( seg-C : is-segal C)
  ( F G H : X → Y → C)
  ( alpha : hom (X → Y → C) F G)
  ( beta : hom (X → Y → C) G H)
  : hom (X → Y → C) F H
  := \ t x y → comp-is-segal C seg-C (F x y) (G x y) (H x y)
      (\ s → alpha s x y) (\ s → beta s x y) t

#def compose-double-components-is-vertical-comp
  ( funext : FunExt)
  ( X Y C : U)
  ( seg-C : is-segal C)
  ( F G H : X → Y → C)
  ( alpha : hom (X → Y → C) F G)
  ( beta : hom (X → Y → C) G H)
  : compose-double-components X Y C seg-C F G H alpha beta
    = vertical-comp-nat-trans X (\ _ → Y → C)
      (\ _ → is-segal-function-type funext Y (\ _ → C) (\ _ → seg-C)) F G H alpha beta
  :=
    eq-natural-transformations-from-components funext X (Y → C) F H
      (compose-double-components X Y C seg-C F G H alpha beta)
      (vertical-comp-nat-trans X (\ _ → Y → C)
        (\ _ → is-segal-function-type funext Y (\ _ → C) (\ _ → seg-C)) F G H alpha beta)
      (\ x → eq-natural-transformations-from-components funext Y C (F x) (H x)
        (\ t y → compose-double-components X Y C seg-C F G H alpha beta t x y)
        (comp-is-segal (Y → C) (is-segal-function-type funext Y (\ _ → C) (\ _ → seg-C))
          (F x) (G x) (H x) (\ t → alpha t x) (\ t → beta t x))
        (comp-components-comp-nat-trans-is-segal funext Y (\ _ → C) (\ _ → seg-C)
          (F x) (G x) (H x) (\ t → alpha t x) (\ t → beta t x)))

#section beck-chevalley-vertical

#variables A A' B B' D D' C : U
#variable u : A → B
#variable u' : A' → B'
#variable v : B → D
#variable v' : B' → D'
#variable f : A' → A
#variable g : B' → B
#variable h : D' → D
#variable p : (a : A') → u (f a) = g (u' a)
#variable q : (b : B') → v (g b) = h (v' b)
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-C : is-segal C
#variable seg-B : is-segal B
#variable seg-B' : is-segal B'
#variable seg-D : is-segal D
#variable seg-D' : is-segal D'

#def vertical-square-path uses (A B B' D' u u' v v' f g h p q)
  ( a : A')
  : v (u (f a)) = h (v' (u' a))
  :=
    concat D (v (u (f a))) (v (g (u' a))) (h (v' (u' a)))
      (ap B D (u (f a)) (g (u' a)) v (p a)) (q (u' a))

#variable lim-u : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable lim-u' : (F : A' → C) → (b : B') →
  limit (comma-under A' B' u' b) C (right-kan-comma-diagram A' B' C u' F b)
#variable lim-v : (F : B → C) → (b : D) →
  limit (comma-under B D v b) C (right-kan-comma-diagram B D C v F b)
#variable lim-v' : (F : B' → C) → (b : D') →
  limit (comma-under B' D' v' b) C (right-kan-comma-diagram B' D' C v' F b)
#variable lim-vu : (F : A → C) → (b : D) →
  limit (comma-under A D (\ x → v (u x)) b) C (right-kan-comma-diagram A D C (\ x → v (u x)) F b)
#variable lim-vu' : (F : A' → C) → (b : D') →
  limit (comma-under A' D' (\ x → v' (u' x)) b) C (right-kan-comma-diagram A' D' C (\ x → v' (u' x)) F b)

#def right-vertical-source uses (B D u v h lim-u lim-v)
  : (A → C) → D' → C
  := \ F b → composite-pointwise-right-kan A B D C u v lim-u lim-v F (h b)

#def right-vertical-target uses (A' B' u' v' f lim-vu')
  : (A → C) → D' → C
  := \ F → pointwise-right-kan A' D' C (\ x → v' (u' x)) lim-vu' (\ a → F (f a))

#def right-vertical-middle-outer uses (B D u v h lim-vu)
  : (A → C) → D' → C
  := \ F b → pointwise-right-kan A D C (\ x → v (u x)) lim-vu F (h b)

#def right-vertical-middle-bottom uses (B B' u v' g lim-u lim-v')
  : (A → C) → D' → C
  := \ F → pointwise-right-kan B' D' C v' lim-v' (\ b → pointwise-right-kan A B C u lim-u F (g b))

#def right-vertical-middle-top uses (A' B' u' v' f lim-u' lim-v')
  : (A → C) → D' → C
  := \ F → composite-pointwise-right-kan A' B' D' C u' v' lim-u' lim-v' (\ a → F (f a))

#def right-vertical-outer-pasting
  uses (A' B B' D u u' v v' f g h p q funext seg-C seg-B seg-D seg-D' lim-u lim-v lim-vu lim-vu')
  : hom ((A → C) → D' → C) right-vertical-source right-vertical-target
  :=
    compose-double-components (A → C) D' C seg-C
      right-vertical-source right-vertical-middle-outer right-vertical-target
      (\ t F b → right-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C lim-u lim-v lim-vu t F (h b))
      (right-beck-chevalley A A' D D' (\ x → v (u x)) (\ x → v' (u' x)) f h vertical-square-path
        C funext seg-C seg-D' lim-vu lim-vu')

#def right-vertical-inner-pasting
  uses (A' B B' D u u' v v' f g h p q funext seg-C seg-B' seg-D' lim-u lim-u' lim-v lim-v' lim-vu')
  : hom ((A → C) → D' → C) right-vertical-source right-vertical-target
  :=
    let bottom : hom ((A → C) → D' → C) right-vertical-source right-vertical-middle-bottom :=
      \ t F → right-beck-chevalley B B' D D' v v' g h q C funext seg-C seg-D' lim-v lim-v'
        t (pointwise-right-kan A B C u lim-u F) in
    let top : hom ((A → C) → D' → C) right-vertical-middle-bottom right-vertical-middle-top :=
      \ t F → pointwise-right-kan B' D' C v' lim-v'
        (right-beck-chevalley A A' B B' u u' f g p C funext seg-C seg-B' lim-u lim-u' t F) in
    let cmp : hom ((A → C) → D' → C) right-vertical-middle-top right-vertical-target :=
      \ t F → right-kan-composite-comparison A' B' D' C u' v' funext seg-B' seg-D' seg-C lim-u' lim-v' lim-vu'
        t (\ a → F (f a)) in
    compose-double-components (A → C) D' C seg-C right-vertical-source right-vertical-middle-top right-vertical-target
      (compose-double-components (A → C) D' C seg-C right-vertical-source right-vertical-middle-bottom
        right-vertical-middle-top bottom top)
      cmp

#def right-beck-chevalley-vertical
  uses (A' B B' D u u' v v' f g h p q funext extext seg-C seg-B seg-B' seg-D seg-D'
    lim-u lim-u' lim-v lim-v' lim-vu lim-vu')
  : right-vertical-outer-pasting = right-vertical-inner-pasting
  :=
    let compose : (x y z : C) → hom C x y → hom C y z → hom C x z := comp-is-segal C seg-C in
    let assoc : (w x y z : C) → (j : hom C w x) → (k : hom C x y) → (l : hom C y z) →
      compose w y z (compose w x y j k) l = compose w x z j (compose x y z k l) :=
      associative-is-segal extext C seg-C in
    let assoc-back : (w x y z : C) → (j : hom C w x) → (k : hom C x y) → (l : hom C y z) →
      compose w x z j (compose x y z k l) = compose w y z (compose w x y j k) l :=
      rev-associative-is-segal extext C seg-C in
    eq-natural-transformations-from-components funext (A → C) (D' → C)
      right-vertical-source right-vertical-target right-vertical-outer-pasting right-vertical-inner-pasting
      (\ F →
        let F' : A' → C := \ a → F (f a) in
        let R : B → C := pointwise-right-kan A B C u lim-u F in
        let S : D → C := pointwise-right-kan B D C v lim-v R in
        let O : D → C := pointwise-right-kan A D C (\ x → v (u x)) lim-vu F in
        let K : D' → C := right-vertical-source F in
        let O' : D' → C := right-vertical-target F in
        let G : B' → C := \ b → R (g b) in
        let R' : B' → C := pointwise-right-kan A' B' C u' lim-u' F' in
        let ran-v' : (B' → C) → D' → C := pointwise-right-kan B' D' C v' lim-v' in
        let S0 : D' → C := ran-v' G in
        let S1 : D' → C := ran-v' R' in
        let alpha : hom (B' → C) G R' :=
          right-beck-chevalley-component A A' B B' u u' f g p C funext seg-C seg-B' lim-u lim-u' F in
        let beta : hom (D' → C) K S0 :=
          right-beck-chevalley-component B B' D D' v v' g h q C funext seg-C seg-D' lim-v lim-v' R in
        let gamma : hom (D' → C) S0 S1 := ap-hom (B' → C) (D' → C) ran-v' G R' alpha in
        let kappa : hom (D → C) S O :=
          \ t → right-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C lim-u lim-v lim-vu t F in
        let kappa' : hom (D' → C) S1 O' :=
          \ t → right-kan-composite-comparison A' B' D' C u' v' funext seg-B' seg-D' seg-C lim-u' lim-v' lim-vu' t F' in
        let rho : hom (D' → C) (\ b → O (h b)) O' :=
          right-beck-chevalley-component A A' D D' (\ x → v (u x)) (\ x → v' (u' x)) f h vertical-square-path
            C funext seg-C seg-D' lim-vu lim-vu' F in
        let homs : U := hom (D' → C) K O' in
        let restrictions : U := hom (A' → C) (\ a → K (v' (u' a))) F' in
        let outer : homs := \ t → right-vertical-outer-pasting t F in
        let inner : homs := \ t → right-vertical-inner-pasting t F in
        let transpose : Equiv homs restrictions :=
          equiv-right-kan-hom-to-restriction A' D' C (\ x → v' (u' x)) funext seg-D' seg-C lim-vu' F' K in
        let same-transposes : first transpose outer = first transpose inner :=
          eq-natural-transformations-from-components funext A' C (\ a → K (v' (u' a))) F'
            (first transpose outer) (first transpose inner)
            (\ a →
              let b : B' := u' a in
              let d : D' := v' b in
              let x : B := u (f a) in
              let y : B := g b in
              let c : C := F' a in
              let W0 : C := K d in
              let W1 : C := O (h d) in
              let W2 : C := O' d in
              let X0 : C := S0 d in
              let X1 : C := S1 d in
              let Y0 : C := G b in
              let Y1 : C := R' b in
              let J : U := hom C W0 c in
              let α : hom C Y0 Y1 := \ t → alpha t b in
              let β : hom C W0 X0 := \ t → beta t d in
              let γ : hom C X0 X1 := \ t → gamma t d in
              let κ : hom C W0 W1 := \ t → kappa t (h d) in
              let κ' : hom C X1 W2 := \ t → kappa' t d in
              let ρ : hom C W1 W2 := \ t → rho t d in
              let ew : hom C W2 c :=
                \ t → right-kan-counit A' D' C (\ z → v' (u' z)) funext seg-C lim-vu' F' t a in
              let e0 : hom C (O (v x)) c :=
                \ t → right-kan-counit A D C (\ z → v (u z)) funext seg-C lim-vu F t (f a) in
              let eu : hom C (R x) c := \ t → right-kan-counit A B C u funext seg-C lim-u F t (f a) in
              let ev : (z : B) → hom C (S (v z)) (R z) := \ z t → right-kan-counit B D C v funext seg-C lim-v R t z in
              let eu' : hom C Y1 c := \ t → right-kan-counit A' B' C u' funext seg-C lim-u' F' t a in
              let ev0 : hom C X0 Y0 := \ t → right-kan-counit B' D' C v' funext seg-C lim-v' G t b in
              let ev1 : hom C X1 Y1 := \ t → right-kan-counit B' D' C v' funext seg-C lim-v' R' t b in
              let transport-top : hom C Y0 c :=
                transport B (\ z → hom C (R z) c) x y (p a) eu in
              let transport-bottom : hom C W0 Y0 :=
                transport D (\ z → hom C (S z) Y0) (v y) (h d) (q b) (ev y) in
              let normal : J := compose W0 Y0 c transport-bottom transport-top in
              let ts : hom C W1 c :=
                transport D (\ z → hom C (O z) c) (v x) (h d) (vertical-square-path a) e0 in
              let before : hom C (S (v x)) c := compose (S (v x)) (O (v x)) c (\ t → kappa t (v x)) e0 in
              let transfer : hom C (S (v x)) c → J :=
                \ j → transport D (\ z → hom C (S z) c) (v x) (h d) (vertical-square-path a) j in
              let outer-at : J := \ t → first transpose outer t a in
              let left-start : J := compose W0 W2 c (compose W0 W1 W2 κ ρ) ew in
              let outer-condition : compose W1 W2 c ρ ew = ts :=
                right-kan-inverse-transpose-at A' D' C (\ z → v' (u' z)) funext seg-D' seg-C lim-vu' F' (\ z → O (h z))
                  (restricted-right-kan-counit A A' D D' (\ z → v (u z)) (\ z → v' (u' z)) f h vertical-square-path
                    C funext seg-C lim-vu F) a in
              let outer-to-normal : outer-at = normal :=
                quintuple-concat J outer-at left-start
                  (compose W0 W1 c κ (compose W1 W2 c ρ ew))
                  (compose W0 W1 c κ ts) (transfer before) normal
                  (rev J left-start outer-at
                    (right-kan-transpose-at A' D' C (\ z → v' (u' z)) funext seg-D' seg-C lim-vu' F' K outer a))
                  (assoc W0 W1 W2 c κ ρ ew)
                  (ap (hom C W1 c) J (compose W1 W2 c ρ ew) ts (compose W0 W1 c κ) outer-condition)
                  (transport-source-composite D C seg-C S O kappa c (v x) (h d) (vertical-square-path a) e0)
                  (concat J (transfer before) (transfer (compose (S (v x)) (R x) c (ev x) eu)) normal
                    (ap (hom C (S (v x)) c) J before (compose (S (v x)) (R x) c (ev x) eu) transfer
                      (right-kan-composite-comparison-counit A B D C u v funext seg-B seg-D seg-C lim-u lim-v lim-vu F (f a)))
                    (transport-vertical-source-composite B D C seg-C v S R ev c x y (p a) (h d) (q b) eu)) in
              let top-condition : compose Y0 Y1 c α eu' = transport-top :=
                right-kan-inverse-transpose-at A' B' C u' funext seg-B' seg-C lim-u' F' G
                  (restricted-right-kan-counit A A' B B' u u' f g p C funext seg-C lim-u F) a in
              let bottom-condition : compose W0 X0 Y0 β ev0 = transport-bottom :=
                right-kan-inverse-transpose-at B' D' C v' funext seg-D' seg-C lim-v' G K
                  (restricted-right-kan-counit B B' D D' v v' g h q C funext seg-C lim-v R) b in
              let natural :
                compose X0 X1 Y1 γ ev1 = compose X0 Y0 Y1 ev0 α :=
                naturality-nat-trans-is-segal (B' → C) C seg-C (\ P → ran-v' P d) (\ P → P b)
                  (\ t P → right-kan-counit B' D' C v' funext seg-C lim-v' P t b) G R' alpha in
              let join : hom C W0 X1 := compose W0 X0 X1 β γ in
              let j0 : hom C X1 c := compose X1 W2 c κ' ew in
              let j1 : hom C X1 c := compose X1 Y1 c ev1 eu' in
              let j2 : hom C X0 c := compose X0 X1 c γ j1 in
              let j3 : hom C X0 c := compose X0 Y1 c (compose X0 X1 Y1 γ ev1) eu' in
              let j4 : hom C X0 c := compose X0 Y1 c (compose X0 Y0 Y1 ev0 α) eu' in
              let t0 : hom C Y0 c := compose Y0 Y1 c α eu' in
              let j5 : hom C X0 c := compose X0 Y0 c ev0 t0 in
              let inner-at : J := \ t → first transpose inner t a in
              let right-start : J := compose W0 W2 c (compose W0 X1 W2 join κ') ew in
              let inner-to-normal : inner-at = normal :=
                quintuple-concat J inner-at right-start (compose W0 X1 c join j0) (compose W0 X1 c join j1)
                  (compose W0 X0 c β j2) normal
                  (rev J right-start inner-at
                    (right-kan-transpose-at A' D' C (\ z → v' (u' z)) funext seg-D' seg-C lim-vu' F' K inner a))
                  (assoc W0 X1 W2 c join κ' ew)
                  (ap (hom C X1 c) J j0 j1 (compose W0 X1 c join)
                    (right-kan-composite-comparison-counit A' B' D' C u' v' funext seg-B' seg-D' seg-C lim-u' lim-v' lim-vu' F' a))
                  (assoc W0 X0 X1 c β γ j1)
                  (triple-concat J (compose W0 X0 c β j2) (compose W0 X0 c β j5)
                    (compose W0 Y0 c (compose W0 X0 Y0 β ev0) t0) normal
                    (ap (hom C X0 c) J j2 j5 (compose W0 X0 c β)
                      (triple-concat (hom C X0 c) j2 j3 j4 j5
                        (assoc-back X0 X1 Y1 c γ ev1 eu')
                        (ap (hom C X0 Y1) (hom C X0 c) (compose X0 X1 Y1 γ ev1)
                          (compose X0 Y0 Y1 ev0 α) (\ k → compose X0 Y1 c k eu') natural)
                        (assoc X0 Y0 Y1 c ev0 α eu')))
                    (assoc-back W0 X0 Y0 c β ev0 t0)
                    (concat J (compose W0 Y0 c (compose W0 X0 Y0 β ev0) t0) (compose W0 Y0 c transport-bottom t0) normal
                      (ap (hom C W0 Y0) J (compose W0 X0 Y0 β ev0) transport-bottom
                        (\ k → compose W0 Y0 c k t0) bottom-condition)
                      (ap (hom C Y0 c) J t0 transport-top (compose W0 Y0 c transport-bottom) top-condition))) in
              zig-zag-concat J outer-at normal inner-at outer-to-normal inner-to-normal) in
        eq-from-equivalence-image homs restrictions transpose outer inner same-transposes)

#variable colim-u : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)
#variable colim-u' : (F : A' → C) → (b : B') →
  colimit (comma-over A' B' u' b) C (left-kan-comma-diagram A' B' C u' F b)
#variable colim-v : (F : B → C) → (b : D) →
  colimit (comma-over B D v b) C (left-kan-comma-diagram B D C v F b)
#variable colim-v' : (F : B' → C) → (b : D') →
  colimit (comma-over B' D' v' b) C (left-kan-comma-diagram B' D' C v' F b)
#variable colim-vu : (F : A → C) → (b : D) →
  colimit (comma-over A D (\ x → v (u x)) b) C (left-kan-comma-diagram A D C (\ x → v (u x)) F b)
#variable colim-vu' : (F : A' → C) → (b : D') →
  colimit (comma-over A' D' (\ x → v' (u' x)) b) C (left-kan-comma-diagram A' D' C (\ x → v' (u' x)) F b)

#def left-vertical-source uses (A' B' u' v' f colim-u' colim-v')
  : (A → C) → D' → C
  := \ F → composite-pointwise-left-kan A' B' D' C u' v' colim-u' colim-v' (\ a → F (f a))

#def left-vertical-target uses (B D u v h colim-vu)
  : (A → C) → D' → C
  := \ F b → pointwise-left-kan A D C (\ x → v (u x)) colim-vu F (h b)

#def left-vertical-middle-outer uses (A' B' u' v' f colim-vu')
  : (A → C) → D' → C
  := \ F → pointwise-left-kan A' D' C (\ x → v' (u' x)) colim-vu' (\ a → F (f a))

#def left-vertical-middle-top uses (B B' u v' g colim-u colim-v')
  : (A → C) → D' → C
  := \ F → pointwise-left-kan B' D' C v' colim-v' (\ b → pointwise-left-kan A B C u colim-u F (g b))

#def left-vertical-middle-bottom uses (B D u v h colim-u colim-v)
  : (A → C) → D' → C
  := \ F b → composite-pointwise-left-kan A B D C u v colim-u colim-v F (h b)

#def left-vertical-outer-pasting
  uses (A' B B' D u u' v v' f g h p q funext seg-C seg-B' seg-D' colim-u' colim-v' colim-vu colim-vu')
  : hom ((A → C) → D' → C) left-vertical-source left-vertical-target
  :=
    compose-double-components (A → C) D' C seg-C
      left-vertical-source left-vertical-middle-outer left-vertical-target
      (\ t F → left-kan-composite-comparison A' B' D' C u' v' funext seg-B' seg-D' seg-C colim-u' colim-v' colim-vu'
        t (\ a → F (f a)))
      (left-beck-chevalley A A' D D' (\ x → v (u x)) (\ x → v' (u' x)) f h vertical-square-path
        C funext seg-C seg-D' colim-vu colim-vu')

#def left-vertical-inner-pasting
  uses (A' B B' D u u' v v' f g h p q funext seg-C seg-B seg-B' seg-D seg-D' colim-u colim-u' colim-v colim-v' colim-vu)
  : hom ((A → C) → D' → C) left-vertical-source left-vertical-target
  :=
    let top : hom ((A → C) → D' → C) left-vertical-source left-vertical-middle-top :=
      \ t F → pointwise-left-kan B' D' C v' colim-v'
        (left-beck-chevalley A A' B B' u u' f g p C funext seg-C seg-B' colim-u colim-u' t F) in
    let bottom : hom ((A → C) → D' → C) left-vertical-middle-top left-vertical-middle-bottom :=
      \ t F → left-beck-chevalley B B' D D' v v' g h q C funext seg-C seg-D' colim-v colim-v'
        t (pointwise-left-kan A B C u colim-u F) in
    let cmp : hom ((A → C) → D' → C) left-vertical-middle-bottom left-vertical-target :=
      \ t F b → left-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C colim-u colim-v colim-vu t F (h b) in
    compose-double-components (A → C) D' C seg-C left-vertical-source left-vertical-middle-bottom left-vertical-target
      (compose-double-components (A → C) D' C seg-C left-vertical-source left-vertical-middle-top
        left-vertical-middle-bottom top bottom)
      cmp

#def left-beck-chevalley-vertical
  uses (A' B B' D u u' v v' f g h p q funext extext seg-C seg-B seg-B' seg-D seg-D'
    colim-u colim-u' colim-v colim-v' colim-vu colim-vu')
  : left-vertical-outer-pasting = left-vertical-inner-pasting
  :=
    let compose : (x y z : C) → hom C x y → hom C y z → hom C x z := comp-is-segal C seg-C in
    let assoc : (w x y z : C) → (j : hom C w x) → (k : hom C x y) → (l : hom C y z) →
      compose w y z (compose w x y j k) l = compose w x z j (compose x y z k l) :=
      associative-is-segal extext C seg-C in
    let assoc-back : (w x y z : C) → (j : hom C w x) → (k : hom C x y) → (l : hom C y z) →
      compose w x z j (compose x y z k l) = compose w y z (compose w x y j k) l :=
      rev-associative-is-segal extext C seg-C in
    eq-natural-transformations-from-components funext (A → C) (D' → C)
      left-vertical-source left-vertical-target left-vertical-outer-pasting left-vertical-inner-pasting
      (\ F →
        let F' : A' → C := \ a → F (f a) in
        let R : B → C := pointwise-left-kan A B C u colim-u F in
        let S : D → C := pointwise-left-kan B D C v colim-v R in
        let O : D → C := pointwise-left-kan A D C (\ x → v (u x)) colim-vu F in
        let K : D' → C := left-vertical-target F in
        let O' : D' → C := left-vertical-middle-outer F in
        let G : B' → C := \ b → R (g b) in
        let R' : B' → C := pointwise-left-kan A' B' C u' colim-u' F' in
        let lan-v' : (B' → C) → D' → C := pointwise-left-kan B' D' C v' colim-v' in
        let S0 : D' → C := lan-v' G in
        let S1 : D' → C := lan-v' R' in
        let alpha : hom (B' → C) R' G :=
          left-beck-chevalley-component A A' B B' u u' f g p C funext seg-C seg-B' colim-u colim-u' F in
        let beta : hom (D' → C) S0 (\ d → S (h d)) :=
          left-beck-chevalley-component B B' D D' v v' g h q C funext seg-C seg-D' colim-v colim-v' R in
        let gamma : hom (D' → C) S1 S0 := ap-hom (B' → C) (D' → C) lan-v' R' G alpha in
        let kappa : hom (D → C) S O :=
          \ t → left-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C colim-u colim-v colim-vu t F in
        let kappa' : hom (D' → C) S1 O' :=
          \ t → left-kan-composite-comparison A' B' D' C u' v' funext seg-B' seg-D' seg-C colim-u' colim-v' colim-vu' t F' in
        let rho : hom (D' → C) O' K :=
          left-beck-chevalley-component A A' D D' (\ x → v (u x)) (\ x → v' (u' x)) f h vertical-square-path
            C funext seg-C seg-D' colim-vu colim-vu' F in
        let homs : U := hom (D' → C) S1 K in
        let restrictions : U := hom (A' → C) F' (\ a → K (v' (u' a))) in
        let outer : homs := \ t → left-vertical-outer-pasting t F in
        let inner : homs := \ t → left-vertical-inner-pasting t F in
        let transpose : Equiv homs restrictions :=
          is-transposing-adj-composite-pointwise-left-kan A' B' D' C u' v'
            funext seg-B' seg-D' seg-C colim-u' colim-v' F' K in
        let same-transposes : first transpose outer = first transpose inner :=
          eq-natural-transformations-from-components funext A' C F' (\ a → K (v' (u' a)))
            (first transpose outer) (first transpose inner)
            (\ a →
              let b : B' := u' a in
              let d : D' := v' b in
              let x : B := u (f a) in
              let y : B := g b in
              let c : C := F' a in
              let W0 : C := S1 d in
              let W1 : C := O' d in
              let W2 : C := K d in
              let X0 : C := S0 d in
              let X1 : C := S (h d) in
              let Y0 : C := R' b in
              let Y1 : C := G b in
              let J : U := hom C c W2 in
              let α : hom C Y0 Y1 := \ t → alpha t b in
              let β : hom C X0 X1 := \ t → beta t d in
              let γ : hom C W0 X0 := \ t → gamma t d in
              let κ : hom C X1 W2 := \ t → kappa t (h d) in
              let κ' : hom C W0 W1 := \ t → kappa' t d in
              let ρ : hom C W1 W2 := \ t → rho t d in
              let eta-O' : hom C c W1 :=
                \ t → left-kan-unit A' D' C (\ z → v' (u' z)) funext seg-C colim-vu' F' t a in
              let e0 : hom C c (O (v x)) := \ t → left-kan-unit A D C (\ z → v (u z)) funext seg-C colim-vu F t (f a) in
              let eu : hom C c (R x) := \ t → left-kan-unit A B C u funext seg-C colim-u F t (f a) in
              let ev : (z : B) → hom C (R z) (S (v z)) := \ z t → left-kan-unit B D C v funext seg-C colim-v R t z in
              let eu' : hom C c Y0 := \ t → left-kan-unit A' B' C u' funext seg-C colim-u' F' t a in
              let ev0 : hom C Y0 W0 := \ t → left-kan-unit B' D' C v' funext seg-C colim-v' R' t b in
              let ev1 : hom C Y1 X0 := \ t → left-kan-unit B' D' C v' funext seg-C colim-v' G t b in
              let joined-unit : hom C c W0 := compose c Y0 W0 eu' ev0 in
              let transport-top : hom C c Y1 :=
                transport B (\ z → hom C c (R z)) x y (p a) eu in
              let transport-bottom : hom C Y1 X1 :=
                transport D (\ z → hom C Y1 (S z)) (v y) (h d) (q b) (ev y) in
              let normal : J :=
                transport D (\ z → hom C c (O z)) (v x) (h d) (vertical-square-path a) e0 in
              let top-condition : compose c Y0 Y1 eu' α = transport-top :=
                left-kan-inverse-transpose-at A' B' C u' funext seg-B' seg-C colim-u' F' G
                  (restricted-left-kan-unit A A' B B' u u' f g p C funext seg-C colim-u F) a in
              let bottom-condition : compose Y1 X0 X1 ev1 β = transport-bottom :=
                left-kan-inverse-transpose-at B' D' C v' funext seg-D' seg-C colim-v' G (\ z → S (h z))
                  (restricted-left-kan-unit B B' D D' v v' g h q C funext seg-C colim-v R) b in
              let natural : compose Y0 W0 X0 ev0 γ = compose Y0 Y1 X0 α ev1 :=
                rev (hom C Y0 X0) (compose Y0 Y1 X0 α ev1) (compose Y0 W0 X0 ev0 γ)
                  (naturality-nat-trans-is-segal (B' → C) C seg-C (\ P → P b) (\ P → lan-v' P d)
                    (\ t P → left-kan-unit B' D' C v' funext seg-C colim-v' P t b) R' G alpha) in
              let outer-at : J := \ t → first transpose outer t a in
              let outer-start : J := compose c W0 W2 joined-unit (compose W0 W1 W2 κ' ρ) in
              let outer-to-normal : outer-at = normal :=
                quadruple-concat J outer-at outer-start (compose c W1 W2 (compose c W0 W1 joined-unit κ') ρ)
                  (compose c W1 W2 eta-O' ρ) normal
                  (rev J outer-start outer-at
                    (left-kan-composite-transpose-at A' B' D' C u' v' funext seg-B' seg-D' seg-C colim-u' colim-v' F' K outer a))
                  (assoc-back c W0 W1 W2 joined-unit κ' ρ)
                  (ap (hom C c W1) J (compose c W0 W1 joined-unit κ') eta-O' (\ j → compose c W1 W2 j ρ)
                    (left-kan-composite-comparison-unit A' B' D' C u' v' funext seg-B' seg-D' seg-C colim-u' colim-v' colim-vu' F' a))
                  (left-kan-inverse-transpose-at A' D' C (\ z → v' (u' z)) funext seg-D' seg-C colim-vu' F' K
                    (restricted-left-kan-unit A A' D D' (\ z → v (u z)) (\ z → v' (u' z)) f h vertical-square-path
                      C funext seg-C colim-vu F) a) in
              let inner-at : J := \ t → first transpose inner t a in
              let inner-start : J := compose c W0 W2 joined-unit (compose W0 X1 W2 (compose W0 X0 X1 γ β) κ) in
              let path0 : hom C c X1 := compose c W0 X1 joined-unit (compose W0 X0 X1 γ β) in
              let path1 : hom C c X1 := compose c X0 X1 (compose c W0 X0 joined-unit γ) β in
              let path2 : hom C c X1 := compose c X0 X1 (compose c Y0 X0 eu' (compose Y0 W0 X0 ev0 γ)) β in
              let path3 : hom C c X1 := compose c X0 X1 (compose c Y0 X0 eu' (compose Y0 Y1 X0 α ev1)) β in
              let path4 : hom C c X1 := compose c X0 X1 (compose c Y1 X0 (compose c Y0 Y1 eu' α) ev1) β in
              let path5 : hom C c X1 := compose c Y1 X1 (compose c Y0 Y1 eu' α) (compose Y1 X0 X1 ev1 β) in
              let transport-join : hom C c X1 := compose c Y1 X1 transport-top transport-bottom in
              let inner-path : path0 = transport-join :=
                quadruple-concat (hom C c X1) path0 path1 path2 path3 transport-join
                  (assoc-back c W0 X0 X1 joined-unit γ β)
                  (ap (hom C c X0) (hom C c X1) (compose c W0 X0 joined-unit γ)
                    (compose c Y0 X0 eu' (compose Y0 W0 X0 ev0 γ)) (\ z → compose c X0 X1 z β)
                    (assoc c Y0 W0 X0 eu' ev0 γ))
                  (ap (hom C Y0 X0) (hom C c X1) (compose Y0 W0 X0 ev0 γ) (compose Y0 Y1 X0 α ev1)
                    (\ z → compose c X0 X1 (compose c Y0 X0 eu' z) β) natural)
                  (quadruple-concat (hom C c X1) path3 path4 path5
                    (compose c Y1 X1 transport-top (compose Y1 X0 X1 ev1 β)) transport-join
                    (ap (hom C c X0) (hom C c X1) (compose c Y0 X0 eu' (compose Y0 Y1 X0 α ev1))
                      (compose c Y1 X0 (compose c Y0 Y1 eu' α) ev1) (\ z → compose c X0 X1 z β)
                      (assoc-back c Y0 Y1 X0 eu' α ev1))
                    (assoc c Y1 X0 X1 (compose c Y0 Y1 eu' α) ev1 β)
                    (ap (hom C c Y1) (hom C c X1) (compose c Y0 Y1 eu' α) transport-top
                      (\ z → compose c Y1 X1 z (compose Y1 X0 X1 ev1 β)) top-condition)
                    (ap (hom C Y1 X1) (hom C c X1) (compose Y1 X0 X1 ev1 β) transport-bottom
                      (compose c Y1 X1 transport-top) bottom-condition)) in
              let step : hom C c (S (v x)) := compose c (R x) (S (v x)) eu (ev x) in
              let transfer : hom C c (O (v x)) → J :=
                \ j → transport D (\ z → hom C c (O z)) (v x) (h d) (vertical-square-path a) j in
              let from-transport : hom C c X1 :=
                transport D (\ z → hom C c (S z)) (v x) (h d) (vertical-square-path a) step in
              let inner-to-normal : inner-at = normal :=
                quintuple-concat J inner-at inner-start (compose c X1 W2 path0 κ)
                  (compose c X1 W2 transport-join κ) (compose c X1 W2 from-transport κ) normal
                  (rev J inner-start inner-at
                    (left-kan-composite-transpose-at A' B' D' C u' v' funext seg-B' seg-D' seg-C colim-u' colim-v' F' K inner a))
                  (assoc-back c W0 X1 W2 joined-unit (compose W0 X0 X1 γ β) κ)
                  (ap (hom C c X1) J path0 transport-join (\ z → compose c X1 W2 z κ) inner-path)
                  (ap (hom C c X1) J transport-join from-transport (\ z → compose c X1 W2 z κ)
                    (rev (hom C c X1) from-transport transport-join
                      (transport-vertical-target-composite B D C seg-C v S R ev c x y (p a) (h d) (q b) eu)))
                  (concat J (compose c X1 W2 from-transport κ)
                    (transfer (compose c (S (v x)) (O (v x)) step (\ t → kappa t (v x)))) normal
                    (transport-target-composite D C seg-C S O kappa c (v x) (h d) (vertical-square-path a) step)
                    (ap (hom C c (O (v x))) J (compose c (S (v x)) (O (v x)) step (\ t → kappa t (v x))) e0 transfer
                      (left-kan-composite-comparison-unit A B D C u v funext seg-B seg-D seg-C colim-u colim-v colim-vu F (f a)))) in
              zig-zag-concat J outer-at normal inner-at outer-to-normal inner-to-normal) in
        eq-from-equivalence-image homs restrictions transpose outer inner same-transposes)

#end beck-chevalley-vertical
```
