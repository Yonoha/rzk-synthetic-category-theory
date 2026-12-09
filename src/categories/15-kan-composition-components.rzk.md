# Components of composite Kan adjunctions

The binary comparison intertwines the unit or counit for the chosen
adjunction with the corresponding sequence for the composite. The
component equations below are used to compare pastings of
Beck–Chevalley transformations.

```rzk
#lang rzk-1

#def inverse-of-inverse-equiv-at
  ( X Y : U)
  ( e : Equiv X Y)
  ( x : X)
  : first (inv-equiv Y X (inv-equiv X Y e)) x = first e x
  :=
    let e' : Equiv Y X := inv-equiv X Y e in
    let y : Y := first (inv-equiv Y X e') x in
    let y' : Y := first e x in
    eq-from-equivalence-image Y X e' y y'
      (zig-zag-concat X (first e' y) x (first e' y')
        (inv-equiv-cancel' Y X e' x) (inv-equiv-cancel X Y e x))

#def pointwise-right-kan-adjunction-counit
  ( A B C : U)
  ( u : A → B)
  ( funext : FunExt)
  ( seg-B : is-segal B)
  ( seg-C : is-segal C)
  ( limits : (F : A → C) → (b : B) →
    limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b))
  ( F : A → C)
  : transposing-counit-component (B → C) (A → C)
      (right-kan-precompose A B C u) (pointwise-right-kan A B C u limits)
      (is-transposing-adj-pointwise-right-kan A B C u funext seg-B seg-C limits) F
    = right-kan-counit A B C u funext seg-C limits F
  :=
    let R : B → C := pointwise-right-kan A B C u limits F in
    inverse-of-inverse-equiv-at (hom (B → C) R R)
      (hom (A → C) (right-kan-precompose A B C u R) F)
      (equiv-right-kan-hom-to-restriction A B C u funext seg-B seg-C limits F R) (id-hom (B → C) R)

#section kan-composition-components

#variables A B D C : U
#variable u : A → B
#variable v : B → D
#variable funext : FunExt
#variable seg-B : is-segal B
#variable seg-D : is-segal D
#variable seg-C : is-segal C
#variable limits-u : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable limits-v : (G : B → C) → (d : D) →
  limit (comma-under B D v d) C (right-kan-comma-diagram B D C v G d)
#variable limits-vu : (F : A → C) → (d : D) →
  limit (comma-under A D (\ a → v (u a)) d) C (right-kan-comma-diagram A D C (\ a → v (u a)) F d)

#def right-kan-composite-comparison-counit
  uses (B u v funext seg-B seg-D seg-C limits-u limits-v limits-vu)
  ( F : A → C)
  ( a : A)
  : comp-is-segal C seg-C
      (composite-pointwise-right-kan A B D C u v limits-u limits-v F (v (u a)))
      (pointwise-right-kan A D C (\ x → v (u x)) limits-vu F (v (u a))) (F a)
      (\ t → right-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C limits-u limits-v limits-vu
        t F (v (u a)))
      (\ t → right-kan-counit A D C (\ x → v (u x)) funext seg-C limits-vu F t a)
    = comp-is-segal C seg-C
      (composite-pointwise-right-kan A B D C u v limits-u limits-v F (v (u a)))
      (pointwise-right-kan A B C u limits-u F (u a)) (F a)
      (\ t → right-kan-counit B D C v funext seg-C limits-v (pointwise-right-kan A B C u limits-u F) t (u a))
      (\ t → right-kan-counit A B C u funext seg-C limits-u F t a)
  :=
    let pre-u : (B → C) → A → C := right-kan-precompose A B C u in
    let pre-v : (D → C) → B → C := right-kan-precompose B D C v in
    let pre-vu : (D → C) → A → C := right-kan-precompose A D C (\ x → v (u x)) in
    let R : (A → C) → B → C := pointwise-right-kan A B C u limits-u in
    let S : (B → C) → D → C := pointwise-right-kan B D C v limits-v in
    let RS : (A → C) → D → C := \ F' → S (R F') in
    let O : (A → C) → D → C := pointwise-right-kan A D C (\ x → v (u x)) limits-vu in
    let adj-R : is-transposing-adj (B → C) (A → C) pre-u R :=
      is-transposing-adj-pointwise-right-kan A B C u funext seg-B seg-C limits-u in
    let adj-S : is-transposing-adj (D → C) (B → C) pre-v S :=
      is-transposing-adj-pointwise-right-kan B D C v funext seg-D seg-C limits-v in
    let adj-RS : is-transposing-adj (D → C) (A → C) pre-vu RS :=
      is-transposing-adj-composite (D → C) (B → C) (A → C) pre-v S pre-u R adj-S adj-R in
    let adj-O : is-transposing-adj (D → C) (A → C) pre-vu O :=
      is-transposing-adj-pointwise-right-kan A D C (\ x → v (u x)) funext seg-D seg-C limits-vu in
    let seg-Af : is-segal (A → C) := is-segal-function-type funext A (\ _ → C) (\ _ → seg-C) in
    let seg-Bf : is-segal (B → C) := is-segal-function-type funext B (\ _ → C) (\ _ → seg-C) in
    let seg-Df : is-segal (D → C) := is-segal-function-type funext D (\ _ → C) (\ _ → seg-C) in
    let G : A → C := pre-vu (RS F) in
    let H : A → C := pre-vu (O F) in
    let J : A → C := pre-u (R F) in
    let cmp : hom (A → C) G H := ap-hom (D → C) (A → C) pre-vu (RS F) (O F)
      (right-adjoint-comparison-component (D → C) (A → C) pre-vu RS O adj-RS adj-O F) in
    let eps-O : hom (A → C) H F := right-kan-counit A D C (\ x → v (u x)) funext seg-C limits-vu F in
    let eps-o : hom (A → C) H F := transposing-counit-component (D → C) (A → C) pre-vu O adj-O F in
    let eps-r : hom (A → C) J F := transposing-counit-component (B → C) (A → C) pre-u R adj-R F in
    let eps-s : hom (B → C) (pre-v (RS F)) (R F) :=
      transposing-counit-component (D → C) (B → C) pre-v S adj-S (R F) in
    let transformations : U := hom (A → C) G F in
    let K : U := hom C (G a) (F a) in
    let ev : transformations → K := \ z t → z t a in
    let after : hom (A → C) H F → transformations := comp-is-segal (A → C) seg-Af G H F cmp in
    let join : transformations := comp-is-segal (A → C) seg-Af G J F
      (ap-hom (B → C) (A → C) pre-u (pre-v (RS F)) (R F) eps-s) eps-r in
    let join-at : K := comp-is-segal C seg-C (G a) (J a) (F a) (\ t → eps-s t (u a)) (\ t → eps-r t a) in
    let start : K := comp-is-segal C seg-C (G a) (H a) (F a) (\ t → cmp t a) (\ t → eps-O t a) in
    let target : K := comp-is-segal C seg-C (G a) (J a) (F a)
      (\ t → right-kan-counit B D C v funext seg-C limits-v (R F) t (u a))
      (\ t → right-kan-counit A B C u funext seg-C limits-u F t a) in
    let match-counits : after eps-O = join :=
      triple-concat transformations (after eps-O) (after eps-o)
        (transposing-counit-component (D → C) (A → C) pre-vu RS adj-RS F) join
        (ap (hom (A → C) H F) transformations eps-O eps-o after
          (rev (hom (A → C) H F) eps-o eps-O
            (pointwise-right-kan-adjunction-counit A D C (\ x → v (u x)) funext seg-D seg-C limits-vu F)))
        (right-adjoint-comparison-preserves-counit (D → C) (A → C) pre-vu seg-Df seg-Af RS O adj-RS adj-O F)
        (rev transformations join (transposing-counit-component (D → C) (A → C) pre-vu RS adj-RS F)
          (transposing-counit-of-composite (D → C) (B → C) (A → C) seg-Bf seg-Af pre-v S pre-u R adj-S adj-R F)) in
    quadruple-concat K start (ev (after eps-O)) (ev join) join-at target
      (functors-pres-comp (A → C) C seg-Af seg-C (\ K' → K' a) G H F cmp eps-O)
      (ap transformations K (after eps-O) join ev match-counits)
      (rev K join-at (ev join)
        (functors-pres-comp (A → C) C seg-Af seg-C (\ K' → K' a) G J F
          (ap-hom (B → C) (A → C) pre-u (pre-v (RS F)) (R F) eps-s) eps-r))
      (concat K join-at
        (comp-is-segal C seg-C (G a) (J a) (F a)
          (\ t → right-kan-counit B D C v funext seg-C limits-v (R F) t (u a)) (\ t → eps-r t a)) target
        (ap (hom (B → C) (pre-v (RS F)) (R F)) K eps-s
          (right-kan-counit B D C v funext seg-C limits-v (R F))
          (\ d → comp-is-segal C seg-C (G a) (J a) (F a) (\ t → d t (u a)) (\ t → eps-r t a))
          (pointwise-right-kan-adjunction-counit B D C v funext seg-D seg-C limits-v (R F)))
        (ap (hom (A → C) J F) K eps-r (right-kan-counit A B C u funext seg-C limits-u F)
          (\ d → comp-is-segal C seg-C (G a) (J a) (F a)
            (\ t → right-kan-counit B D C v funext seg-C limits-v (R F) t (u a)) (\ t → d t a))
          (pointwise-right-kan-adjunction-counit A B C u funext seg-B seg-C limits-u F)))

#variable colimits-u : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)
#variable colimits-v : (G : B → C) → (d : D) →
  colimit (comma-over B D v d) C (left-kan-comma-diagram B D C v G d)
#variable colimits-vu : (F : A → C) → (d : D) →
  colimit (comma-over A D (\ a → v (u a)) d) C (left-kan-comma-diagram A D C (\ a → v (u a)) F d)

#def left-kan-composite-comparison-unit
  uses (B u v funext seg-B seg-D seg-C colimits-u colimits-v colimits-vu)
  ( F : A → C)
  ( a : A)
  : comp-is-segal C seg-C (F a)
      (composite-pointwise-left-kan A B D C u v colimits-u colimits-v F (v (u a)))
      (pointwise-left-kan A D C (\ x → v (u x)) colimits-vu F (v (u a)))
      (comp-is-segal C seg-C (F a) (pointwise-left-kan A B C u colimits-u F (u a))
        (composite-pointwise-left-kan A B D C u v colimits-u colimits-v F (v (u a)))
        (\ t → left-kan-unit A B C u funext seg-C colimits-u F t a)
        (\ t → left-kan-unit B D C v funext seg-C colimits-v (pointwise-left-kan A B C u colimits-u F) t (u a)))
      (\ t → left-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C colimits-u colimits-v colimits-vu
        t F (v (u a)))
    = (\ t → left-kan-unit A D C (\ x → v (u x)) funext seg-C colimits-vu F t a)
  :=
    let pre-u : (B → C) → A → C := right-kan-precompose A B C u in
    let pre-v : (D → C) → B → C := right-kan-precompose B D C v in
    let pre-vu : (D → C) → A → C := right-kan-precompose A D C (\ x → v (u x)) in
    let L : (A → C) → B → C := pointwise-left-kan A B C u colimits-u in
    let M : (B → C) → D → C := pointwise-left-kan B D C v colimits-v in
    let LM : (A → C) → D → C := \ F' → M (L F') in
    let O : (A → C) → D → C := pointwise-left-kan A D C (\ x → v (u x)) colimits-vu in
    let adj-L : is-transposing-adj (A → C) (B → C) L pre-u :=
      is-transposing-adj-pointwise-left-kan A B C u funext seg-B seg-C colimits-u in
    let adj-M : is-transposing-adj (B → C) (D → C) M pre-v :=
      is-transposing-adj-pointwise-left-kan B D C v funext seg-D seg-C colimits-v in
    let adj-LM : is-transposing-adj (A → C) (D → C) LM pre-vu :=
      is-transposing-adj-composite (A → C) (B → C) (D → C) L pre-u M pre-v adj-L adj-M in
    let adj-O : is-transposing-adj (A → C) (D → C) O pre-vu :=
      is-transposing-adj-pointwise-left-kan A D C (\ x → v (u x)) funext seg-D seg-C colimits-vu in
    let seg-Af : is-segal (A → C) := is-segal-function-type funext A (\ _ → C) (\ _ → seg-C) in
    let seg-Bf : is-segal (B → C) := is-segal-function-type funext B (\ _ → C) (\ _ → seg-C) in
    let seg-Df : is-segal (D → C) := is-segal-function-type funext D (\ _ → C) (\ _ → seg-C) in
    let G : A → C := pre-vu (LM F) in
    let H : A → C := pre-vu (O F) in
    let J : A → C := pre-u (L F) in
    let cmp : hom (A → C) G H := ap-hom (D → C) (A → C) pre-vu (LM F) (O F)
      (left-adjoint-comparison-component (A → C) (D → C) pre-vu LM O adj-LM adj-O F) in
    let eta-O : hom (A → C) F H := left-kan-unit A D C (\ x → v (u x)) funext seg-C colimits-vu F in
    let eta-L : hom (A → C) F J := left-kan-unit A B C u funext seg-C colimits-u F in
    let eta-M : hom (B → C) (L F) (pre-v (LM F)) := left-kan-unit B D C v funext seg-C colimits-v (L F) in
    let joined : hom (A → C) F G := comp-is-segal (A → C) seg-Af F J G eta-L
      (ap-hom (B → C) (A → C) pre-u (L F) (pre-v (LM F)) eta-M) in
    let eta-LM : hom (A → C) F G := transposing-unit-component (A → C) (D → C) LM pre-vu adj-LM F in
    let K : U := hom C (F a) (H a) in
    let J' : U := hom C (F a) (G a) in
    let cmp-at : J' → K := \ z → comp-is-segal C seg-C (F a) (G a) (H a) z (\ t → cmp t a) in
    let join-at : J' := comp-is-segal C seg-C (F a) (J a) (G a) (\ t → eta-L t a) (\ t → eta-M t (u a)) in
    let same-join : join-at = (\ t → eta-LM t a) :=
      concat J' join-at (\ t → joined t a) (\ t → eta-LM t a)
        (functors-pres-comp (A → C) C seg-Af seg-C (\ K' → K' a) F J G eta-L
          (ap-hom (B → C) (A → C) pre-u (L F) (pre-v (LM F)) eta-M))
        (ap (hom (A → C) F G) J' joined eta-LM (\ k t → k t a)
          (transposing-unit-of-composite (A → C) (B → C) (D → C) seg-Af seg-Bf L pre-u M pre-v adj-L adj-M F)) in
    triple-concat K (cmp-at join-at) (cmp-at (\ t → eta-LM t a))
      (\ t → comp-is-segal (A → C) seg-Af F G H eta-LM cmp t a) (\ t → eta-O t a)
      (ap J' K join-at (\ t → eta-LM t a) cmp-at same-join)
      (functors-pres-comp (A → C) C seg-Af seg-C (\ K' → K' a) F G H eta-LM cmp)
      (ap (hom (A → C) F H) K (comp-is-segal (A → C) seg-Af F G H eta-LM cmp) eta-O (\ k t → k t a)
        (left-adjoint-comparison-preserves-unit (A → C) (D → C) pre-vu seg-Af seg-Df LM O adj-LM adj-O F))

#def left-kan-composite-transpose-at
  uses (B u v funext seg-B seg-D seg-C colimits-u colimits-v)
  ( F : A → C)
  ( G : D → C)
  ( alpha : hom (D → C) (composite-pointwise-left-kan A B D C u v colimits-u colimits-v F) G)
  ( a : A)
  : comp-is-segal C seg-C (F a)
      (composite-pointwise-left-kan A B D C u v colimits-u colimits-v F (v (u a))) (G (v (u a)))
      (comp-is-segal C seg-C (F a) (pointwise-left-kan A B C u colimits-u F (u a))
        (composite-pointwise-left-kan A B D C u v colimits-u colimits-v F (v (u a)))
        (\ t → left-kan-unit A B C u funext seg-C colimits-u F t a)
        (\ t → left-kan-unit B D C v funext seg-C colimits-v (pointwise-left-kan A B C u colimits-u F) t (u a)))
      (\ t → alpha t (v (u a)))
    = (\ t → first (is-transposing-adj-composite-pointwise-left-kan A B D C u v
        funext seg-B seg-D seg-C colimits-u colimits-v F G) alpha t a)
  :=
    let pre-u : (B → C) → A → C := right-kan-precompose A B C u in
    let pre-v : (D → C) → B → C := right-kan-precompose B D C v in
    let pre-vu : (D → C) → A → C := right-kan-precompose A D C (\ x → v (u x)) in
    let L : (A → C) → B → C := pointwise-left-kan A B C u colimits-u in
    let M : (B → C) → D → C := pointwise-left-kan B D C v colimits-v in
    let W : (A → C) → D → C := \ F' → M (L F') in
    let adj-L : is-transposing-adj (A → C) (B → C) L pre-u :=
      is-transposing-adj-pointwise-left-kan A B C u funext seg-B seg-C colimits-u in
    let adj-M : is-transposing-adj (B → C) (D → C) M pre-v :=
      is-transposing-adj-pointwise-left-kan B D C v funext seg-D seg-C colimits-v in
    let adj-W : is-transposing-adj (A → C) (D → C) W pre-vu :=
      is-transposing-adj-composite (A → C) (B → C) (D → C) L pre-u M pre-v adj-L adj-M in
    let seg-Af : is-segal (A → C) := is-segal-function-type funext A (\ _ → C) (\ _ → seg-C) in
    let seg-Bf : is-segal (B → C) := is-segal-function-type funext B (\ _ → C) (\ _ → seg-C) in
    let seg-Df : is-segal (D → C) := is-segal-function-type funext D (\ _ → C) (\ _ → seg-C) in
    let H : A → C := pre-vu (W F) in
    let I : A → C := pre-vu G in
    let J : A → C := pre-u (L F) in
    let eta-L : hom (A → C) F J := left-kan-unit A B C u funext seg-C colimits-u F in
    let eta-M : hom (B → C) (L F) (pre-v (W F)) := left-kan-unit B D C v funext seg-C colimits-v (L F) in
    let eta-W : hom (A → C) F H := transposing-unit-component (A → C) (D → C) W pre-vu adj-W F in
    let followed : hom (A → C) H I := ap-hom (D → C) (A → C) pre-vu (W F) G alpha in
    let composed-unit : hom (A → C) F H := comp-is-segal (A → C) seg-Af F J H eta-L
      (ap-hom (B → C) (A → C) pre-u (L F) (pre-v (W F)) eta-M) in
    let join-at : hom C (F a) (H a) := comp-is-segal C seg-C (F a) (J a) (H a)
      (\ t → eta-L t a) (\ t → eta-M t (u a)) in
    let K : U := hom C (F a) (I a) in
    let compose : hom C (F a) (H a) → K := \ k → comp-is-segal C seg-C (F a) (H a) (I a) k (\ t → followed t a) in
    let same-join : join-at = (\ t → eta-W t a) :=
      concat (hom C (F a) (H a)) join-at (\ t → composed-unit t a) (\ t → eta-W t a)
        (functors-pres-comp (A → C) C seg-Af seg-C (\ G' → G' a) F J H eta-L
          (ap-hom (B → C) (A → C) pre-u (L F) (pre-v (W F)) eta-M))
        (ap (hom (A → C) F H) (hom C (F a) (H a)) composed-unit eta-W (\ k t → k t a)
          (transposing-unit-of-composite (A → C) (B → C) (D → C) seg-Af seg-Bf L pre-u M pre-v adj-L adj-M F)) in
    triple-concat K (compose join-at) (compose (\ t → eta-W t a))
      (\ t → comp-is-segal (A → C) seg-Af F H I eta-W followed t a) (\ t → first (adj-W F G) alpha t a)
      (ap (hom C (F a) (H a)) K join-at (\ t → eta-W t a) compose same-join)
      (functors-pres-comp (A → C) C seg-Af seg-C (\ G' → G' a) F H I eta-W followed)
      (ap (hom (A → C) F I) K (comp-is-segal (A → C) seg-Af F H I eta-W followed) (first (adj-W F G) alpha)
        (\ k t → k t a)
        (transposition-by-unit (A → C) (D → C) seg-Af seg-Df W pre-vu adj-W F G alpha))

#end kan-composition-components

#def transport-vertical-source-composite
  ( B D C : U)
  ( seg-C : is-segal C)
  ( v : B → D)
  ( S : D → C)
  ( R : B → C)
  ( eps : (b : B) → hom C (S (v b)) (R b))
  ( c : C)
  ( x y : B)
  ( p : x = y)
  ( z : D)
  ( q : v y = z)
  ( d : hom C (R x) c)
  : transport D (\ i → hom C (S i) c) (v x) z
      (concat D (v x) (v y) z (ap B D x y v p) q)
      (comp-is-segal C seg-C (S (v x)) (R x) c (eps x) d)
    = comp-is-segal C seg-C (S z) (R y) c
      (transport D (\ i → hom C (S i) (R y)) (v y) z q (eps y))
      (transport B (\ b → hom C (R b) c) x y p d)
  :=
    let motive : (y' : B) → (x = y') → (z' : D) → (v y' = z') → U :=
      \ y' p' z' q' →
        transport D (\ i → hom C (S i) c) (v x) z'
          (concat D (v x) (v y') z' (ap B D x y' v p') q')
          (comp-is-segal C seg-C (S (v x)) (R x) c (eps x) d)
        = comp-is-segal C seg-C (S z') (R y') c
          (transport D (\ i → hom C (S i) (R y')) (v y') z' q' (eps y'))
          (transport B (\ b → hom C (R b) c) x y' p' d) in
    ind-path B x (\ y' p' → (z' : D) → (q' : v y' = z') → motive y' p' z' q')
      (\ z' q' → ind-path D (v x) (motive x refl) refl z' q') y p z q

#def transport-vertical-target-composite
  ( B D C : U)
  ( seg-C : is-segal C)
  ( v : B → D)
  ( S : D → C)
  ( R : B → C)
  ( eta : (b : B) → hom C (R b) (S (v b)))
  ( c : C)
  ( x y : B)
  ( p : x = y)
  ( z : D)
  ( q : v y = z)
  ( d : hom C c (R x))
  : transport D (\ i → hom C c (S i)) (v x) z
      (concat D (v x) (v y) z (ap B D x y v p) q)
      (comp-is-segal C seg-C c (R x) (S (v x)) d (eta x))
    = comp-is-segal C seg-C c (R y) (S z)
      (transport B (\ b → hom C c (R b)) x y p d)
      (transport D (\ i → hom C (R y) (S i)) (v y) z q (eta y))
  :=
    let motive : (y' : B) → (x = y') → (z' : D) → (v y' = z') → U :=
      \ y' p' z' q' →
        transport D (\ i → hom C c (S i)) (v x) z'
          (concat D (v x) (v y') z' (ap B D x y' v p') q')
          (comp-is-segal C seg-C c (R x) (S (v x)) d (eta x))
        = comp-is-segal C seg-C c (R y') (S z')
          (transport B (\ b → hom C c (R b)) x y' p' d)
          (transport D (\ i → hom C (R y') (S i)) (v y') z' q' (eta y')) in
    ind-path B x (\ y' p' → (z' : D) → (q' : v y' = z') → motive y' p' z' q')
      (\ z' q' → ind-path D (v x) (motive x refl) refl z' q') y p z q
```
