# Coherence for three-fold Kan composition

The two pastings first compare one of the two adjacent pairs, then
compare with the chosen adjoint for the whole composite. Whiskering
identifies each first map with a comparison of adjunctions. The
two-step comparison is the direct one, and the direct comparison is
independent of the parentheses in the transposition equivalence.

```rzk
#lang rzk-1

#def inverse-equiv-homotopic-at
  ( X Y : U)
  ( e f : Equiv X Y)
  ( same : (x : X) → first e x = first f x)
  ( y : Y)
  : first (inv-equiv X Y e) y = first (inv-equiv X Y f) y
  :=
    let x : X := first (inv-equiv X Y e) y in
    let x' : X := first (inv-equiv X Y f) y in
    eq-from-equivalence-image X Y e x x'
      (zig-zag-concat Y (first e x) y (first e x')
        (inv-equiv-cancel' X Y e y)
        (concat Y (first e x') (first f x') y (same x') (inv-equiv-cancel' X Y f y)))

#section right-triple-comparison

#variables A B C D : U
#variable funext : FunExt
#variable segal-A : is-segal A
#variable segal-B : is-segal B
#variable L : A → B
#variable M : B → C
#variable N : C → D
#variable R : B → A
#variable S : C → B
#variable T : D → C
#variable R01 : C → A
#variable R12 : D → B
#variable R012 : D → A
#variable adj-L : is-transposing-adj A B L R
#variable adj-M : is-transposing-adj B C M S
#variable adj-N : is-transposing-adj C D N T
#variable adj-01 : is-transposing-adj A C (\ a → M (L a)) R01
#variable adj-12 : is-transposing-adj B D (\ b → N (M b)) R12
#variable adj-012 : is-transposing-adj A D (\ a → N (M (L a))) R012

#def right-triple-first-pair uses (B L M R S adj-L adj-M)
  : is-transposing-adj A C (\ a → M (L a)) (\ c → R (S c))
  := is-transposing-adj-composite A B C L R M S adj-L adj-M

#def right-triple-second-pair uses (C M N S T adj-M adj-N)
  : is-transposing-adj B D (\ b → N (M b)) (\ d → S (T d))
  := is-transposing-adj-composite B C D M S N T adj-M adj-N

#def right-triple-whisker-first-pair uses (B C L M R S T R01 adj-L adj-M adj-01)
  : hom (D → A) (\ d → R (S (T d))) (\ d → R01 (T d))
  := \ t d → right-adjoint-comparison A C (\ a → M (L a)) (\ c → R (S c)) R01
      right-triple-first-pair adj-01 t (T d)

#def right-triple-whisker-second-pair uses (B C M N R S T R12 adj-M adj-N adj-12)
  : hom (D → A) (\ d → R (S (T d))) (\ d → R (R12 d))
  := \ t d → R (right-adjoint-comparison B D (\ b → N (M b)) (\ x → S (T x)) R12
      right-triple-second-pair adj-12 t d)

#def right-triple-after-first-pair uses (B C L M N T R01 R012 adj-N adj-01 adj-012)
  : hom (D → A) (\ d → R01 (T d)) R012
  := right-adjoint-comparison A D (\ a → N (M (L a))) (\ d → R01 (T d)) R012
      (is-transposing-adj-composite A C D (\ a → M (L a)) R01 N T adj-01 adj-N) adj-012

#def right-triple-after-second-pair uses (B C L M N R R12 R012 adj-L adj-12 adj-012)
  : hom (D → A) (\ d → R (R12 d)) R012
  := right-adjoint-comparison A D (\ a → N (M (L a))) (\ d → R (R12 d)) R012
      (is-transposing-adj-composite A B D L R (\ b → N (M b)) R12 adj-L adj-12) adj-012

#def right-triple-comparison-coherence
  uses (B C funext segal-A segal-B L M N R S T R01 R12 R012 adj-L adj-M adj-N adj-01 adj-12 adj-012)
  : vertical-comp-nat-trans D (\ _ → A) (\ _ → segal-A)
      (\ d → R (S (T d))) (\ d → R01 (T d)) R012 right-triple-whisker-first-pair right-triple-after-first-pair
    = vertical-comp-nat-trans D (\ _ → A) (\ _ → segal-A)
      (\ d → R (S (T d))) (\ d → R (R12 d)) R012 right-triple-whisker-second-pair right-triple-after-second-pair
  :=
    let L012 : A → D := \ a → N (M (L a)) in
    let start : D → A := \ d → R (S (T d)) in
    let mid-01 : D → A := \ d → R01 (T d) in
    let mid-12 : D → A := \ d → R (R12 d) in
    let first-bracketing : is-transposing-adj A D L012 start :=
      is-transposing-adj-composite A C D (\ a → M (L a)) (\ c → R (S c)) N T right-triple-first-pair adj-N in
    let second-bracketing : is-transposing-adj A D L012 start :=
      is-transposing-adj-composite A B D L R (\ b → N (M b)) (\ d → S (T d)) adj-L right-triple-second-pair in
    let first-mid-adj : is-transposing-adj A D L012 mid-01 :=
      is-transposing-adj-composite A C D (\ a → M (L a)) R01 N T adj-01 adj-N in
    let second-mid-adj : is-transposing-adj A D L012 mid-12 :=
      is-transposing-adj-composite A B D L R (\ b → N (M b)) R12 adj-L adj-12 in
    let route-01 : hom (D → A) start R012 :=
      vertical-comp-nat-trans D (\ _ → A) (\ _ → segal-A)
        start mid-01 R012 right-triple-whisker-first-pair right-triple-after-first-pair in
    let route-12 : hom (D → A) start R012 :=
      vertical-comp-nat-trans D (\ _ → A) (\ _ → segal-A)
        start mid-12 R012 right-triple-whisker-second-pair right-triple-after-second-pair in
    eq-natural-transformations-from-components funext D A start R012 route-01 route-12
      (\ d →
        let X : U := hom A (start d) (R012 d) in
        let direct-01 : X := right-adjoint-comparison-component A D L012 start R012 first-bracketing adj-012 d in
        let direct-12 : X := right-adjoint-comparison-component A D L012 start R012 second-bracketing adj-012 d in
        let whiskered-01 : hom A (start d) (mid-01 d) := \ t → right-triple-whisker-first-pair t d in
        let whiskered-12 : hom A (start d) (mid-12 d) := \ t → right-triple-whisker-second-pair t d in
        let first-01 : hom A (start d) (mid-01 d) :=
          right-adjoint-comparison-component A D L012 start mid-01 first-bracketing first-mid-adj d in
        let first-12 : hom A (start d) (mid-12 d) :=
          right-adjoint-comparison-component A D L012 start mid-12 second-bracketing second-mid-adj d in
        let join-01 : hom A (start d) (mid-01 d) → X :=
          \ f → comp-is-segal A segal-A (start d) (mid-01 d) (R012 d) f (\ t → right-triple-after-first-pair t d) in
        let join-12 : hom A (start d) (mid-12 d) → X :=
          \ f → comp-is-segal A segal-A (start d) (mid-12 d) (R012 d) f (\ t → right-triple-after-second-pair t d) in
        let first-eq : first-01 = whiskered-01 :=
          right-composite-comparison-whisker-input A C D (\ a → M (L a)) N (\ c → R (S c)) R01 T
            right-triple-first-pair adj-01 adj-N d in
        let second-eq : first-12 = whiskered-12 :=
          right-composite-comparison-whisker-output A B D segal-A segal-B L (\ b → N (M b)) R (\ x → S (T x)) R12
            adj-L right-triple-second-pair adj-12 d in
        let from-01 : join-01 whiskered-01 = direct-01 :=
          concat X (join-01 whiskered-01) (join-01 first-01) direct-01
            (ap (hom A (start d) (mid-01 d)) X whiskered-01 first-01 join-01
              (rev (hom A (start d) (mid-01 d)) first-01 whiskered-01 first-eq))
            (right-adjoint-comparison-component-composite A D L012 segal-A start mid-01 R012
              first-bracketing first-mid-adj adj-012 d) in
        let from-12 : join-12 whiskered-12 = direct-12 :=
          concat X (join-12 whiskered-12) (join-12 first-12) direct-12
            (ap (hom A (start d) (mid-12 d)) X whiskered-12 first-12 join-12
              (rev (hom A (start d) (mid-12 d)) first-12 whiskered-12 second-eq))
            (right-adjoint-comparison-component-composite A D L012 segal-A start mid-12 R012
              second-bracketing second-mid-adj adj-012 d) in
        let H : U := hom D (L012 (start d)) d in
        let J : U := hom A (start d) (start d) in
        let e0 : Equiv H J := first-bracketing (start d) d in
        let e1 : Equiv H J := second-bracketing (start d) d in
        let ident : J := id-hom A (start d) in
        let equal-direct : direct-01 = direct-12 :=
          ap H X (first (inv-equiv H J e0) ident) (first (inv-equiv H J e1) ident)
            (first (adj-012 (start d) d)) (inverse-equiv-homotopic-at H J e0 e1 (\ _ → refl) ident) in
        triple-concat X (join-01 whiskered-01) direct-01 direct-12 (join-12 whiskered-12)
          from-01 equal-direct (rev X (join-12 whiskered-12) direct-12 from-12))

#end right-triple-comparison
```

```rzk
#section left-triple-comparison

#variables A B C D : U
#variable funext : FunExt
#variable segal-C : is-segal C
#variable segal-D : is-segal D
#variable L : A → B
#variable M : B → C
#variable N : C → D
#variable R : B → A
#variable S : C → B
#variable T : D → C
#variable L01 : A → C
#variable L12 : B → D
#variable L012 : A → D
#variable adj-L : is-transposing-adj A B L R
#variable adj-M : is-transposing-adj B C M S
#variable adj-N : is-transposing-adj C D N T
#variable adj-01 : is-transposing-adj A C L01 (\ c → R (S c))
#variable adj-12 : is-transposing-adj B D L12 (\ d → S (T d))
#variable adj-012 : is-transposing-adj A D L012 (\ d → R (S (T d)))

#def left-triple-first-pair uses (B L M R S adj-L adj-M)
  : is-transposing-adj A C (\ a → M (L a)) (\ c → R (S c))
  := is-transposing-adj-composite A B C L R M S adj-L adj-M

#def left-triple-second-pair uses (C M N S T adj-M adj-N)
  : is-transposing-adj B D (\ b → N (M b)) (\ d → S (T d))
  := is-transposing-adj-composite B C D M S N T adj-M adj-N

#def left-triple-whisker-first-pair uses (B C L M N R S L01 adj-L adj-M adj-01)
  : hom (A → D) (\ a → N (M (L a))) (\ a → N (L01 a))
  := \ t a → N (left-adjoint-comparison A C (\ c → R (S c)) (\ x → M (L x)) L01
      left-triple-first-pair adj-01 t a)

#def left-triple-whisker-second-pair uses (B C L M N S T L12 adj-M adj-N adj-12)
  : hom (A → D) (\ a → N (M (L a))) (\ a → L12 (L a))
  := \ t a → left-adjoint-comparison B D (\ d → S (T d)) (\ b → N (M b)) L12
      left-triple-second-pair adj-12 t (L a)

#def left-triple-after-first-pair uses (B C N R S T L01 L012 adj-N adj-01 adj-012)
  : hom (A → D) (\ a → N (L01 a)) L012
  := left-adjoint-comparison A D (\ d → R (S (T d))) (\ a → N (L01 a)) L012
      (is-transposing-adj-composite A C D L01 (\ c → R (S c)) N T adj-01 adj-N) adj-012

#def left-triple-after-second-pair uses (B C L R S T L12 L012 adj-L adj-12 adj-012)
  : hom (A → D) (\ a → L12 (L a)) L012
  := left-adjoint-comparison A D (\ d → R (S (T d))) (\ a → L12 (L a)) L012
      (is-transposing-adj-composite A B D L R L12 (\ d → S (T d)) adj-L adj-12) adj-012

#def left-triple-comparison-coherence
  uses (B C funext segal-C segal-D L M N R S T L01 L12 L012 adj-L adj-M adj-N adj-01 adj-12 adj-012)
  : vertical-comp-nat-trans A (\ _ → D) (\ _ → segal-D)
      (\ a → N (M (L a))) (\ a → N (L01 a)) L012 left-triple-whisker-first-pair left-triple-after-first-pair
    = vertical-comp-nat-trans A (\ _ → D) (\ _ → segal-D)
      (\ a → N (M (L a))) (\ a → L12 (L a)) L012 left-triple-whisker-second-pair left-triple-after-second-pair
  :=
    let R012 : D → A := \ d → R (S (T d)) in
    let start : A → D := \ a → N (M (L a)) in
    let mid-01 : A → D := \ a → N (L01 a) in
    let mid-12 : A → D := \ a → L12 (L a) in
    let first-bracketing : is-transposing-adj A D start R012 :=
      is-transposing-adj-composite A C D (\ a → M (L a)) (\ c → R (S c)) N T left-triple-first-pair adj-N in
    let second-bracketing : is-transposing-adj A D start R012 :=
      is-transposing-adj-composite A B D L R (\ b → N (M b)) (\ d → S (T d)) adj-L left-triple-second-pair in
    let first-mid-adj : is-transposing-adj A D mid-01 R012 :=
      is-transposing-adj-composite A C D L01 (\ c → R (S c)) N T adj-01 adj-N in
    let second-mid-adj : is-transposing-adj A D mid-12 R012 :=
      is-transposing-adj-composite A B D L R L12 (\ d → S (T d)) adj-L adj-12 in
    let route-01 : hom (A → D) start L012 :=
      vertical-comp-nat-trans A (\ _ → D) (\ _ → segal-D)
        start mid-01 L012 left-triple-whisker-first-pair left-triple-after-first-pair in
    let route-12 : hom (A → D) start L012 :=
      vertical-comp-nat-trans A (\ _ → D) (\ _ → segal-D)
        start mid-12 L012 left-triple-whisker-second-pair left-triple-after-second-pair in
    eq-natural-transformations-from-components funext A D start L012 route-01 route-12
      (\ a →
        let X : U := hom D (start a) (L012 a) in
        let direct-01 : X := left-adjoint-comparison-component A D R012 start L012 first-bracketing adj-012 a in
        let direct-12 : X := left-adjoint-comparison-component A D R012 start L012 second-bracketing adj-012 a in
        let whiskered-01 : hom D (start a) (mid-01 a) := \ t → left-triple-whisker-first-pair t a in
        let whiskered-12 : hom D (start a) (mid-12 a) := \ t → left-triple-whisker-second-pair t a in
        let first-01 : hom D (start a) (mid-01 a) :=
          left-adjoint-comparison-component A D R012 start mid-01 first-bracketing first-mid-adj a in
        let first-12 : hom D (start a) (mid-12 a) :=
          left-adjoint-comparison-component A D R012 start mid-12 second-bracketing second-mid-adj a in
        let join-01 : hom D (start a) (mid-01 a) → X :=
          \ f → comp-is-segal D segal-D (start a) (mid-01 a) (L012 a) f (\ t → left-triple-after-first-pair t a) in
        let join-12 : hom D (start a) (mid-12 a) → X :=
          \ f → comp-is-segal D segal-D (start a) (mid-12 a) (L012 a) f (\ t → left-triple-after-second-pair t a) in
        let first-eq : first-01 = whiskered-01 :=
          left-composite-comparison-whisker-output A C D segal-C segal-D (\ a' → M (L a')) L01 N
            (\ c → R (S c)) T left-triple-first-pair adj-01 adj-N a in
        let second-eq : first-12 = whiskered-12 :=
          left-composite-comparison-whisker-input A B D L (\ b → N (M b)) L12 R (\ d → S (T d))
            adj-L left-triple-second-pair adj-12 a in
        let from-01 : join-01 whiskered-01 = direct-01 :=
          concat X (join-01 whiskered-01) (join-01 first-01) direct-01
            (ap (hom D (start a) (mid-01 a)) X whiskered-01 first-01 join-01
              (rev (hom D (start a) (mid-01 a)) first-01 whiskered-01 first-eq))
            (left-adjoint-comparison-component-composite A D R012 segal-D start mid-01 L012
              first-bracketing first-mid-adj adj-012 a) in
        let from-12 : join-12 whiskered-12 = direct-12 :=
          concat X (join-12 whiskered-12) (join-12 first-12) direct-12
            (ap (hom D (start a) (mid-12 a)) X whiskered-12 first-12 join-12
              (rev (hom D (start a) (mid-12 a)) first-12 whiskered-12 second-eq))
            (left-adjoint-comparison-component-composite A D R012 segal-D start mid-12 L012
              second-bracketing second-mid-adj adj-012 a) in
        let Y : U := hom A a (R012 (L012 a)) in
        let e0 : Equiv X Y := first-bracketing a (L012 a) in
        let e1 : Equiv X Y := second-bracketing a (L012 a) in
        let eta : Y := transposing-unit-component A D L012 R012 adj-012 a in
        triple-concat X (join-01 whiskered-01) direct-01 direct-12 (join-12 whiskered-12)
          from-01 (inverse-equiv-homotopic-at X Y e0 e1 (\ _ → refl) eta)
          (rev X (join-12 whiskered-12) direct-12 from-12))

#end left-triple-comparison
```

## Application to pointwise Kan extensions

For three maps $u:A\to B$, $v:B\to D$, and $w:D\to E$, the following
instantiate the comparison laws with the chosen limits or colimits
for each map, the two adjacent composites, and the whole composite.
The arrows in the equations are the binary comparisons from
[Composition of pointwise Kan extensions](08-kan-extension-composition.rzk.md).

```rzk
#section triple-pointwise-kan

#variables A B D E C : U
#variable u : A → B
#variable v : B → D
#variable w : D → E
#variable funext : FunExt
#variable seg-B : is-segal B
#variable seg-D : is-segal D
#variable seg-E : is-segal E
#variable seg-C : is-segal C
#variable limits-u : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable limits-v : (F : B → C) → (b : D) →
  limit (comma-under B D v b) C (right-kan-comma-diagram B D C v F b)
#variable limits-w : (F : D → C) → (b : E) →
  limit (comma-under D E w b) C (right-kan-comma-diagram D E C w F b)
#variable limits-vu : (F : A → C) → (b : D) →
  limit (comma-under A D (\ a → v (u a)) b) C (right-kan-comma-diagram A D C (\ a → v (u a)) F b)
#variable limits-wv : (F : B → C) → (b : E) →
  limit (comma-under B E (\ b → w (v b)) b) C (right-kan-comma-diagram B E C (\ b → w (v b)) F b)
#variable limits-wvu : (F : A → C) → (b : E) →
  limit (comma-under A E (\ a → w (v (u a))) b) C (right-kan-comma-diagram A E C (\ a → w (v (u a))) F b)

#def right-kan-triple-comparison-coherence
  uses (B D u v w funext seg-B seg-D seg-E seg-C limits-u limits-v limits-w limits-vu limits-wv limits-wvu)
  : vertical-comp-nat-trans (A → C) (\ _ → E → C)
      (\ _ → is-segal-function-type funext E (\ _ → C) (\ _ → seg-C))
      (\ F → (pointwise-right-kan D E C w limits-w) ((pointwise-right-kan B D C v limits-v) ((pointwise-right-kan A B C u limits-u) F)))
      (\ F → (pointwise-right-kan B E C (\ b → w (v b)) limits-wv) ((pointwise-right-kan A B C u limits-u) F))
      (pointwise-right-kan A E C (\ a → w (v (u a))) limits-wvu)
      (\ t F → right-kan-composite-comparison B D E C v w funext seg-D seg-E seg-C
        limits-v limits-w limits-wv t ((pointwise-right-kan A B C u limits-u) F))
      (right-kan-composite-comparison A B E C u (\ b → w (v b)) funext seg-B seg-E seg-C
        limits-u limits-wv limits-wvu)
    = vertical-comp-nat-trans (A → C) (\ _ → E → C)
        (\ _ → is-segal-function-type funext E (\ _ → C) (\ _ → seg-C))
        (\ F → (pointwise-right-kan D E C w limits-w) ((pointwise-right-kan B D C v limits-v) ((pointwise-right-kan A B C u limits-u) F)))
        (\ F → (pointwise-right-kan D E C w limits-w) ((pointwise-right-kan A D C (\ a → v (u a)) limits-vu) F))
        (pointwise-right-kan A E C (\ a → w (v (u a))) limits-wvu)
        (\ t F → (pointwise-right-kan D E C w limits-w) (right-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C
        limits-u limits-v limits-vu t F))
        (right-kan-composite-comparison A D E C (\ a → v (u a)) w funext seg-D seg-E seg-C
        limits-vu limits-w limits-wvu)
  :=
    right-triple-comparison-coherence (E → C) (D → C) (B → C) (A → C) funext
      (is-segal-function-type funext E (\ _ → C) (\ _ → seg-C))
      (is-segal-function-type funext D (\ _ → C) (\ _ → seg-C))
      (right-kan-precompose D E C w) (right-kan-precompose B D C v) (right-kan-precompose A B C u)
      (pointwise-right-kan D E C w limits-w) (pointwise-right-kan B D C v limits-v) (pointwise-right-kan A B C u limits-u)
      (pointwise-right-kan B E C (\ b → w (v b)) limits-wv) (pointwise-right-kan A D C (\ a → v (u a)) limits-vu) (pointwise-right-kan A E C (\ a → w (v (u a))) limits-wvu)
      (is-transposing-adj-pointwise-right-kan D E C w funext seg-E seg-C limits-w)
      (is-transposing-adj-pointwise-right-kan B D C v funext seg-D seg-C limits-v)
      (is-transposing-adj-pointwise-right-kan A B C u funext seg-B seg-C limits-u)
      (is-transposing-adj-pointwise-right-kan B E C (\ b → w (v b)) funext seg-E seg-C limits-wv)
      (is-transposing-adj-pointwise-right-kan A D C (\ a → v (u a)) funext seg-D seg-C limits-vu)
      (is-transposing-adj-pointwise-right-kan A E C (\ a → w (v (u a))) funext seg-E seg-C limits-wvu)

#variable colimits-u : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)
#variable colimits-v : (F : B → C) → (b : D) →
  colimit (comma-over B D v b) C (left-kan-comma-diagram B D C v F b)
#variable colimits-w : (F : D → C) → (b : E) →
  colimit (comma-over D E w b) C (left-kan-comma-diagram D E C w F b)
#variable colimits-vu : (F : A → C) → (b : D) →
  colimit (comma-over A D (\ a → v (u a)) b) C (left-kan-comma-diagram A D C (\ a → v (u a)) F b)
#variable colimits-wv : (F : B → C) → (b : E) →
  colimit (comma-over B E (\ b → w (v b)) b) C (left-kan-comma-diagram B E C (\ b → w (v b)) F b)
#variable colimits-wvu : (F : A → C) → (b : E) →
  colimit (comma-over A E (\ a → w (v (u a))) b) C (left-kan-comma-diagram A E C (\ a → w (v (u a))) F b)

#def left-kan-triple-comparison-coherence
  uses (B D u v w funext seg-B seg-D seg-E seg-C colimits-u colimits-v colimits-w colimits-vu colimits-wv colimits-wvu)
  : vertical-comp-nat-trans (A → C) (\ _ → E → C)
      (\ _ → is-segal-function-type funext E (\ _ → C) (\ _ → seg-C))
      (\ F → (pointwise-left-kan D E C w colimits-w) ((pointwise-left-kan B D C v colimits-v) ((pointwise-left-kan A B C u colimits-u) F)))
      (\ F → (pointwise-left-kan D E C w colimits-w) ((pointwise-left-kan A D C (\ a → v (u a)) colimits-vu) F))
      (pointwise-left-kan A E C (\ a → w (v (u a))) colimits-wvu)
      (\ t F → (pointwise-left-kan D E C w colimits-w) (left-kan-composite-comparison A B D C u v funext seg-B seg-D seg-C
        colimits-u colimits-v colimits-vu t F))
      (left-kan-composite-comparison A D E C (\ a → v (u a)) w funext seg-D seg-E seg-C
        colimits-vu colimits-w colimits-wvu)
    = vertical-comp-nat-trans (A → C) (\ _ → E → C)
        (\ _ → is-segal-function-type funext E (\ _ → C) (\ _ → seg-C))
        (\ F → (pointwise-left-kan D E C w colimits-w) ((pointwise-left-kan B D C v colimits-v) ((pointwise-left-kan A B C u colimits-u) F)))
        (\ F → (pointwise-left-kan B E C (\ b → w (v b)) colimits-wv) ((pointwise-left-kan A B C u colimits-u) F))
        (pointwise-left-kan A E C (\ a → w (v (u a))) colimits-wvu)
        (\ t F → left-kan-composite-comparison B D E C v w funext seg-D seg-E seg-C
        colimits-v colimits-w colimits-wv t ((pointwise-left-kan A B C u colimits-u) F))
        (left-kan-composite-comparison A B E C u (\ b → w (v b)) funext seg-B seg-E seg-C
        colimits-u colimits-wv colimits-wvu)
  :=
    left-triple-comparison-coherence (A → C) (B → C) (D → C) (E → C) funext
      (is-segal-function-type funext D (\ _ → C) (\ _ → seg-C))
      (is-segal-function-type funext E (\ _ → C) (\ _ → seg-C))
      (pointwise-left-kan A B C u colimits-u) (pointwise-left-kan B D C v colimits-v) (pointwise-left-kan D E C w colimits-w)
      (right-kan-precompose A B C u) (right-kan-precompose B D C v) (right-kan-precompose D E C w)
      (pointwise-left-kan A D C (\ a → v (u a)) colimits-vu) (pointwise-left-kan B E C (\ b → w (v b)) colimits-wv) (pointwise-left-kan A E C (\ a → w (v (u a))) colimits-wvu)
      (is-transposing-adj-pointwise-left-kan A B C u funext seg-B seg-C colimits-u)
      (is-transposing-adj-pointwise-left-kan B D C v funext seg-D seg-C colimits-v)
      (is-transposing-adj-pointwise-left-kan D E C w funext seg-E seg-C colimits-w)
      (is-transposing-adj-pointwise-left-kan A D C (\ a → v (u a)) funext seg-D seg-C colimits-vu)
      (is-transposing-adj-pointwise-left-kan B E C (\ b → w (v b)) funext seg-E seg-C colimits-wv)
      (is-transposing-adj-pointwise-left-kan A E C (\ a → w (v (u a))) funext seg-E seg-C colimits-wvu)

#end triple-pointwise-kan
```
