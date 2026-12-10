# Mapping tests for joins with propositions

A map out of a join consists of a map from its right leg and,
for each point of its left leg, an extension of that map to a
constant value. If the right leg is a proposition, the type of
such constant-value extensions is contractible whenever the
right leg is inhabited. This reduces weak contractibility of
the join to testing the left leg against discrete targets that
are contractible on the right.

```rzk
#lang rzk-1

#def constant-value-extensions
  ( R D : U)
  ( g : R → D)
  : U
  := Σ (d : D) , (r : R) → d = g r

#def equiv-constant-map-fiber-and-constant-value-extensions
  ( funext : FunExt)
  ( R D : U)
  ( g : R → D)
  : Equiv (fib D (R → D) (constant R D) g) (constant-value-extensions R D g)
  :=
    total-equiv-family-of-equiv D (\ d → constant R D d = g) (\ d → (r : R) → d = g r)
      (\ d → (htpy-eq R (\ _ → D) (constant R D d) g , funext R (\ _ → D) (constant R D d) g))

#def equiv-total-constant-value-extensions
  ( funext : FunExt)
  ( R D : U)
  : Equiv D (Σ (g : R → D) , constant-value-extensions R D g)
  :=
    let A : U := R → D in
    let k := constant R D in
    equiv-comp D (Σ (g : A) , fib D A k g) (Σ (g : A) , constant-value-extensions R D g)
      (equiv-sum-of-fibers-domain D A k)
      (total-equiv-family-of-equiv A (fib D A k) (constant-value-extensions R D)
        (equiv-constant-map-fiber-and-constant-value-extensions funext R D))

#def join-cocone-extensions-split
  ( L R D : U)
  : Equiv (homotopy-pushout-cocones (product L R) L R (\ v → first v) (\ v → second v) D)
      (Σ (g : R → D) , L → constant-value-extensions R D g)
  :=
    let A := homotopy-pushout-cocones (product L R) L R (\ v → first v) (\ v → second v) D in
    let B : U := Σ (g : R → D) , L → constant-value-extensions R D g in
    let split : A → B := \ (g , (f , glue)) → (g , \ l → (f l , \ r → glue (l , r))) in
    let paste : B → A := \ (g , f) → (g , ((\ l → first (f l)) , \ (l , r) → second (f l) r)) in
    (split , ((paste , \ _ → refl) , (paste , \ _ → refl)))

#def equiv-maps-from-join-and-extensions
  ( funext : FunExt)
  ( L R D : U)
  : Equiv (homotopy-join L R → D) (Σ (g : R → D) , L → constant-value-extensions R D g)
  :=
    equiv-comp (homotopy-join L R → D)
      (homotopy-pushout-cocones (product L R) L R (\ v → first v) (\ v → second v) D)
      (Σ (g : R → D) , L → constant-value-extensions R D g)
      (equiv-restrict-to-pushout-cocone funext (product L R) L R (\ v → first v) (\ v → second v) D)
      (join-cocone-extensions-split L R D)

#def iff-constant-maps-on-join-and-on-left-with-prescribed-right-values
  ( funext : FunExt)
  ( L R D : U)
  : iff (is-weakly-contractible-for (homotopy-join L R) D)
      ((g : R → D) → is-weakly-contractible-for L (constant-value-extensions R D g))
  :=
    let J := homotopy-join L R in
    let A : U := R → D in
    let F : A → U := constant-value-extensions R D in
    let C : U := total-type A F in
    let G : A → U := \ g → L → F g in
    let E : U := total-type A G in
    let const : (g : A) → F g → G g := \ g → constant L (F g) in
    let graph : Equiv D C := equiv-total-constant-value-extensions funext R D in
    let test : Equiv (J → D) E := equiv-maps-from-join-and-extensions funext L R D in
    let lift : (d : D) → total-map A F G const (first graph d) = first test (constant J D d) :=
      \ d →
        let path-for-constants : (l : L) → (r : R) →
          refl_{d : D} =
          ap J D (pushout-left (product L R) L R (\ v → first v) (\ v → second v) l)
            (pushout-right (product L R) L R (\ v → first v) (\ v → second v) r)
            (constant J D d) (pushout-glue (product L R) L R (\ v → first v) (\ v → second v) (l , r)) :=
          \ l r →
            let x := pushout-left (product L R) L R (\ v → first v) (\ v → second v) l in
            let y := pushout-right (product L R) L R (\ v → first v) (\ v → second v) r in
            ind-path J x (\ u p → refl_{d : D} = ap J D x u (constant J D d) p) refl y
              (pushout-glue (product L R) L R (\ v → first v) (\ v → second v) (l , r)) in
        let Edge : U := (l : L) → (r : R) → d = d in
        let as-extensions : Edge → E := \ paths → (constant R D d , \ l → (d , paths l)) in
        let observed : Edge := \ l r →
          let x := pushout-left (product L R) L R (\ v → first v) (\ v → second v) l in
          let y := pushout-right (product L R) L R (\ v → first v) (\ v → second v) r in
          ap J D x y (constant J D d) (pushout-glue (product L R) L R (\ v → first v) (\ v → second v) (l , r)) in
        ap Edge E (\ _ _ → refl) observed as-extensions
          (eq-htpy funext L (\ _ → (r : R) → d = d) (\ _ _ → refl) observed
            (\ l → eq-htpy funext R (\ _ → d = d) (\ _ → refl) (observed l) (path-for-constants l))) in
    let square : Equiv-of-maps D (J → D) (constant J D) C E (total-map A F G const) :=
      (((first graph , first test) , lift) , (second graph , second test)) in
    ( \ all → is-equiv-fiberwise-is-equiv-total A F G const
        (is-equiv-Equiv-is-equiv' D (J → D) (constant J D) C E (total-map A F G const) square all)
    , \ fiberwise → is-equiv-Equiv-is-equiv D (J → D) (constant J D) C E (total-map A F G const) square
        (is-equiv-total-is-equiv-fiberwise A F G const fiberwise))
```

## Tests that are contractible on the right leg

When the right leg is a proposition, constant-value extensions
into a discrete target are discrete as well. If the proposition
holds, the extensions are contractible. Conversely, for a target
already contractible on the right, its right-leg maps form a
contractible type and any one extension fiber recovers the target.

```rzk
#def is-discrete-constant-value-extensions
  ( funext : FunExt)
  ( extext : ExtExt)
  ( R D : U)
  ( disc-D : is-discrete D)
  ( g : R → D)
  : is-discrete (constant-value-extensions R D g)
  :=
    let F := fib D (R → D) (constant R D) g in
    equiv-preserve-discreteness extext (constant-value-extensions R D g) F
      (inv-equiv F (constant-value-extensions R D g) (equiv-constant-map-fiber-and-constant-value-extensions funext R D g))
      (is-discrete-homotopy-fiber-of-discrete-types extext D (R → D)
        disc-D (is-discrete-function-type funext R (\ _ → D) (\ _ → disc-D))
        (constant R D) g)

#def is-contr-constant-value-extensions-from-contr-right
  ( funext : FunExt)
  ( R D : U)
  ( contr-R : is-contr R)
  ( g : R → D)
  : is-contr (constant-value-extensions R D g)
  :=
    let F := fib D (R → D) (constant R D) g in
    is-contr-equiv-is-contr F (constant-value-extensions R D g)
      (equiv-constant-map-fiber-and-constant-value-extensions funext R D g)
      (is-contr-map-is-equiv D (R → D) (constant R D)
        (is-equiv-constant-is-contr-domain funext R D contr-R) g)

#def is-weakly-contractible-for-left-leg-from-join-test
  ( funext : FunExt)
  ( L R D : U)
  ( test : is-weakly-contractible-for (homotopy-join L R) D)
  ( contr-on-R : (r : R) → is-contr D)
  : is-weakly-contractible-for L D
  :=
    let C : U := R → D in
    let contr-C := weakfunext-funext funext R (\ _ → D) contr-on-R in
    let g := first contr-C in
    let F0 := fib D C (constant R D) g in
    let F := constant-value-extensions R D g in
    let e : Equiv F0 F := equiv-constant-map-fiber-and-constant-value-extensions funext R D g in
    let projection : Equiv F0 D :=
      ( (\ pair → first pair)
      , is-equiv-projection-total-type-is-contr-fiber D (\ d → constant R D d = g)
          (\ d → is-prop-is-contr C contr-C (constant R D d) g)) in
    let forget : Equiv F D := equiv-comp F F0 D (inv-equiv F0 F e) projection in
    let post : Equiv (L → F) (L → D) :=
      ( (\ h l → first forget (h l))
      , is-equiv-function-is-equiv-family funext L (\ _ → F) (\ _ → D)
          (\ _ → first forget) (\ _ → second forget)) in
    is-equiv-Equiv-is-equiv' F (L → F) (constant L F) D (L → D) (constant L D)
      (((first forget , first post) , \ _ → refl) , (second forget , second post))
      (first (iff-constant-maps-on-join-and-on-left-with-prescribed-right-values funext L R D) test g)

#def iff-weakly-contractible-join-and-tests-contractible-on-right
  ( funext : FunExt)
  ( extext : ExtExt)
  ( L R : U)
  ( prop-R : is-prop R)
  : iff (is-weakly-contractible (homotopy-join L R))
      ((D : U) → is-discrete D → ((r : R) → is-contr D) → is-weakly-contractible-for L D)
  :=
    ( \ weak D disc-D → is-weakly-contractible-for-left-leg-from-join-test funext L R D (weak D disc-D)
    , \ test D disc-D →
        second (iff-constant-maps-on-join-and-on-left-with-prescribed-right-values funext L R D)
          (\ g → test (constant-value-extensions R D g)
            (is-discrete-constant-value-extensions funext extext R D disc-D g)
            (\ r → is-contr-constant-value-extensions-from-contr-right funext R D
              (is-contr-is-inhabited-is-prop R prop-R r) g)))
```

## Rezk targets

The same reduction works for the full mapping comparison with
Rezk targets. The type of constant-value extensions is a fiber
of a map between Rezk types and is itself Rezk.

```rzk
#def is-rezk-homotopy-fiber-of-rezk-types
  ( extext : ExtExt)
  ( A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( f : A → B)
  ( b : B)
  : is-rezk (fib A B f b)
  :=
    let relative := has-fiberwise-unique-extensions-have-unique-extensions extext (2 × 2) Δ² (\ p → Λ p)
      A B f (has-unique-inner-extensions-is-segal A (first rezk-A))
      (has-unique-inner-extensions-is-segal B (first rezk-B)) b in
    is-rezk-total-type-from-segal extext A (\ a → f a = b) rezk-A
      (is-segal-has-unique-inner-extensions (fib A B f b) relative)
      (\ a → is-rezk-is-discrete extext (f a = b) (is-discrete-paths-in-rezk-type extext B rezk-B (f a) b))

#def is-rezk-constant-value-extensions
  ( funext : FunExt)
  ( extext : ExtExt)
  ( R D : U)
  ( rezk-D : is-rezk D)
  ( g : R → D)
  : is-rezk (constant-value-extensions R D g)
  :=
    let F := fib D (R → D) (constant R D) g in
    let E := constant-value-extensions R D g in
    let e : Equiv F E := equiv-constant-map-fiber-and-constant-value-extensions funext R D g in
    let rezk-F := is-rezk-homotopy-fiber-of-rezk-types extext D (R → D) rezk-D
      (is-rezk-function-type funext extext R (\ _ → D) (\ _ → rezk-D)) (constant R D) g in
    let seg-E := is-segal-has-unique-inner-extensions E
      (has-unique-extensions-equiv-has-unique-extensions extext (2 × 2) Δ² (\ p → Λ p) E F
        (inv-equiv F E e) (has-unique-inner-extensions-is-segal F (first rezk-F))) in
    is-rezk-total-type-from-segal extext D (\ d → (r : R) → d = g r) rezk-D seg-E
      (\ d → is-rezk-is-discrete extext ((r : R) → d = g r)
        (is-discrete-function-type funext R (\ r → d = g r)
          (\ r → is-discrete-paths-in-rezk-type extext D rezk-D d (g r))))

#def iff-rezk-join-tests-and-tests-contractible-on-right
  ( funext : FunExt)
  ( extext : ExtExt)
  ( L R : U)
  ( prop-R : is-prop R)
  : iff ((D : U) → is-rezk D → is-weakly-contractible-for (homotopy-join L R) D)
      ((D : U) → is-rezk D → ((r : R) → is-contr D) → is-weakly-contractible-for L D)
  :=
    ( \ all D rezk-D → is-weakly-contractible-for-left-leg-from-join-test funext L R D (all D rezk-D)
    , \ test D rezk-D →
        second (iff-constant-maps-on-join-and-on-left-with-prescribed-right-values funext L R D)
          (\ g → test (constant-value-extensions R D g)
            (is-rezk-constant-value-extensions funext extext R D rezk-D g)
            (\ r → is-contr-constant-value-extensions-from-contr-right funext R D
              (is-contr-is-inhabited-is-prop R prop-R r) g)))
```
