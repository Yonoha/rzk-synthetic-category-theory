# Examples of descent and the Quillen B comparison

The identity functor satisfies the reflected slice and coslice
conditions since the relevant comma types have final or initial
objects. For maps of discrete types, the relative slice is already
discrete; its reflection can be the identity.

The marked localization of a product projection follows directly
by currying along the constant factor. This instantiates descent
at an arbitrary marked localization of the base. Uncurrying
identifies maps out of the total type with families of base maps;
the lifted marking asks that each such base map invert the marks.

```rzk
#lang rzk-1

#def is-discrete-reflection-identity
  ( X : U)
  ( disc-X : is-discrete X)
  : is-discrete-reflection X X (identity X)
  := (disc-X , \ S _ → is-equiv-identity (X → S))

#def is-discrete-reflection-terminal-weakly-contractible
  ( funext : FunExt)
  ( extext : ExtExt)
  ( X : U)
  ( weak-X : is-weakly-contractible X)
  : is-discrete-reflection X Unit (terminal-map X)
  :=
    ( is-discrete-Unit extext
    , \ S disc-S →
      is-equiv-left-factor S (Unit → S) (X → S)
        (constant Unit S) (is-equiv-constant-is-contr-domain funext Unit S is-contr-Unit)
        (\ k x → k (terminal-map X x)) (weak-X S disc-S))

#def quillen-B-identity-slice-example
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B C : U)
  ( seg-B : is-segal B)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  : is-discrete-reflection B (product C Unit) (\ b → (eta b , unit))
  :=
    quillen-B-total-reflection funext B B C seg-B (identity B) eta reflect-B (\ _ → Unit)
      (\ _ → is-discrete-Unit extext) (\ _ _ → unit)
      (\ b → is-discrete-reflection-terminal-weakly-contractible funext extext (slice B b)
        (is-weakly-contractible-has-final-object funext (slice B b) (b , id-hom B b)
          (is-final-id-hom-is-segal B seg-B b)))

#def dual-quillen-B-identity-coslice-example
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B C : U)
  ( seg-B : is-segal B)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  : is-discrete-reflection B (product C Unit) (\ b → (eta b , unit))
  :=
    dual-quillen-B-total-reflection funext B B C seg-B (identity B) eta reflect-B (\ _ → Unit)
      (\ _ → is-discrete-Unit extext) (\ _ _ → unit)
      (\ b → is-discrete-reflection-terminal-weakly-contractible funext extext (coslice B b)
        (is-weakly-contractible-has-initial-object funext (coslice B b) (b , id-hom B b)
          (is-initial-id-hom-is-segal B seg-B b)))

#def is-discrete-relative-slice-of-discrete-types
  ( extext : ExtExt)
  ( A B : U)
  ( disc-A : is-discrete A)
  ( disc-B : is-discrete B)
  ( u : A → B)
  ( b : B)
  : is-discrete (comma-over A B u b)
  :=
    is-discrete-total-type A (\ a → hom B (u a) b) disc-A
      (\ a → is-discrete-hom-is-segal B (is-segal-is-discrete extext B disc-B) (u a) b)

#def quillen-B-discrete-types-example
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( disc-A : is-discrete A)
  ( disc-B : is-discrete B)
  ( u : A → B)
  : is-discrete-reflection A (total-type B (comma-over A B u)) (over-comma-resolution A B u)
  :=
    let Q : B → U := comma-over A B u in
    let disc-Q := is-discrete-relative-slice-of-discrete-types extext A B disc-A disc-B u in
    quillen-B-total-reflection funext A B B (is-segal-is-discrete extext B disc-B) u (identity B)
      (is-discrete-reflection-identity B disc-B) Q disc-Q (\ b → identity (Q b))
      (\ b → is-discrete-reflection-identity (Q b) (disc-Q b))

#def equiv-relative-slice-over-discrete-base
  ( A B : U)
  ( disc-B : is-discrete B)
  ( u : A → B)
  ( b : B)
  : Equiv (fib A B u b) (comma-over A B u b)
  :=
    total-equiv-family-of-equiv A (\ a → u a = b) (\ a → hom B (u a) b)
      (\ a → (hom-eq B (u a) b , disc-B (u a) b))

#def is-discrete-reflection-product-example
  ( funext : FunExt)
  ( A L C : U)
  ( eta : A → L)
  ( reflect-L : is-discrete-reflection A L eta)
  ( disc-C : is-discrete C)
  : is-discrete-reflection (product A C) (product L C) (\ (a , x) → (eta a , x))
  :=
    is-discrete-reflection-total-type funext A L eta reflect-L (\ _ → C) (\ _ → C)
      (\ _ → identity C) (\ _ → is-discrete-reflection-identity C disc-C) (\ _ → disc-C)

#def product-marking
  ( A C : U)
  ( W : marking A)
  : marking (product A C)
  :=
    let (marks , (src , (tgt , arrow))) := W in
    ( product marks C
    , ( \ (w , x) → (src w , x)
      , ( \ (w , x) → (tgt w , x)
        , \ (w , x) t → (arrow w t , x))))

#def equiv-marked-product-maps
  ( A C S : U)
  ( W : marking A)
  ( seg-S : is-segal S)
  : Equiv (maps-inverting-marking (product A C) (product-marking A C W) S seg-S)
      (C → maps-inverting-marking A W S seg-S)
  :=
    ( \ (f , test) x → (\ a → f (a , x) , \ w → test (w , x))
    , ( (\ h → (\ (a , x) → first (h x) a , \ (w , x) → second (h x) w) , \ _ → refl)
      , (\ h → (\ (a , x) → first (h x) a , \ (w , x) → second (h x) w) , \ _ → refl)))

#def inverts-product-marking
  ( A L C : U)
  ( W : marking A)
  ( seg-L : is-segal L)
  ( seg-C : is-segal C)
  ( eta : A → L)
  ( inverts : sends-marked-arrows-to-isos A W L seg-L eta)
  : sends-marked-arrows-to-isos (product A C) (product-marking A C W) (product L C)
      (is-segal-total-type-is-inner L (\ _ → C) (is-inner-product-projection L C seg-L seg-C))
      (\ (a , z) → (eta a , z))
  :=
    let (marks , (src , (tgt , arrow))) := W in
    \ (w , z) →
      ap-hom-is-iso-arrow L (product L C) seg-L
        (is-segal-total-type-is-inner L (\ _ → C) (is-inner-product-projection L C seg-L seg-C))
        (\ l → (l , z)) (eta (src w)) (eta (tgt w)) (\ t → eta (arrow w t)) (inverts w)

#def localization-of-product-projection
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A L C : U)
  ( W : marking A)
  ( seg-L : is-segal L)
  ( seg-C : is-segal C)
  ( eta : A → L)
  ( inverts : sends-marked-arrows-to-isos A W L seg-L eta)
  ( universal : is-marked-localization A L W seg-L eta inverts)
  : is-marked-localization (product A C) (product L C) (product-marking A C W)
      (is-segal-total-type-is-inner L (\ _ → C) (is-inner-product-projection L C seg-L seg-C))
      (\ (a , z) → (eta a , z)) (inverts-product-marking A L C W seg-L seg-C eta inverts)
  :=
    \ S rezk-S →
      let A' : U := product A C in
      let L' : U := product L C in
      let W' := product-marking A C W in
      let seg-S : is-segal S := first rezk-S in
      let M : U := maps-inverting-marking A W S seg-S in
      let N : U := maps-inverting-marking A' W' S seg-S in
      let exchange : Equiv (L' → S) (C → L → S) :=
        ( \ f c l → f (l , c)
        , ((\ h (l , c) → h c l , \ _ → refl) , (\ h (l , c) → h c l , \ _ → refl))) in
      let per-factor : Equiv (C → L → S) (C → M) :=
        equiv-function-equiv-family funext C (\ _ → L → S) (\ _ → M)
          (\ _ → (restrict-locally-inverting-map A L W seg-L eta inverts S seg-S , universal S rezk-S)) in
      let composite : Equiv (L' → S) N :=
        equiv-triple-comp (L' → S) (C → L → S) (C → M) N exchange per-factor
          (inv-equiv N (C → M) (equiv-marked-product-maps A C S W seg-S)) in
      let seg-L' := is-segal-total-type-is-inner L (\ _ → C) (is-inner-product-projection L C seg-L seg-C) in
      let restrict := restrict-locally-inverting-map A' L' W' seg-L' (\ (a , c) → (eta a , c))
        (inverts-product-marking A L C W seg-L seg-C eta inverts) S seg-S in
      is-equiv-homotopy (L' → S) N restrict (first composite)
        (\ f →
          let h : A' → S := \ (a , c) → f (eta a , c) in
          let i := second (restrict f) in
          let j := second (first composite f) in
          eq-eq-fiber-Σ (A' → S) (sends-marked-arrows-to-isos A' W' S seg-S) h i j
            (first (is-prop-sends-marked-arrows-to-isos funext extext A' W' S seg-S h i j)))
        (second composite)

#def reflected-constant-family-monodromy
  ( B C X : U)
  ( disc-C : is-discrete C)
  ( eta : B → C)
  ( b d : B)
  ( v : hom B b d)
  : first (equiv-transport C (\ _ → X) (eta b) (eta d)
      (discrete-base-path-of-image B C disc-C eta b d v)) = identity X
  :=
    ind-path C (eta b) (\ d' p → first (equiv-transport C (\ _ → X) (eta b) d' p) = identity X)
      refl (eta d) (discrete-base-path-of-image B C disc-C eta b d v)
```
