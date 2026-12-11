# Actual pullback completions under an equivalence of Segal types

An equivalence of Segal types induces an equivalence of the types of
pullback completions of a given span. The forward map applies the equivalence
to the target, both outgoing arrows, and the actual commutativity path.
Function extensionality makes the representable pullback condition a
proposition, so preservation and reflection give the equivalence on witnesses.

See Cnossen, Definitions 1.7.1 and 1.7.16 and Theorem 4.2.2,
Riehl–Shulman, Proposition 5.9, and HoTT Book §§4.2, 4.7 and 4.9.

```rzk
#lang rzk-1

#def equiv-total-homotopies-to-function-fiber
  ( funext : FunExt)
  ( X Y Z : U)
  ( F : X → (Y → Z))
  ( g : Y → Z)
  : Equiv (Σ (x : X) , homotopy Y Z (F x) g) (fib X (Y → Z) F g)
  :=
    total-equiv-family-of-equiv X (\ x → homotopy Y Z (F x) g) (\ x → F x = g)
      (\ x → inv-equiv (F x = g) (homotopy Y Z (F x) g)
        (htpy-eq Y (\ _ → Z) (F x) g , funext Y (\ _ → Z) (F x) g))

#def is-prop-bi-invertibility
  ( funext : FunExt)
  ( A B : U)
  ( f : A → B)
  : is-prop (is-equiv A B f)
  :=
    let Ret := has-retraction A B f in
    let Sec := has-section A B f in
    let pre := \ (s : B → A) (a : A) → s (f a) in
    let post := \ (s : B → A) (b : B) → f (s b) in
    let RetFib := fib (B → A) (A → A) pre (identity A) in
    let SecFib := fib (B → A) (B → B) post (identity B) in
    let ret := equiv-total-homotopies-to-function-fiber funext (B → A) A A pre (identity A) in
    let sec := equiv-total-homotopies-to-function-fiber funext (B → A) B B post (identity B) in
    is-prop-is-contr-is-inhabited (is-equiv A B f)
      (\ e →
        let pre-equiv := is-equiv-precompose-with-equivalence funext A B A (f , e) in
        let post-equiv := is-equiv-function-is-equiv-family funext B (\ _ → A) (\ _ → B) (\ _ → f) (\ _ → e) in
        is-contr-product Ret Sec
          (is-contr-equiv-is-contr' Ret RetFib ret
            (is-contr-map-is-equiv (B → A) (A → A) pre pre-equiv (identity A)))
          (is-contr-equiv-is-contr' Sec SecFib sec
            (is-contr-map-is-equiv (B → A) (B → B) post post-equiv (identity B))))

#def actual-pullback-completion-type
  ( A : U)
  ( seg-A : is-segal A)
  ( extext : ExtExt)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  : U
  := Σ (v : A) , Σ (c : span-cocone-data A seg-A x y w f g v) ,
    is-pullback-span-cocone A seg-A x y w f g extext v c

#def is-prop-is-pullback-span-cocone
  ( funext : FunExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( extext : ExtExt)
  ( x y w : A)
  ( f : hom A x y)
  ( g : hom A x w)
  ( v : A)
  ( (s , (r , p)) : span-cocone-data A seg-A x y w f g v)
  : is-prop (is-pullback-span-cocone A seg-A x y w f g extext v (s , (r , p)))
  :=
    let C := \ (t : A) → pullback-hom-cones A seg-A y w v r s t in
    let restrict := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p in
    is-prop-fiberwise-prop funext A (\ t → is-equiv (hom A t x) (C t) (restrict t))
      (\ t → is-prop-bi-invertibility funext (hom A t x) (C t) (restrict t))

#section actual-pullback-completions

#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable extext : ExtExt
#variable funext : FunExt
#variable F : A → B
#variable equiv-F : is-equiv A B F
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def equiv-actual-pullback-completion-types
  uses (extext funext A B seg-A seg-B F equiv-F x y w f g)
  : Equiv (actual-pullback-completion-type A seg-A extext x y w f g)
      (actual-pullback-completion-type B seg-B extext (F x) (F y) (F w)
        (ap-hom A B F x y f) (ap-hom A B F x w g))
  :=
    let Ff := ap-hom A B F x y f in
    let Fg := ap-hom A B F x w g in
    let S := span-cocone-data A seg-A x y w f g in
    let T := span-cocone-data B seg-B (F x) (F y) (F w) Ff Fg in
    let PS := is-pullback-span-cocone A seg-A x y w f g extext in
    let PT := is-pullback-span-cocone B seg-B (F x) (F y) (F w) Ff Fg extext in
    let image := ap-span-cocone A B seg-A seg-B F x y w f g in
    let both := \ (v : A) (c : S v) → PT (F v) (image v c) in
    let V := \ (u : B) → Σ (c : T u) , PT u c in
    let prop-equiv := \ (v : A) ((s , (r , p)) : S v) →
      equiv-iff-is-prop-is-prop (PS v (s , (r , p))) (both v (s , (r , p)))
        (is-prop-is-pullback-span-cocone funext A seg-A extext x y w f g v (s , (r , p)))
        (is-prop-is-pullback-span-cocone funext B seg-B extext (F x) (F y) (F w) Ff Fg
          (F v) (image v (s , (r , p))))
        (iff-has-pullback-hom-mapping-property-image-is-equiv extext A B seg-A seg-B F equiv-F x y w v f g r s p) in
    let on-cocones := \ (v : A) →
      equiv-comp (Σ (c : S v) , PS v c) (Σ (c : S v) , both v c) (V (F v))
        (total-equiv-family-of-equiv (S v) (PS v) (both v) (prop-equiv v))
        (equiv-total-pullback-is-equiv (S v) (T (F v)) (image v)
          (is-equiv-ap-span-cocone extext A B seg-A seg-B F equiv-F x y w f g v) (PT (F v))) in
    equiv-comp (actual-pullback-completion-type A seg-A extext x y w f g) (Σ (v : A) , V (F v)) (Σ (u : B) , V u)
      (total-equiv-family-of-equiv A (\ v → Σ (c : S v) , PS v c) (\ v → V (F v)) on-cocones)
      (equiv-total-pullback-is-equiv A B F equiv-F V)

#end actual-pullback-completions
```
