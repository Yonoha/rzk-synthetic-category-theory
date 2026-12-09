# Images of the diagonal under a cocartesian horn

Fix a horn of maps from the fibers to a Segal type. Any
factorization of a dependent diagonal edge gives two composable
arrows in the target. Their composite is a point of a discrete
hom type. Weak contractibility of the factorization type implies
that choosing a single diagonal image and identifying it with
all these composites is contractible. This also gives a
contractible choice of a common diagonal and triangles for
all factorizations. A supplied horn filler induces this same
diagonal image by evaluation.

```rzk
#lang rzk-1

#section images-of-diagonal

#variable funext : FunExt
#variable extext : ExtExt
#variables B S : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable seg-S : is-segal S
#variables a b c : B
#variable u : hom B a b
#variable v : hom B b c
#variable w : hom B a c
#variable base : hom2 B a b c u v w
#variables F0 : P a → S
#variables F1 : P b → S
#variables F2 : P c → S
#variable F01 : dhom B a b u (\ k → P k → S) F0 F1
#variable F12 : dhom B b c v (\ k → P k → S) F1 F2
#variable x : P a
#variable z : P c
#variable h : dhom B a c w P x z
#variable lift : cocartesian-lift B a b u P x

#def diagonal-image-from-factorization
  uses (B S P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h)
  ( i : dependent-arrow-factorizations B P a b c u v w base x z h)
  : hom S (F0 x) (F2 z)
  :=
    let (y , (f , (g , _))) := i in
    comp-is-segal S seg-S (F0 x) (F1 y) (F2 z)
      (\ t → F01 t (f t)) (\ t → F12 t (g t))

#def coherent-diagonal-image
  uses (B S P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h)
  : U
  :=
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let D : U := hom S (F0 x) (F2 z) in
    fib D (X → D) (constant X D) diagonal-image-from-factorization

#def is-contr-coherent-diagonal-image
  uses (funext extext B S P inner-P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h lift)
  : is-contr coherent-diagonal-image
  :=
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let D : U := hom S (F0 x) (F2 z) in
    let discrete-D : is-discrete D := is-discrete-hom-is-segal S seg-S (F0 x) (F2 z) in
    is-contr-map-is-equiv D (X → D) (constant X D)
      (is-weakly-contractible-has-initial-object funext X
        (factorization-through-chosen-cocartesian-arrow B P a b c u v w base x z h lift)
        (is-initial-factorization-through-chosen-cocartesian-arrow extext B P inner-P a b c u v w base x z h lift)
        D discrete-D)
      diagonal-image-from-factorization

#def triangle-of-coherent-diagonal-image
  uses (B S P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h)
  ( image : coherent-diagonal-image)
  ( i : dependent-arrow-factorizations B P a b c u v w base x z h)
  : let (y , (f , (g , _))) := i in
    hom2 S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t)) (first image)
  :=
    let (y , (f , (g , _))) := i in
    let D : U := hom S (F0 x) (F2 z) in
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let T : D → U := hom2 S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t)) in
    let q : first image =_{D} diagonal-image-from-factorization i :=
      ap (X → D) D (constant X D (first image)) diagonal-image-from-factorization (\ f' → f' i) (second image) in
    transport-rev D T (first image) (diagonal-image-from-factorization i) q
      (witness-comp-is-segal S seg-S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t)))

#def diagonal-triangles-for-factorizations
  uses (B S P a b c u v w base F0 F1 F2 F01 F12 x z h)
  ( d : hom S (F0 x) (F2 z))
  : U
  :=
    (i : dependent-arrow-factorizations B P a b c u v w base x z h) →
      let (y , (f , (g , _))) := i in
      hom2 S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t)) d

#def is-contr-diagonal-and-triangles-for-all-factorizations
  uses (funext extext B S P inner-P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h lift)
  : is-contr (Σ (d : hom S (F0 x) (F2 z)) , diagonal-triangles-for-factorizations d)
  :=
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let D : U := hom S (F0 x) (F2 z) in
    let eval : X → D := diagonal-image-from-factorization in
    let triangles : X → D → U := \ (y , (f , (g , _))) →
      hom2 S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t)) in
    let pointwise : (d : D) → (i : X) → Equiv (d = eval i) (triangles i d) :=
      \ d (y , (f , (g , G))) →
        let i : X := (y , (f , (g , G))) in
        let t0 : triangles i (eval i) :=
          witness-comp-is-segal S seg-S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t)) in
        let make : (d' : D) → (eval i = d') → triangles i d' :=
          \ d' p → transport D (triangles i) (eval i) d' p t0 in
        equiv-comp (d = eval i) (eval i = d) (triangles i d)
          (equiv-rev D d (eval i))
          ( make d
          , are-equiv-from-paths-is-contr-total D (eval i) (triangles i) make
              (seg-S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t))) d) in
    let fiber-equiv : (d : D) → Equiv (constant X D d = eval) (diagonal-triangles-for-factorizations d) :=
      \ d → equiv-comp (constant X D d = eval) ((i : X) → d = eval i)
        (diagonal-triangles-for-factorizations d)
        (equiv-FunExt funext X (\ _ → D) (constant X D d) eval)
        (equiv-function-equiv-family funext X (\ i → d = eval i) (\ i → triangles i d) (pointwise d)) in
    is-contr-equiv-is-contr coherent-diagonal-image (Σ (d : D) , diagonal-triangles-for-factorizations d)
      (total-equiv-family-of-equiv D (\ d → constant X D d = eval) diagonal-triangles-for-factorizations fiber-equiv)
      is-contr-coherent-diagonal-image

#def coherent-diagonal-image-of-horn-filler
  uses (funext B S P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h)
  ( T : (((t , s) : Δ²) → (P (base (t , s)) → S) [s ≡ 0₂ ↦ F01 t, t ≡ 1₂ ↦ F12 s]))
  : coherent-diagonal-image
  :=
    let D : U := hom S (F0 x) (F2 z) in
    let X : U := dependent-arrow-factorizations B P a b c u v w base x z h in
    let d : D := \ t → T (t , t) (h t) in
    ( d
    , eq-htpy funext X (\ _ → D) (constant X D d) diagonal-image-from-factorization
      (\ (y , (f , (g , G))) →
        rev D (diagonal-image-from-factorization (y , (f , (g , G)))) d
          (uniqueness-comp-is-segal S seg-S (F0 x) (F1 y) (F2 z) (\ t → F01 t (f t)) (\ t → F12 t (g t))
            d (\ p → T p (G p)))))

#def diagonal-image-of-horn-filler-is-canonical
  uses (funext extext B S P inner-P seg-S a b c u v w base F0 F1 F2 F01 F12 x z h lift)
  ( T : (((t , s) : Δ²) → (P (base (t , s)) → S) [s ≡ 0₂ ↦ F01 t, t ≡ 1₂ ↦ F12 s]))
  : (\ t → T (t , t) (h t)) =_{hom S (F0 x) (F2 z)} first (first is-contr-coherent-diagonal-image)
  :=
    let D : U := hom S (F0 x) (F2 z) in
    let actual : coherent-diagonal-image := coherent-diagonal-image-of-horn-filler T in
    let canonical : coherent-diagonal-image := first is-contr-coherent-diagonal-image in
    ap coherent-diagonal-image D actual canonical (\ candidate → first candidate)
      (all-elements-equal-is-contr coherent-diagonal-image is-contr-coherent-diagonal-image actual canonical)

#end images-of-diagonal
```
