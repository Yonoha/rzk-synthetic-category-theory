# Examples of the total-type constructions

The terminal type has all limits and colimits and its unique object
is both initial and final. For a product projection the chosen
cartesian and cocartesian lifts are constant in the second factor.
The preservation hypothesis for transport then reduces to the
supplied (co)limit in that factor, so both total-type constructions
apply with precisely the two projected (co)limits.

For the covariant representable family $\operatorname{hom}_B(o,-)$,
the covariant lifts satisfy the cocartesian factorization property.
Substitution along a final map therefore gives a final map from
the pulled-back total type to the coslice total type. This example
uses both the representable family and the finality theorem for
cocartesian base change.

```rzk
#lang rzk-1

#def is-contr-hom-terminal-type
  ( extext : ExtExt)
  ( x y : Unit)
  : is-contr (hom Unit x y)
  :=
    is-contr-extension-type-is-fiberwise-contr (weakextext-extext extext) 2 Δ¹ ∂Δ¹
      (\ _ → Unit) (\ _ → is-contr-Unit)
      (\ t → recOR (t ≡ 0₂ ↦ x , t ≡ 1₂ ↦ y))

#def terminal-type-final-object
  ( extext : ExtExt)
  : is-final Unit unit
  := \ x → is-contr-hom-terminal-type extext x unit

#def terminal-type-initial-object
  ( extext : ExtExt)
  : is-initial Unit unit
  := \ x → is-contr-hom-terminal-type extext unit x

#def limit-in-terminal-type
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I : U)
  ( F : I → Unit)
  : limit I Unit F
  :=
    limit-representing-element-family-cone extext I Unit (is-segal-Unit extext) F
      ( unit
      , \ x →
        let H : U := hom Unit x unit in
        let K : U := family-cone I Unit F x in
        let D : I → U := \ i → hom Unit x (F i) in
        let contr : is-contr K :=
          is-contr-equiv-is-contr' K ((i : I) → D i)
            (equiv-components-nat-trans I (\ _ → Unit) (constant I Unit x) F)
            (weakfunext-funext funext I D (\ i → is-contr-hom-terminal-type extext x (F i))) in
        (\ _ → first contr , is-equiv-are-contr H K
          (is-contr-hom-terminal-type extext x unit) contr (\ _ → first contr)))

#def colimit-in-terminal-type
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I : U)
  ( F : I → Unit)
  : colimit I Unit F
  :=
    colimit-representing-element-family-cocone extext I Unit (is-segal-Unit extext) F
      ( unit
      , \ x →
        let H : U := hom Unit unit x in
        let K : U := family-cocone I Unit F x in
        let D : I → U := \ i → hom Unit (F i) x in
        let contr : is-contr K :=
          is-contr-equiv-is-contr' K ((i : I) → D i)
            (equiv-components-nat-trans I (\ _ → Unit) F (constant I Unit x))
            (weakfunext-funext funext I D (\ i → is-contr-hom-terminal-type extext (F i) x)) in
        (\ _ → first contr , is-equiv-are-contr H K
          (is-contr-hom-terminal-type extext unit x) contr (\ _ → first contr)))

#def is-inner-product-projection
  ( B C : U)
  ( seg-B : is-segal B)
  ( seg-C : is-segal C)
  : is-inner-family B (\ _ → C)
  :=
    ( ( seg-B
      , \ x y z f g →
        let E : U := product B C in
        let comp : U := Σ (h : hom E x z) , hom2 E x y z f g h in
        let comp-B : U := Σ (h : hom B (first x) (first z)) ,
          hom2 B (first x) (first y) (first z) (\ t → first (f t)) (\ t → first (g t)) h in
        let comp-C : U := Σ (h : hom C (second x) (second z)) ,
          hom2 C (second x) (second y) (second z) (\ t → second (f t)) (\ t → second (g t)) h in
        let split : comp → product comp-B comp-C :=
          \ (h , T) → ((\ t → first (h t) , \ ts → first (T ts)), (\ t → second (h t) , \ ts → second (T ts))) in
        let join : product comp-B comp-C → comp :=
          \ ((b , S) , (c , T)) → (\ t → (b t , c t) , \ ts → (S ts , T ts)) in
        is-contr-equiv-is-contr' comp (product comp-B comp-C)
          (split , ((join , \ _ → refl) , (join , \ _ → refl)))
          (is-contr-product comp-B comp-C
            (seg-B (first x) (first y) (first z) (\ t → first (f t)) (\ t → first (g t)))
            (seg-C (second x) (second y) (second z) (\ t → second (f t)) (\ t → second (g t)))))
    , \ _ → seg-C)

#def has-cartesian-lifts-product-projection
  ( B C : U)
  ( seg-C : is-segal C)
  : has-cartesian-lifts B (\ _ → C)
  :=
    \ b c v z →
      (z , (\ _ → z , \ a u w sigma x h → is-contr-factorization-through-target-identity C seg-C x z h))

#def has-cocartesian-lifts-product-projection
  ( B C : U)
  ( seg-C : is-segal C)
  : has-cocartesian-lifts B (\ _ → C)
  :=
    \ a b u x →
      (x , (\ _ → x , \ c v w sigma z h → is-contr-factorization-through-source-identity C seg-C x z h))

#def product-limit-via-cartesian-projection
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I B C : U)
  ( seg-B : is-segal B)
  ( seg-C : is-segal C)
  ( F : I → product B C)
  ( L : limit I B (\ i → first (F i)))
  ( K : limit I C (\ i → second (F i)))
  : limit I (product B C) F
  :=
    cartesian-total-limit I B (\ _ → C) funext extext (is-inner-product-projection B C seg-B seg-C)
      (has-cartesian-lifts-product-projection B C seg-C) F L K (\ _ _ → second K)

#def product-colimit-via-cocartesian-projection
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I B C : U)
  ( seg-B : is-segal B)
  ( seg-C : is-segal C)
  ( F : I → product B C)
  ( L : colimit I B (\ i → first (F i)))
  ( K : colimit I C (\ i → second (F i)))
  : colimit I (product B C) F
  :=
    cocartesian-total-colimit I B (\ _ → C) funext extext (is-inner-product-projection B C seg-B seg-C)
      (has-cocartesian-lifts-product-projection B C seg-C) F L K (\ _ _ → second K)

#def is-inner-covariant-family
  ( extext : ExtExt)
  ( B : U)
  ( seg-B : is-segal B)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  : is-inner-family B P
  :=
    ( (seg-B , is-segal-total-type-covariant-family-is-segal-base extext B P cov-P seg-B)
    , \ b → is-segal-is-discrete extext (P b) (is-discrete-is-covariant B P cov-P b))

#def has-cocartesian-lifts-covariant-family
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( cov-P : is-covariant B P)
  : has-cocartesian-lifts B P
  :=
    \ a b u x →
      let lift := first (cov-P a b u x) in
      ( first lift
      , ( second lift
        , \ c v w sigma z h →
          let y : P b := first lift in
          let f : dhom B a b u P x y := second lift in
          let V : U := Σ (q : P c) , dhom B b c v P y q in
          let W : U := Σ (q : P c) , dhom B a c w P x q in
          let from-v : V → U := \ (q , g) →
            Σ (k : dhom B a c w P x q) , dhom2 B a b c u v w sigma P x y q f g k in
          let from-w : W → U := \ (q , k) →
            Σ (g : dhom B b c v P y q) , dhom2 B a b c u v w sigma P x y q f g k in
          let ordered : U := Σ (r : V) , from-v r in
          let swapped : U := Σ (r : W) , from-w r in
          let swap : ordered → swapped := \ ((q , g) , (k , T)) → ((q , k) , (g , T)) in
          let swap-back : swapped → ordered := \ ((q , k) , (g , T)) → ((q , g) , (k , T)) in
          let ordered-contr : is-contr ordered :=
            is-contr-sum-of-contractible-fibers V from-v (cov-P b c v y)
              (\ (q , g) → is-contr-dependent-composites-over-triangle B P inner-P a b c u v w sigma x y q f g) in
          let swapped-contr : is-contr swapped :=
            is-contr-equiv-is-contr ordered swapped
              (swap , ((swap-back , \ _ → refl) , (swap-back , \ _ → refl))) ordered-contr in
          contractible-fibers-is-equiv-projection W from-w
            (is-equiv-are-contr swapped W swapped-contr (cov-P a c w x)
              (projection-total-type W from-w)) (z , h)))

#def representable-covariant-final-base-change
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B B' : U)
  ( seg-B : is-segal B)
  ( o : B)
  ( g : B' → B)
  ( final-g : is-final-functor B' B g)
  : is-final-functor (Σ (b' : B') , hom B o (g b')) (Σ (b : B) , hom B o b)
      (\ (b' , f) → (g b' , f))
  :=
    let P : B → U := hom B o in
    let cov-P : is-covariant B P := is-covariant-representable-is-segal B seg-B o in
    let inner-P : is-inner-family B P := is-inner-covariant-family extext B seg-B P cov-P in
    is-final-total-base-change-along-cocartesian B' B g P funext extext inner-P final-g
      (has-cocartesian-lifts-covariant-family B P inner-P cov-P)
```
