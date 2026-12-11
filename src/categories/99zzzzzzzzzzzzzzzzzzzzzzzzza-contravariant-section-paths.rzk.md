# Identity types of sections of a contravariant family

```rzk
#lang rzk-1

#def is-contravariant-section-paths
  ( extext : ExtExt)
  ( A : U)
  ( C : A → U)
  ( contra-C : is-contravariant A C)
  ( f g : (a : A) → C a)
  : is-contravariant A (\ a → f a =_{C a} g a)
  :=
    let P := \ (a : A) → f a =_{C a} g a in
    is-contravariant-has-unique-fixed-codomain-lifts A P
      (\ x y h e →
        let H := \ (t : Δ¹) → C (h t) in
        let V := \ (b : C y) → (t : Δ¹) → H t [t ≡ 1₂ ↦ b] in
        let F := V (f y) in
        let fp : F := \ t → f (h t) in
        let c := has-unique-fixed-codomain-lifts-is-contravariant A C contra-C x y h (f y) in
        ind-path (C y) (f y)
          (\ b e' → (q : V b) →
            is-contr ((t : Δ¹) → (fp t =_{H t} q t) [t ≡ 1₂ ↦ e']))
          (\ q →
            let m := all-elements-equal-is-contr F c fp q in
            is-contr-equiv-is-contr (fp = q)
              ((t : Δ¹) → (fp t =_{H t} q t) [t ≡ 1₂ ↦ refl])
              (equiv-ExtExt extext 2 Δ¹ (\ t → t ≡ 1₂) H (\ _ → f y) fp q)
              (m , \ n → all-paths-equal-is-contr F c fp q m n))
          (g y) e (\ t → g (h t)))

#def is-covariant-section-paths
  ( extext : ExtExt)
  ( A : U)
  ( C : A → U)
  ( cov-C : is-covariant A C)
  ( f g : (a : A) → C a)
  : is-covariant A (\ a → f a =_{C a} g a)
  :=
    let P := \ (a : A) → f a =_{C a} g a in
    is-covariant-has-unique-fixed-domain-lifts A P
      (\ x y h e →
        let H := \ (t : Δ¹) → C (h t) in
        let V := \ (b : C x) → (t : Δ¹) → H t [t ≡ 0₂ ↦ b] in
        let F := V (f x) in
        let fp : F := \ t → f (h t) in
        let c := has-unique-fixed-domain-lifts-is-covariant A C cov-C x y h (f x) in
        ind-path (C x) (f x)
          (\ b e' → (q : V b) →
            is-contr ((t : Δ¹) → (fp t =_{H t} q t) [t ≡ 0₂ ↦ e']))
          (\ q →
            let m := all-elements-equal-is-contr F c fp q in
            is-contr-equiv-is-contr (fp = q)
              ((t : Δ¹) → (fp t =_{H t} q t) [t ≡ 0₂ ↦ refl])
              (equiv-ExtExt extext 2 Δ¹ (\ t → t ≡ 0₂) H (\ _ → f x) fp q)
              (m , \ n → all-paths-equal-is-contr F c fp q m n))
          (g x) e (\ t → g (h t)))
```
