# Identity laws for cartesian and cocartesian arrows

Over a base triangle with an identity side, dependent factorizations
form the fiber of the projection from ordinary factorizations in the
total type to ordinary factorizations in the base. In a Segal type the
ordinary factorization type is contractible: triangular fillers with
an identity side are equivalent to paths between arrows. This proves
that every fiber identity is both cartesian and cocartesian.

```rzk
#lang rzk-1

#def is-contr-factorization-through-target-identity
  ( A : U)
  ( seg-A : is-segal A)
  ( x y : A)
  ( h : hom A x y)
  : is-contr (Σ (f : hom A x y) , hom2 A x y y f (id-hom A y) h)
  :=
    let H : U := hom A x y in
    let paths : H → U := \ f → f = h in
    let triangles : H → U := \ f → hom2 A x y y f (id-hom A y) h in
    is-contr-equiv-is-contr
      (Σ (f : H) , paths f) (Σ (f : H) , triangles f)
      (total-equiv-family-of-equiv H paths triangles (\ f → equiv-homotopy-hom2'-is-segal A seg-A x y f h))
      (is-contr-endpoint-based-paths H h)

#def is-cartesian-identity
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( b : B)
  ( y : P b)
  : is-cartesian-arrow B b b (id-hom B b) P y y (\ _ → y)
  :=
    \ a u w sigma x h →
      let E : U := total-type B P in
      let src : E := (a , x) in
      let tgt : E := (b , y) in
      let hE : hom E src tgt := \ t → (w t , h t) in
      let base : U := Σ (v : hom B a b) , hom2 B a b b v (id-hom B b) w in
      let total : U := Σ (f : hom E src tgt) , hom2 E src tgt tgt f (id-hom E tgt) hE in
      let factors : base → U := \ (v , V) →
        Σ (f : dhom B a b v P x y) ,
          dhom2 B a b b v (id-hom B b) w V P x y y f (\ _ → y) h in
      let split : total → (Σ (j : base) , factors j) :=
        \ (f , H) → ((\ t → first (f t) , \ ts → first (H ts)) ,
          (\ t → second (f t) , \ ts → second (H ts))) in
      let join : (Σ (j : base) , factors j) → total :=
        \ ((v , V) , (f , H)) → (\ t → (v t , f t) , \ ts → (V ts , H ts)) in
      let sum-contr : is-contr (Σ (j : base) , factors j) :=
        is-contr-equiv-is-contr total (Σ (j : base) , factors j)
          (split , ((join , \ _ → refl) , (join , \ _ → refl)))
          (is-contr-factorization-through-target-identity E
            (is-segal-total-type-is-inner B P inner-P) src tgt hE) in
      let base-contr : is-contr base :=
        is-contr-factorization-through-target-identity B
          (is-segal-base-is-inner B P inner-P) a b w in
      contractible-fibers-is-equiv-projection base factors
        (is-equiv-are-contr (Σ (j : base) , factors j) base sum-contr base-contr
          (projection-total-type base factors)) (u , sigma)

#def is-contr-factorization-through-source-identity
  ( A : U)
  ( seg-A : is-segal A)
  ( x y : A)
  ( h : hom A x y)
  : is-contr (Σ (f : hom A x y) , hom2 A x x y (id-hom A x) f h)
  :=
    let H : U := hom A x y in
    let paths : H → U := \ f → f = h in
    let triangles : H → U := \ f → hom2 A x x y (id-hom A x) f h in
    is-contr-equiv-is-contr
      (Σ (f : H) , paths f) (Σ (f : H) , triangles f)
      (total-equiv-family-of-equiv H paths triangles (\ f → equiv-homotopy-hom2-is-segal A seg-A x y f h))
      (is-contr-endpoint-based-paths H h)

#def is-cocartesian-identity
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( b : B)
  ( y : P b)
  : is-cocartesian-arrow B b b (id-hom B b) P y y (\ _ → y)
  :=
    \ a u w sigma x h →
      let E : U := total-type B P in
      let src : E := (b , y) in
      let tgt : E := (a , x) in
      let hE : hom E src tgt := \ t → (w t , h t) in
      let base : U := Σ (v : hom B b a) , hom2 B b b a (id-hom B b) v w in
      let total : U := Σ (f : hom E src tgt) , hom2 E src src tgt (id-hom E src) f hE in
      let factors : base → U := \ (v , V) →
        Σ (f : dhom B b a v P y x) ,
          dhom2 B b b a (id-hom B b) v w V P y y x (\ _ → y) f h in
      let split : total → (Σ (j : base) , factors j) :=
        \ (f , H) → ((\ t → first (f t) , \ ts → first (H ts)) ,
          (\ t → second (f t) , \ ts → second (H ts))) in
      let join : (Σ (j : base) , factors j) → total :=
        \ ((v , V) , (f , H)) → (\ t → (v t , f t) , \ ts → (V ts , H ts)) in
      let sum-contr : is-contr (Σ (j : base) , factors j) :=
        is-contr-equiv-is-contr total (Σ (j : base) , factors j)
          (split , ((join , \ _ → refl) , (join , \ _ → refl)))
          (is-contr-factorization-through-source-identity E
            (is-segal-total-type-is-inner B P inner-P) src tgt hE) in
      let base-contr : is-contr base :=
        is-contr-factorization-through-source-identity B
          (is-segal-base-is-inner B P inner-P) b a w in
      contractible-fibers-is-equiv-projection base factors
        (is-equiv-are-contr (Σ (j : base) , factors j) base sum-contr base-contr
          (projection-total-type base factors)) (u , sigma)

```
