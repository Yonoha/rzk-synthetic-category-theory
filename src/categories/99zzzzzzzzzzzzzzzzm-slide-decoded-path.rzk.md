# Changing both test labels along the same equality

```rzk
#lang rzk-1

#def slide-decoded-path-comparison
  ( P T C : U)
  ( L R : P → T)
  ( D : T → C)
  ( N : P → C)
  ( m : (d : P) → D (L d) = N d)
  ( n : (d : P) → D (R d) = N d)
  ( a b : P)
  ( p : L a = R a)
  ( e : a = b)
  ( ok : concat C (D (L a)) (D (R a)) (N a) (ap T C (L a) (R a) D p) (n a) = m a)
  : let q := change-cone-path-endpoints T (L a) (R a) (L b) (R b) p
      (ap P T a b L e) (ap P T a b R e) in
    concat C (D (L b)) (D (R b)) (N b) (ap T C (L b) (R b) D q) (n b) = m b
  :=
    let goal := \ (b' : P) (e' : a = b') →
      let q := change-cone-path-endpoints T (L a) (R a) (L b') (R b') p
        (ap P T a b' L e') (ap P T a b' R e') in
      concat C (D (L b')) (D (R b')) (N b') (ap T C (L b') (R b') D q) (n b') = m b' in
    let q := concat T (L a) (L a) (R a) refl p in
    let compare := \ (r : L a = R a) →
      concat C (D (L a)) (D (R a)) (N a) (ap T C (L a) (R a) D r) (n a) in
    ind-path P a goal
      (concat (D (L a) = N a) (compare q) (compare p) (m a)
        (ap (L a = R a) (D (L a) = N a) q p compare (left-unit-concat T (L a) (R a) p)) ok)
      b e
```
