# Transferring boundary computations along the decoder comparison

```rzk
#lang rzk-1

#def transfer-second-boundary
  ( C : U)
  ( a b e c : C)
  ( h : a = b)
  ( k : b = c)
  ( p : b = e)
  ( q : e = c)
  ( ok : k = concat C b e c p q)
  : concat C a b c h k = concat C a e c (concat C a b e h p) q
  := concat (a = c) (concat C a b c h k) (concat C a b c h (concat C b e c p q))
    (concat C a e c (concat C a b e h p) q)
    (ap (b = c) (a = c) k (concat C b e c p q) (concat C a b c h) ok)
    (rev-associative-concat C a b e c h p q)

#def transfer-first-boundary
  ( B C : U)
  ( F G : B → C)
  ( H : (i : B) → F i = G i)
  ( a b : B)
  ( q : a = b)
  ( e c : C)
  ( h : G b = c)
  ( l : G a = e)
  ( r : e = c)
  ( ok : concat C (G a) (G b) c (ap B C a b G q) h = concat C (G a) e c l r)
  : concat C (F a) (F b) c (ap B C a b F q) (concat C (F b) (G b) c (H b) h) =
    concat C (F a) e c (concat C (F a) (G a) e (H a) l) r
  :=
    let lhs := \ (i : B) (p : a = i) (k : G i = c) →
      concat C (F a) (F i) c (ap B C a i F p) (concat C (F i) (G i) c (H i) k) in
    let rhs := concat C (F a) e c (concat C (F a) (G a) e (H a) l) r in
    let P := \ (i : B) (p : a = i) → (k : G i = c) →
      (concat C (G a) (G i) c (ap B C a i G p) k = concat C (G a) e c l r) →
      lhs i p k = rhs in
    let same : P a refl :=
      \ k t →
        let v := concat C (G a) (G a) c refl k in
        let t' := concat (G a = c) k v (concat C (G a) e c l r)
          (rev (G a = c) v k (left-unit-concat C (G a) c k)) t in
        let u := concat C (F a) (G a) c (H a) k in
        concat (F a = c) (lhs a refl k) u rhs (left-unit-concat C (F a) c u)
          (transfer-second-boundary C (F a) (G a) e c (H a) k l r t') in
    ind-path B a P same b q h ok

#def decoded-path-from-boundary-computations
  ( C : U)
  ( a b c : C)
  ( p : a = b)
  ( h n : b = c)
  ( m w : a = c)
  ( via : concat C a b c p h = w)
  ( right : h = n)
  ( left : w = m)
  : concat C a b c p n = m
  := triple-concat (a = c) (concat C a b c p n) (concat C a b c p h) w m
    (concat-eq-right C a b c p n h (rev (b = c) h n right)) via left
```
