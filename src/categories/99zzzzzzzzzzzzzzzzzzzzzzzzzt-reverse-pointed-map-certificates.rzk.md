# Reversal of exact pointed homotopy certificates

```rzk
#lang rzk-1

#def append-and-reverse-path
  ( W : U)
  ( a b c : W)
  ( p : a = b)
  ( q : b = c)
  : concat W a c b (concat W a b c p q) (rev W b c q) = p
  :=
    ind-path W b
      (\ c' q' → concat W a c' b (concat W a b c' p q') (rev W b c' q') = p)
      refl c q

#section reversal-of-pointed-map-certificates

#variables D W : U
#variable x : D
#variable y : W

#def reverse-pointed-map-certificate uses (D W x y)
  ( a b : pointed-map-type-at D W x y)
  ( p : pointed-map-homotopy-type D W x y a b)
  : pointed-map-homotopy-type D W x y b a
  :=
    let (eta , e) := p in
    let F := first a in
    let G := first b in
    let m := second a in
    let n := second b in
    let h := \ (v : D) → rev W (F v) (G v) (eta v) in
    let work := concat W y (F x) (G x) m (eta x) in
    let act := \ (s : y = G x) → concat W y (G x) (F x) s (h x) in
    (h , concat (y = F x) (act n) (act work) m
      (ap (y = G x) (y = F x) n work act (rev (y = G x) work n e))
      (append-and-reverse-path W y (F x) (G x) m (eta x)))

#def pointed-map-path-certificate-reverse uses (D W x y)
  ( a b : pointed-map-type-at D W x y)
  ( p : a = b)
  : pointed-map-path-certificate D W x y b a (rev (pointed-map-type-at D W x y) a b p) =
    reverse-pointed-map-certificate a b (pointed-map-path-certificate D W x y a b p)
  :=
    let P := pointed-map-type-at D W x y in
    ind-path P a
      (\ b' p' → pointed-map-path-certificate D W x y b' a (rev P a b' p') =
        reverse-pointed-map-certificate a b' (pointed-map-path-certificate D W x y a b' p'))
      refl b p

#def action-of-reversed-pointed-map-certificate uses (D W x y)
  ( funext : FunExt)
  ( ell : x = x)
  ( a b : pointed-map-type-at D W x y)
  ( c : pointed-map-homotopy-type D W x y a b)
  : let C := y = y in
    let L := pointed-map-loop-action D W x y ell in
    let K := reverse-pointed-map-certificate a b c in
    conjugated-ap-loops-agree-for-homotopy D W (first b) (first a)
      (first K) x y (second b) (second a) (second K) ell =
    rev C (L a) (L b)
      (conjugated-ap-loops-agree-for-homotopy D W (first a) (first b)
        (first c) x y (second a) (second b) (second c) ell)
  :=
    let P := pointed-map-type-at D W x y in
    let T := pointed-map-homotopy-type D W x y in
    let C := y = y in
    let L := pointed-map-loop-action D W x y ell in
    let E := equiv-pointed-maps-path-homotopy D W x y funext a b in
    let p := first (inv-equiv (a = b) (T a b) E) c in
    let back := rev P a b p in
    let front := pointed-map-path-certificate D W x y a b p in
    let found := pointed-map-path-certificate D W x y b a back in
    let read := first E p in
    let K := reverse-pointed-map-certificate a b c in
    let K0 := reverse-pointed-map-certificate a b front in
    let act := \ (r s : P) (h : T r s) →
      conjugated-ap-loops-agree-for-homotopy D W (first r) (first s)
        (first h) x y (second r) (second s) (second h) ell in
    let q := concat (T a b) c read front
      (rev (T a b) read c (inv-equiv-cancel' (a = b) (T a b) E c))
      (pointed-map-path-certificate-computes D W x y funext a b p) in
    let k := concat (T b a) K K0 found
      (ap (T a b) (T b a) c front (reverse-pointed-map-certificate a b) q)
      (rev (T b a) found K0 (pointed-map-path-certificate-reverse a b p)) in
    let Ai := ap P C b a L back in
    let Ar := rev C (L a) (L b) (ap P C a b L p) in
    quadruple-concat (L b = L a) (act b a K) (act b a found) Ai Ar
      (rev C (L a) (L b) (act a b c))
      (ap (T b a) (L b = L a) K found (act b a) k)
      (rev (L b = L a) Ai (act b a found)
        (pointed-map-actual-path-acts-by-conjugation-comparison D W x y ell b a back))
      (ap-rev P C a b L p)
      (ap (L a = L b) (L b = L a) (ap P C a b L p) (act a b c) (rev C (L a) (L b))
        (conjugation-comparison-is-action-of-pointed-homotopy D W x y funext ell a b c))

#end reversal-of-pointed-map-certificates
```
