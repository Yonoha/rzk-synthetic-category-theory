# Composition of exact pointed homotopy certificates

```rzk
#lang rzk-1

#section composition-of-pointed-map-certificates

#variables D W : U
#variable x : D
#variable y : W

#def pointed-map-path-certificate uses (D W x y)
  ( a b : pointed-map-type-at D W x y)
  ( p : a = b)
  : pointed-map-homotopy-type D W x y a b
  :=
    (pointed-map-path-outside-homotopy D W x y a b p , pointed-map-path-outside-mark D W x y a b p)

#def compose-pointed-map-certificates uses (D W x y)
  ( a b c : pointed-map-type-at D W x y)
  ( p : pointed-map-homotopy-type D W x y a b)
  ( q : pointed-map-homotopy-type D W x y b c)
  : pointed-map-homotopy-type D W x y a c
  :=
    let (eta , ep) := p in
    let (theta , eq) := q in
    let F := first a in
    let G := first b in
    let H := first c in
    let alpha := second a in
    let beta := second b in
    let gamma := second c in
    let both := \ (v : D) → concat W (F v) (G v) (H v) (eta v) (theta v) in
    let append := concat W y (G x) (H x) in
    let mp := concat W y (F x) (G x) alpha (eta x) in
    let m := concat W y (F x) (H x) alpha (both x) in
    let agreement := triple-concat (y = H x) m (append mp (theta x)) (append beta (theta x)) gamma
      (rev-associative-concat W y (F x) (G x) (H x) alpha (eta x) (theta x))
      (ap (y = G x) (y = H x) mp beta (\ h → append h (theta x)) ep)
      eq in
    (both , agreement)

#def pointed-map-path-certificate-concat uses (D W x y)
  ( a b c : pointed-map-type-at D W x y)
  ( p : a = b)
  ( q : b = c)
  : pointed-map-path-certificate a c (concat (pointed-map-type-at D W x y) a b c p q) =
    compose-pointed-map-certificates a b c (pointed-map-path-certificate a b p)
      (pointed-map-path-certificate b c q)
  :=
    let P := pointed-map-type-at D W x y in
    let H := \ (b' c' : P) (p' : a = b') (q' : b' = c') →
      pointed-map-path-certificate a c' (concat P a b' c' p' q') =
        compose-pointed-map-certificates a b' c' (pointed-map-path-certificate a b' p')
          (pointed-map-path-certificate b' c' q') in
    ind-path P a
      (\ b' p' → (c' : P) → (q' : b' = c') → H b' c' p' q')
      (\ c' q' → ind-path P a (\ c'' q'' → H a c'' refl q'') refl c' q')
      b p c q

#def action-of-composed-pointed-map-certificates uses (D W x y)
  ( funext : FunExt)
  ( ell : x = x)
  ( a b c : pointed-map-type-at D W x y)
  ( A : pointed-map-homotopy-type D W x y a b)
  ( B : pointed-map-homotopy-type D W x y b c)
  : let L := pointed-map-loop-action D W x y ell in
    let C := y = y in
    let act := \ (r s : pointed-map-type-at D W x y) (certificate : pointed-map-homotopy-type D W x y r s) →
      conjugated-ap-loops-agree-for-homotopy D W (first r) (first s)
        (first certificate) x y (second r) (second s) (second certificate) ell in
    act a c (compose-pointed-map-certificates a b c A B) =
      concat C (L a) (L b) (L c) (act a b A) (act b c B)
  :=
    let P := pointed-map-type-at D W x y in
    let T := pointed-map-homotopy-type D W x y in
    let E := equiv-pointed-maps-path-homotopy D W x y funext in
    let I := \ (r s : P) → first (inv-equiv (r = s) (T r s) (E r s)) in
    let p := I a b A in
    let q := I b c B in
    let both := concat P a b c p q in
    let from := pointed-map-path-certificate a c both in
    let d := pointed-map-path-certificate a b p in
    let e := pointed-map-path-certificate b c q in
    let cb := compose-pointed-map-certificates a b c d e in
    let cb' := compose-pointed-map-certificates a b c A e in
    let cb'' := compose-pointed-map-certificates a b c A B in
    let comp-cert := \ (r s : P) (z' : T r s) →
      let p' := I r s z' in
      concat (T r s) (pointed-map-path-certificate r s p') (first (E r s) p') z'
        (rev (T r s) (first (E r s) p') (pointed-map-path-certificate r s p')
          (pointed-map-path-certificate-computes D W x y funext r s p'))
        (inv-equiv-cancel' (r = s) (T r s) (E r s) z') in
    let first-cert := comp-cert a b A in
    let second-cert := comp-cert b c B in
    let total-cert := triple-concat (T a c) from cb cb' cb''
      (pointed-map-path-certificate-concat a b c p q)
      (ap (T a b) (T a c) d A (\ h → compose-pointed-map-certificates a b c h e) first-cert)
      (ap (T b c) (T a c) e B (compose-pointed-map-certificates a b c A) second-cert) in
    let L := pointed-map-loop-action D W x y ell in
    let C := y = y in
    let act := \ (r s : P) (certificate : T r s) →
      conjugated-ap-loops-agree-for-homotopy D W (first r) (first s)
        (first certificate) x y (second r) (second s) (second certificate) ell in
    let main := ap P C a c L both in
    let le := ap P C a b L p in
    let ri := ap P C b c L q in
    let piece := \ (u : L a = L b) (v : L b = L c) → concat C (L a) (L b) (L c) u v in
    quintuple-concat (L a = L c) (act a c cb'') (act a c from) main
      (piece le ri) (piece (act a b A) ri) (piece (act a b A) (act b c B))
      (ap (T a c) (L a = L c) cb'' from (act a c) (rev (T a c) from cb'' total-cert))
      (rev (L a = L c) main (act a c from)
        (pointed-map-actual-path-acts-by-conjugation-comparison D W x y ell a c both))
      (ap-concat P C a b c L p q)
      (ap (L a = L b) (L a = L c) le (act a b A) (\ u → piece u ri)
        (conjugation-comparison-is-action-of-pointed-homotopy D W x y funext ell a b A))
      (ap (L b = L c) (L a = L c) ri (act b c B) (piece (act a b A))
        (conjugation-comparison-is-action-of-pointed-homotopy D W x y funext ell b c B))

#end composition-of-pointed-map-certificates
```
