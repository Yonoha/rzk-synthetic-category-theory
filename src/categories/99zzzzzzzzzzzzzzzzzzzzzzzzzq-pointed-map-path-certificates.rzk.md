# Pointed homotopies as actual paths of marked maps

```rzk
#lang rzk-1

#section pointed-map-path-certificates

#variables D W : U
#variable x : D
#variable y : W

#def pointed-map-homotopy-type uses (D W x y)
  ( a b : pointed-map-type-at D W x y)
  : U
  :=
    Σ (H : (v : D) → first a v = first b v) ,
      concat W y (first a x) (first b x) (second a) (H x) = second b

#def pointed-map-transport-certificate-equiv uses (D W x y)
  ( F G : D → W)
  ( p : y = F x)
  ( q : y = G x)
  ( E : F = G)
  : Equiv
      (transport (D → W) (\ K → y = K x) F G E p = q)
      (concat W y (F x) (G x) p (htpy-eq D (\ _ → W) F G E x) = q)
  :=
    let P := \ (K : D → W) → y = K x in
    ind-path (D → W) F
      (\ G' E' → (q' : P G') →
        Equiv (transport (D → W) P F G' E' p = q')
          (concat W y (F x) (G' x) p (htpy-eq D (\ _ → W) F G' E' x) = q'))
      (\ q' → (identity (p = q') , is-equiv-identity (p = q'))) G E q

#def equiv-pointed-maps-path-homotopy uses (D W x y)
  ( funext : FunExt)
  ( a b : pointed-map-type-at D W x y)
  : Equiv (a = b) (pointed-map-homotopy-type a b)
  :=
    let F := first a in
    let G := first b in
    let P := \ (K : D → W) → y = K x in
    let m := second a in
    let n := second b in
    let H := (v : D) → F v = G v in
    let Z := \ (h : H) → concat W y (F x) (G x) m (h x) = n in
    let T0 := Eq-Σ (D → W) P a b in
    let T1 := Σ (E : F = G) , Z (htpy-eq D (\ _ → W) F G E) in
    let T2 := pointed-map-homotopy-type a b in
    let first-equiv := extensionality-Σ (D → W) P a b in
    let second-equiv := total-equiv-family-of-equiv (F = G)
      (\ E → transport (D → W) P F G E m = n)
      (\ E → Z (htpy-eq D (\ _ → W) F G E))
      (pointed-map-transport-certificate-equiv F G m n) in
    let third-equiv := equiv-total-pullback-is-equiv (F = G) H
      (htpy-eq D (\ _ → W) F G) (funext D (\ _ → W) F G) Z in
    equiv-triple-comp (a = b) T0 T1 T2 first-equiv second-equiv third-equiv

#def pointed-map-path-certificate-computes uses (D W x y)
  ( funext : FunExt)
  ( a b : pointed-map-type-at D W x y)
  ( p : a = b)
  : first (equiv-pointed-maps-path-homotopy funext a b) p =
    (pointed-map-path-outside-homotopy D W x y a b p , pointed-map-path-outside-mark D W x y a b p)
  :=
    ind-path (pointed-map-type-at D W x y) a
      (\ b' p' → first (equiv-pointed-maps-path-homotopy funext a b') p' =
        (pointed-map-path-outside-homotopy D W x y a b' p' , pointed-map-path-outside-mark D W x y a b' p'))
      refl b p

#def conjugation-comparison-is-action-of-pointed-homotopy uses (D W x y)
  ( funext : FunExt)
  ( ell : x = x)
  ( a b : pointed-map-type-at D W x y)
  ( C : pointed-map-homotopy-type a b)
  : let E := equiv-pointed-maps-path-homotopy funext a b in
    let p := first (inv-equiv (a = b) (pointed-map-homotopy-type a b) E) C in
    ap (pointed-map-type-at D W x y) (y = y) a b (pointed-map-loop-action D W x y ell) p =
      conjugated-ap-loops-agree-for-homotopy D W (first a) (first b) (first C) x y (second a) (second b)
        (second C) ell
  :=
    let T := pointed-map-homotopy-type a b in
    let E := equiv-pointed-maps-path-homotopy funext a b in
    let p := first (inv-equiv (a = b) T E) C in
    let L := pointed-map-loop-action D W x y ell in
    let R := \ (h : T) → conjugated-ap-loops-agree-for-homotopy D W (first a) (first b)
      (first h) x y (second a) (second b) (second h) ell in
    let data : T :=
      (pointed-map-path-outside-homotopy D W x y a b p , pointed-map-path-outside-mark D W x y a b p) in
    let from := first E p in
    let e := pointed-map-path-certificate-computes funext a b p in
    let C-eq := concat T data from C (rev T from data e) (inv-equiv-cancel' (a = b) T E C) in
    concat (L a = L b) (ap (pointed-map-type-at D W x y) (y = y) a b L p) (R data) (R C)
      (pointed-map-actual-path-acts-by-conjugation-comparison D W x y ell a b p)
      (ap T (L a = L b) data C R C-eq)

#end pointed-map-path-certificates
```
