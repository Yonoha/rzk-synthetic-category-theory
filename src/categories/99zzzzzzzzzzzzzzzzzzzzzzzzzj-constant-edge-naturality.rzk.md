# Exact naturality at a constant edge

```rzk
#lang rzk-1

#def left-right-unit-naturality-computation
  ( W : U)
  ( a b : W)
  ( k : a = b)
  : triple-concat (a = b) (concat W a a b refl k) (concat W a a b refl k) k k
      (concat-eq-left W a a b refl refl refl k) (left-unit-concat W a b k) (concat-eq-right W a b b k refl refl refl) =
      left-unit-concat W a b k
  :=
    ind-path W a
      (\ b' k' → triple-concat (a = b') (concat W a a b' refl k') (concat W a a b' refl k') k' k'
        (concat-eq-left W a a b' refl refl refl k') (left-unit-concat W a b' k') (concat-eq-right W a b' b' k' refl refl refl) =
        left-unit-concat W a b' k')
      refl b k

#section constant-edge-naturality

#variable D : U
#variable W : U
#variable L : D → W
#variable R : D → W
#variable K : (h : Δ¹ → D) → L (h 1₂) = R (h 0₂)

#def naturality-from-constant-edge-certificate
  uses (D W L R K)
  ( x y : D)
  ( p : x = y)
  ( certificate :
    let F := Δ¹ → D in
    let c := \ (v : D) (_ : Δ¹) → v in
    let values := \ (_ : Δ¹) → p in
    fib (c x = c y) ((t : Δ¹) → x = y)
      (ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) (\ _ → D) (\ _ → recBOT) (c x) (c y)) values)
  : let c := \ (v : D) (_ : Δ¹) → v in
    concat W (L x) (L y) (R y) (ap D W x y L p) (K (c y)) =
      concat W (L x) (R x) (R y) (K (c x)) (ap D W x y R p)
  :=
    let F := Δ¹ → D in
    let c := \ (v : D) (_ : Δ¹) → v in
    let a := c x in
    let b := c y in
    let (edge-path , certified) := certificate in
    let H := (t : Δ¹) → x = y in
    let values := \ (_ : Δ¹) → p in
    let pt := ext-htpy-eq 2 (\ s → Δ¹ s) (\ _ → ⊥) (\ _ → D) (\ _ → recBOT) a b edge-path in
    let eval-path := \ (t : Δ¹) →
      concat (x = y) (ap F D a b (\ h → h t) edge-path) (pt t) p
        (ap-eval-edge-family-ext-htpy (\ _ → D) a b edge-path t)
        (ap H (x = y) pt values (\ h → h t) certified) in
    let F0 := \ (h : F) → L (h 1₂) in
    let F1 := \ (h : F) → R (h 0₂) in
    let l := ap D W x y L p in
    let r := ap D W x y R p in
    let lp := \ (j : x = y) → ap D W x y L j in
    let rp := \ (j : x = y) → ap D W x y R j in
    let hL := concat (L x = L y) (ap F W a b F0 edge-path)
      (lp (ap F D a b (\ h → h 1₂) edge-path)) l
      (ap-comp F D W a b (\ h → h 1₂) L edge-path)
      (ap (x = y) (L x = L y) (ap F D a b (\ h → h 1₂) edge-path) p lp (eval-path 1₂)) in
    let hR := concat (R x = R y) (ap F W a b F1 edge-path)
      (rp (ap F D a b (\ h → h 0₂) edge-path)) r
      (ap-comp F D W a b (\ h → h 0₂) R edge-path)
      (ap (x = y) (R x = R y) (ap F D a b (\ h → h 0₂) edge-path) p rp (eval-path 0₂)) in
    naturality-of-homotopy-with-specified-path-actions F W F0 F1 K a b edge-path l r
      (rev (L x = L y) (ap F W a b F0 edge-path) l hL) hR

#def constant-edge-naturality-is-unit-naturality
  uses (D W L R K)
  ( extext : ExtExt)
  ( x y : D)
  ( p : x = y)
  : let c := \ (v : D) (_ : Δ¹) → v in
    let e := extext 2 (\ t → Δ¹ t) (\ _ → ⊥) (\ _ → D) (\ _ → recBOT) (c x) (c y) in
    let values := \ (_ : Δ¹) → p in
    naturality-from-constant-edge-certificate x y p
      (first (second e) values , second (second e) values) =
      nat-htpy D W L R (\ a → K (c a)) x y p
  :=
    let F := Δ¹ → D in
    let c := \ (v : D) (_ : Δ¹) → v in
    let e := extext 2 (\ t → Δ¹ t) (\ _ → ⊥) (\ _ → D) (\ _ → recBOT) (c x) (c y) in
    let values := \ (_ : Δ¹) → p in
    let certificate-type := fib (c x = c y) ((t : Δ¹) → x = y)
      (ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) (\ _ → D) (\ _ → recBOT) (c x) (c y)) values in
    let from : certificate-type := (first (second e) values , second (second e) values) in
    let pure : (y' : D) → (p' : x = y') →
      fib (c x = c y') ((t : Δ¹) → x = y')
        (ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) (\ _ → D) (\ _ → recBOT) (c x) (c y'))
        (\ _ → p') := \ y' p' →
      (ap D F x y' c p' , constant-shape-path-components D 2 (\ t → Δ¹ t) x y' p') in
    let transport-cert := certified-constant-shape-path extext D 2 (\ t → Δ¹ t) x y p in
    let goal := \ (y' : D) (p' : x = y') →
      naturality-from-constant-edge-certificate x y' p' (pure y' p') =
        nat-htpy D W L R (\ a → K (c a)) x y' p' in
    let second-step := ind-path D x goal
      (left-right-unit-naturality-computation W (L x) (R x) (K (c x))) y p in
    let result-type := concat W (L x) (L y) (R y) (ap D W x y L p) (K (c y)) =
      concat W (L x) (R x) (R y) (K (c x)) (ap D W x y R p) in
    concat result-type (naturality-from-constant-edge-certificate x y p from)
      (naturality-from-constant-edge-certificate x y p (pure y p))
      (nat-htpy D W L R (\ a → K (c a)) x y p)
      (ap certificate-type result-type from (pure y p)
        (naturality-from-constant-edge-certificate x y p) transport-cert)
      second-step

#end constant-edge-naturality
```
