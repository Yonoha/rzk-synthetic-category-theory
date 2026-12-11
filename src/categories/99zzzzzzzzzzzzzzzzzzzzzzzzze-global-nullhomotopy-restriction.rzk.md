# Shape restriction of a single path of nullhomotopy sections

```rzk
#lang rzk-1

#def global-section-loop
  ( funext : FunExt)
  ( A : U)
  ( D : A → U)
  ( f : (x : A) → D x)
  ( q : (x : A) → f x = f x)
  : f = f
  := first (second (funext A D f f)) q

#def global-section-loop-restricts-to-shape
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( D : A → U)
  ( f : (x : A) → D x)
  ( q : (x : A) → f x = f x)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( k : (j : phi) → A)
  : let E := (x : A) → D x in
    let F := (j : phi) → D (k j) in
    let restrict := \ (h : E) (j : phi) → h (k j) in
    ap E F f f restrict (global-section-loop funext A D f q) =
      chosen-path-of-nullhomotopy-family I phi (\ j → D (k j)) extext (restrict f) (\ j → q (k j))
  :=
    let E := (x : A) → D x in
    let D' := \ (j : phi) → D (k j) in
    let F := (j : phi) → D' j in
    let restrict := \ (h : E) (j : phi) → h (k j) in
    let f' := restrict f in
    let P := (x : A) → f x = f x in
    let Q := (j : phi) → f' j = f' j in
    let R := \ (h : P) (j : phi) → h (k j) in
    let old := global-section-loop funext A D f q in
    let new := chosen-path-of-nullhomotopy-family I phi D' extext f' (R q) in
    let from := ap E F f f restrict old in
    let unroll := ext-htpy-eq I phi (\ _ → ⊥) D' (\ _ → recBOT) f' f' in
    let unroll-equiv := extext I phi (\ _ → ⊥) D' (\ _ → recBOT) f' f' in
    let agrees := ind-path E f
      (\ g p → ext-htpy-eq I phi (\ _ → ⊥) D' (\ _ → recBOT) f' (restrict g)
        (ap E F f g restrict p) = (\ (j : phi) → htpy-eq A D f g p (k j)))
      refl f old in
    let compute-old := second (second (funext A D f f)) q in
    let compute-new := chosen-path-of-nullhomotopy-family-computation I phi D' extext f' (R q) in
    inv-ap-is-emb (f' = f') Q unroll (is-emb-is-equiv (f' = f') Q unroll unroll-equiv) from new
      (triple-concat Q (unroll from) (R (htpy-eq A D f f old)) (R q) (unroll new)
        agrees (ap P Q (htpy-eq A D f f old) q R compute-old)
        (rev Q (unroll new) (R q) compute-new))
```
