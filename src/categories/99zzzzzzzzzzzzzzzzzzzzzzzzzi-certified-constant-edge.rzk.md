# The full ExtExt certificate on a constant edge

```rzk
#lang rzk-1

#def constant-shape-path-components
  ( U0 : U)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( x y : U0)
  ( p : x = y)
  : let F := (j : phi) → U0 in
    let c := \ (v : U0) (j : phi) → v in
    ext-htpy-eq I phi (\ _ → ⊥) (\ _ → U0) (\ _ → recBOT)
      (c x) (c y) (ap U0 F x y c p) = (\ (j : phi) → p)
  :=
    let F := (j : phi) → U0 in
    let c := \ (v : U0) (j : phi) → v in
    ind-path U0 x
      (\ y' p' → ext-htpy-eq I phi (\ _ → ⊥) (\ _ → U0) (\ _ → recBOT)
        (c x) (c y') (ap U0 F x y' c p') = (\ (j : phi) → p'))
      refl y p

#def certified-constant-shape-path
  ( extext : ExtExt)
  ( U0 : U)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( x y : U0)
  ( p : x = y)
  : let F := (j : phi) → U0 in
    let c := \ (v : U0) (j : phi) → v in
    let P := c x = c y in
    let Q := (j : phi) → x = y in
    let components := ext-htpy-eq I phi (\ _ → ⊥) (\ _ → U0) (\ _ → recBOT) (c x) (c y) in
    let e := extext I phi (\ _ → ⊥) (\ _ → U0) (\ _ → recBOT) (c x) (c y) in
    let values := \ (j : phi) → p in
    let from : fib P Q components values :=
      (first (second e) values , second (second e) values) in
    let to : fib P Q components values :=
      (ap U0 F x y c p , constant-shape-path-components U0 I phi x y p) in
    from = to
  :=
    let F := (j : phi) → U0 in
    let c := \ (v : U0) (j : phi) → v in
    let P := c x = c y in
    let Q := (j : phi) → x = y in
    let components := ext-htpy-eq I phi (\ _ → ⊥) (\ _ → U0) (\ _ → recBOT) (c x) (c y) in
    let e := extext I phi (\ _ → ⊥) (\ _ → U0) (\ _ → recBOT) (c x) (c y) in
    let values := \ (j : phi) → p in
    let from : fib P Q components values :=
      (first (second e) values , second (second e) values) in
    let to : fib P Q components values :=
      (ap U0 F x y c p , constant-shape-path-components U0 I phi x y p) in
    all-elements-equal-is-contr (fib P Q components values)
      (is-contr-map-is-equiv P Q components e values) from to
```
