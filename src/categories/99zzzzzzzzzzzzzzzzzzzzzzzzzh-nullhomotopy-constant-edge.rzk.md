# The actual ExtExt nullhomotopy path on a constant edge

```rzk
#lang rzk-1

#def global-section-loop-evaluation
  ( funext : FunExt)
  ( A : U)
  ( D : A → U)
  ( f : (x : A) → D x)
  ( q : (x : A) → f x = f x)
  ( a : A)
  : ap ((x : A) → D x) (D a) f f (\ h → h a) (global-section-loop funext A D f q) = q a
  :=
    let E := (x : A) → D x in
    let P := (x : A) → f x = f x in
    let Q := f a = f a in
    let p := global-section-loop funext A D f q in
    let eval := \ (h : E) → h a in
    let u := htpy-eq A D f f p in
    let m := ind-path E f
      (\ g r → ap E (D a) f g eval r = htpy-eq A D f g r a)
      refl f p in
    concat Q (ap E (D a) f f eval p) (u a) (q a) m
      (ap P Q u q (\ h → h a) (second (second (funext A D f f)) q))

#def chosen-constant-shape-nullhomotopy-path
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( D : A → U)
  ( f : (x : A) → D x)
  ( q : (x : A) → f x = f x)
  ( a : A)
  ( I : CUBE)
  ( phi : I → TOPE)
  : let F := (j : phi) → D a in
    let c := \ (v : D a) (j : phi) → v in
    chosen-path-of-nullhomotopy-family I phi (\ _ → D a) extext (c (f a)) (\ _ → q a) =
      ap (D a) F (f a) (f a) c (q a)
  :=
    let E := (x : A) → D x in
    let F := (j : phi) → D a in
    let c := \ (v : D a) (j : phi) → v in
    let h := f a in
    let eval := \ (s : E) → s a in
    let restrict := \ (s : E) (j : phi) → s a in
    let new := chosen-path-of-nullhomotopy-family I phi (\ _ → D a) extext (c h) (\ _ → q a) in
    let p := global-section-loop funext A D f q in
    let first-step := ap E F f f restrict p in
    let second-step := ap (D a) F h h c (ap E (D a) f f eval p) in
    let last-step := ap (D a) F h h c (q a) in
    triple-concat (c h = c h) new first-step second-step last-step
      (rev (c h = c h) first-step new
        (global-section-loop-restricts-to-shape funext extext A D f q I phi (\ _ → a)))
      (ap-comp E (D a) F f f eval c p)
      (ap (h = h) (c h = c h) (ap E (D a) f f eval p) (q a)
        (ap (D a) F h h c) (global-section-loop-evaluation funext A D f q a))
```
