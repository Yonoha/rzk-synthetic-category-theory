# Coherence of the leg paths of a pullback cone

A path of full pullback cones has two actual leg paths. Their
whiskerings satisfy a coherence with the original and final cone
paths. Reassembling the same two leg paths and this coherence
recovers the given dependent cone path. This describes paths in the
actual cones in Cnossen, Definition 1.3.13 and Theorem 4.2.2. See
also HoTT Book, §§2.7 and 4.7.

```rzk
#lang rzk-1

#section cone-path-coherence

#variables D S W : U
#variable post : D → W
#variable target : S → W

#def path-homotopy-pullback-leg-coherence uses (D S W post target)
  ( a b : Σ (v : S) , fib D W post (target v))
  ( e : a = b)
  : let Cone := Σ (v : S) , fib D W post (target v) in
    let u := first (second a) in
    let u' := first (second b) in
    let v := first a in
    let v' := first b in
    let p := ap Cone D a b (\ d → first (second d)) e in
    let q := ap Cone S a b (\ d → first d) e in
    concat W (post u) (target v) (target v') (second (second a)) (ap S W v v' target q) =
      concat W (post u) (post u') (target v') (ap D W u u' post p) (second (second b))
  :=
    let Cone := Σ (v : S) , fib D W post (target v) in
    let u := first (second a) in
    let v := first a in
    let face := second (second a) in
    let P := \ (b' : Cone) (e' : a = b') →
      let p := ap Cone D a b' (\ d → first (second d)) e' in
      let q := ap Cone S a b' (\ d → first d) e' in
      concat W (post u) (target v) (target (first b')) face
        (ap S W v (first b') target q) =
      concat W (post u) (post (first (second b'))) (target (first b'))
        (ap D W u (first (second b')) post p) (second (second b')) in
    ind-path Cone a P
      (rev (post u = target v) (concat W (post u) (post u) (target v) refl face) face
        (left-unit-concat W (post u) (target v) face)) b e

#def reconstruct-homotopy-pullback-cone-path uses (D S W post target)
  ( a b : Σ (v : S) , fib D W post (target v))
  ( e : a = b)
  : a = b
  :=
    let Cone := Σ (v : S) , fib D W post (target v) in
    let p := ap Cone D a b (\ d → first (second d)) e in
    let q := ap Cone S a b (\ d → first d) e in
    path-in-homotopy-pullback-from-leg-paths D S W post target
      (first (second a)) (first (second b)) (first a) (first b) p q
      (second (second a)) (second (second b)) (path-homotopy-pullback-leg-coherence a b e)

#def reconstructed-homotopy-pullback-cone-path-computes uses (D S W post target)
  ( a b : Σ (v : S) , fib D W post (target v))
  ( e : a = b)
  : reconstruct-homotopy-pullback-cone-path a b e = e
  :=
    let F := \ (v : S) → fib D W post (target v) in
    let Cone := Σ (v : S) , F v in
    let u := first (second a) in
    let v := first a in
    let face := second (second a) in
    let P := post u = target v in
    let prefixed := concat W (post u) (post u) (target v) refl face in
    let left-unit := left-unit-concat W (post u) (target v) face in
    let back := rev P prefixed face left-unit in
    let cancel := concat P face prefixed face back left-unit in
    let insert : P → F v := \ (k : P) → (u , k) in
    let inner := ap P (F v) face face insert cancel in
    let inner-refl := ap (face = face) ((u , face) =_{F v} (u , face)) cancel refl
      (ap P (F v) face face insert) (left-inverse-concat P prefixed face left-unit) in
    let lift := \ (e0 : (u , face) =_{F v} (u , face)) →
      eq-pair S F (v , (u , face)) (v , (u , face))
        (refl , concat (F v) (u , face) (u , face) (u , face) refl e0) in
    let base : reconstruct-homotopy-pullback-cone-path a a refl = refl :=
      ap ((u , face) =_{F v} (u , face)) (a = a) inner refl lift inner-refl in
    ind-path Cone a (\ b' e' → reconstruct-homotopy-pullback-cone-path a b' e' = e') base b e

#variable X : U
#variable top : X → D
#variable left : X → S
#variable square : (x : X) → post (top x) = target (left x)

#def pullback-cone-induced-by-square uses (D S W post target X top left square)
  ( x : X)
  : Σ (v : S) , fib D W post (target v)
  := (left x , (top x , square x))

#def coherence-of-classified-source-path uses (D S W post target X top left square)
  ( x y : X)
  ( p : x = y)
  : let C := Σ (v : S) , fib D W post (target v) in
    let E := pullback-cone-induced-by-square in
    let c := E x in
    let d := E y in
    let ep := ap X C x y E p in
    let L := \ (e : C) → first e in
    let T := \ (e : C) → first (second e) in
    let raw-left := ap C S c d L ep in
    let raw-top := ap C D c d T ep in
    let F := \ (k : X) → post (top k) in
    let G := \ (k : X) → target (left k) in
    let gl := ap S W (left x) (left y) target raw-left in
    let ft := ap D W (top x) (top y) post raw-top in
    let gl' := ap X W x y G p in
    let ft' := ap X W x y F p in
    let front := \ (q : G x = G y) → concat W (F x) (G x) (G y) (square x) q in
    let back := \ (q : F x = F y) → concat W (F x) (F y) (G y) q (square y) in
    let eq-left := concat (G x = G y) gl
      (ap S W (left x) (left y) target (ap X S x y left p)) gl'
      (ap (left x = left y) (G x = G y) raw-left (ap X S x y left p)
        (ap S W (left x) (left y) target) (rev-ap-comp X C S x y E L p))
      (rev-ap-comp X S W x y left target p) in
    let eq-top := concat (F x = F y) ft
      (ap D W (top x) (top y) post (ap X D x y top p)) ft'
      (ap (top x = top y) (F x = F y) raw-top (ap X D x y top p)
        (ap D W (top x) (top y) post) (rev-ap-comp X C D x y E T p))
      (rev-ap-comp X D W x y top post p) in
    path-homotopy-pullback-leg-coherence c d ep =
      path-with-endpoint-comparisons (F x = G y) (front gl) (front gl') (back ft') (back ft)
        (ap (G x = G y) (F x = G y) gl gl' front eq-left)
        (rev-nat-htpy X W F G square x y p)
        (ap (F x = F y) (F x = G y) ft ft' back eq-top)
  :=
    let C := Σ (v : S) , fib D W post (target v) in
    let E := pullback-cone-induced-by-square in
    let c := E x in
    let L := \ (e : C) → first e in
    let T := \ (e : C) → first (second e) in
    let F := \ (k : X) → post (top k) in
    let G := \ (k : X) → target (left k) in
    let Goal := \ (y' : X) (p' : x = y') →
      let d := E y' in
      let ep := ap X C x y' E p' in
      let raw-left := ap C S c d L ep in
      let raw-top := ap C D c d T ep in
      let gl := ap S W (left x) (left y') target raw-left in
      let ft := ap D W (top x) (top y') post raw-top in
      let gl' := ap X W x y' G p' in
      let ft' := ap X W x y' F p' in
      let front := \ (q : G x = G y') → concat W (F x) (G x) (G y') (square x) q in
      let back := \ (q : F x = F y') → concat W (F x) (F y') (G y') q (square y') in
      let eq-left := concat (G x = G y') gl
        (ap S W (left x) (left y') target (ap X S x y' left p')) gl'
        (ap (left x = left y') (G x = G y') raw-left (ap X S x y' left p')
          (ap S W (left x) (left y') target) (rev-ap-comp X C S x y' E L p'))
        (rev-ap-comp X S W x y' left target p') in
      let eq-top := concat (F x = F y') ft
        (ap D W (top x) (top y') post (ap X D x y' top p')) ft'
        (ap (top x = top y') (F x = F y') raw-top (ap X D x y' top p')
          (ap D W (top x) (top y') post) (rev-ap-comp X C D x y' E T p'))
        (rev-ap-comp X D W x y' top post p') in
      path-homotopy-pullback-leg-coherence c d ep =
        path-with-endpoint-comparisons (F x = G y') (front gl) (front gl') (back ft') (back ft)
          (ap (G x = G y') (F x = G y') gl gl' front eq-left)
          (rev-nat-htpy X W F G square x y' p')
          (ap (F x = F y') (F x = G y') ft ft' back eq-top) in
    let co := rev-nat-htpy X W F G square x x refl in
    let prefixed := concat W (F x) (F x) (G x) refl (square x) in
    let lu := left-unit-concat (F x = G x) (square x) prefixed co in
    ind-path X x Goal (rev ((square x) = prefixed)
      (concat (F x = G x) (square x) (square x) prefixed refl co) co lu) y p

#end cone-path-coherence
```
