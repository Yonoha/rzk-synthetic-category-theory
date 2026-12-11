# Endpoint changes on the path of a mapped homotopy pullback

Changing the specified legs before applying an actual map of cospans
has the same effect as changing the mapped legs after it. The
calculation keeps the path component with its exact endpoint marks.
It is used for the chosen loop-span square in Cnossen, Definition
1.3.13 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section marked-cospan-path

#variables L R W LL RR WW : U
#variable f : L → W
#variable g : R → W
#variable ff : LL → WW
#variable gg : RR → WW
#variable left : L → LL
#variable right : R → RR
#variable middle : W → WW
#variable left-path : (l : L) → ff (left l) = middle (f l)
#variable right-path : (r : R) → middle (g r) = gg (right r)

#def map-cospan-path-with-specified-legs
  uses (L R W LL RR WW f g ff gg left right middle left-path right-path)
  ( l : L)
  ( r : R)
  ( p : f l = g r)
  ( l' : L)
  ( r' : R)
  ( a : l = l')
  ( b : r = r')
  : let path := \ (j : L) (k : R) (q : f j = g k) →
      second (map-fiber-of-cospan L R W LL RR WW f g ff gg left right middle left-path right-path k (j , q)) in
    path l' r' (change-cone-path-endpoints W (f l) (g r) (f l') (g r') p
      (ap L W l l' f a) (ap R W r r' g b)) =
    change-cone-path-endpoints WW (ff (left l)) (gg (right r)) (ff (left l')) (gg (right r'))
      (path l r p)
      (ap L WW l l' (\ j → ff (left j)) a)
      (ap R WW r r' (\ k → gg (right k)) b)
  :=
    let path := \ (j : L) (k : R) (q : f j = g k) →
      second (map-fiber-of-cospan L R W LL RR WW f g ff gg left right middle left-path right-path k (j , q)) in
    let Goal := \ (j : L) (k : R) (alpha : l = j) (beta : r = k) →
      path j k (change-cone-path-endpoints W (f l) (g r) (f j) (g k) p
        (ap L W l j f alpha) (ap R W r k g beta)) =
      change-cone-path-endpoints WW (ff (left l)) (gg (right r)) (ff (left j)) (gg (right k))
        (path l r p)
        (ap L WW l j (\ j' → ff (left j')) alpha)
        (ap R WW r k (\ k' → gg (right k')) beta) in
    let S := ff (left l) in
    let T := gg (right r) in
    let p0 := concat W (f l) (f l) (g r) refl p in
    let q0 := concat WW S S T refl (path l r p) in
    let base : Goal l r refl refl :=
      concat (S = T) (path l r p0) (path l r p) q0
        (ap (f l = g r) (S = T) p0 p (path l r) (left-unit-concat W (f l) (g r) p))
        (rev (S = T) q0 (path l r p) (left-unit-concat WW S T (path l r p))) in
    ind-path L l
      (\ j alpha → (k : R) → (beta : r = k) → Goal j k alpha beta)
      (\ k beta → ind-path R r (\ k' beta' → Goal l k' refl beta') base k beta)
      l' a r' b

#end marked-cospan-path

#section marked-cone-by-a-path

#variables L R W : U
#variable f : L → W
#variable g : R → W

#def cone-path-component-after-leg-projections uses (L R W f g)
  ( c d : Σ (r : R) , fib L W f (g r))
  ( h : c = d)
  : let Cone := Σ (r : R) , fib L W f (g r) in
    let left := \ (q : Cone) → first (second q) in
    let right := \ (q : Cone) → first q in
    let a := ap Cone L c d left h in
    let b := ap Cone R c d right h in
    second (second d) =
      change-cone-path-endpoints W (f (left c)) (g (right c)) (f (left d)) (g (right d))
        (second (second c)) (ap L W (left c) (left d) f a) (ap R W (right c) (right d) g b)
  :=
    let Cone := Σ (r : R) , fib L W f (g r) in
    let left := \ (q : Cone) → first (second q) in
    let right := \ (q : Cone) → first q in
    let u := f (left c) in
    let v := g (right c) in
    let p := second (second c) in
    ind-path Cone c
      (\ d' h' →
        second (second d') =
          change-cone-path-endpoints W u v (f (left d')) (g (right d')) p
            (ap L W (left c) (left d') f (ap Cone L c d' left h'))
            (ap R W (right c) (right d') g (ap Cone R c d' right h')))
      (rev (u = v) (concat W u u v refl p) p (left-unit-concat W u v p)) d h

#end marked-cone-by-a-path

#def applied-function-identity-of-homotopy
  ( funext : FunExt)
  ( X : U)
  ( D : X → U)
  ( f g : (x : X) → D x)
  ( H : (x : X) → f x = g x)
  : f = g
  := first (inv-equiv (f = g) ((x : X) → f x = g x) (equiv-FunExt funext X D f g)) H

#section represented-homotopy-computation

#variable funext : FunExt
#variable A : U
#variable a : A
#variable C : A → U
#variables F G : (t : A) → hom A t a → C t

#def evaluation-of-representable-homotopy uses (funext A a C F G)
  ( H : (t : A) → (h : hom A t a) → F t h = G t h)
  : let D := \ (t : A) → hom A t a → C t in
    let T := (t : A) → D t in
    let lines := \ (t : A) → applied-function-identity-of-homotopy funext (hom A t a) (\ _ → C t) (F t) (G t) (H t) in
    let p := applied-function-identity-of-homotopy funext A D F G lines in
    (t : A) → (h : hom A t a) →
      ap T (C t) F G (\ K → K t h) p = H t h
  :=
    let D := \ (t : A) → hom A t a → C t in
    let T := (t : A) → D t in
    let lines := \ (t : A) → applied-function-identity-of-homotopy funext (hom A t a) (\ _ → C t) (F t) (G t) (H t) in
    let p := applied-function-identity-of-homotopy funext A D F G lines in
    let upper := inv-equiv-cancel' (F = G) ((t : A) → F t = G t)
      (equiv-FunExt funext A D F G) lines in
    \ t h →
      let P := (F t h = G t h) in
      let t-path := htpy-eq A D F G p t in
      let act := \ (q : F t = G t) → htpy-eq (hom A t a) (\ _ → C t) (F t) (G t) q h in
      let lower-hom := inv-equiv-cancel' (F t = G t) ((k : hom A t a) → F t k = G t k)
        (equiv-FunExt funext (hom A t a) (\ _ → C t) (F t) (G t)) (H t) in
      let lower := ap ((k : hom A t a) → F t k = G t k) P
        (htpy-eq (hom A t a) (\ _ → C t) (F t) (G t) (lines t)) (H t) (\ K → K h) lower-hom in
      let evaluates := ind-path T F
        (\ G' q → ap T (C t) F G' (\ K → K t h) q =
          htpy-eq (hom A t a) (\ _ → C t) (F t) (G' t) (htpy-eq A D F G' q t) h)
        refl G p in
      triple-concat P (ap T (C t) F G (\ K → K t h) p) (act t-path) (act (lines t)) (H t h) evaluates
        (ap (F t = G t) P t-path (lines t) act
          (ap ((t' : A) → F t' = G t') (F t = G t) (htpy-eq A D F G p) lines (\ K → K t) upper))
        lower

#end represented-homotopy-computation

#def contravariant-representable-homotopy-agrees-from-identity
  ( funext : FunExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( a : A)
  ( C : A → U)
  ( contra-C : is-contravariant A C)
  ( F G : (t : A) → hom A t a → C t)
  ( H K : (t : A) → (h : hom A t a) → F t h = G t h)
  ( at-id : H a (id-hom A a) = K a (id-hom A a))
  : (t : A) → (h : hom A t a) → H t h = K t h
  :=
    let D := \ (t : A) → hom A t a → C t in
    let T := (t : A) → D t in
    let encode := \ (L : (t : A) → (h : hom A t a) → F t h = G t h) →
      applied-function-identity-of-homotopy funext A D F G (\ (t : A) → applied-function-identity-of-homotopy funext (hom A t a) (\ _ → C t) (F t) (G t) (L t)) in
    let ev := contra-evid A a C in
    let ev-equiv := contra-yoneda-lemma funext A seg-A a C contra-C in
    let id := id-hom A a in
    let ap-id := ap T (C a) F G ev in
    let compare := triple-concat (ev F = ev G) (ap-id (encode H)) (H a id) (K a id) (ap-id (encode K))
      (evaluation-of-representable-homotopy funext A a C F G H a id)
      at-id (rev (ev F = ev G) (ap-id (encode K)) (K a id)
        (evaluation-of-representable-homotopy funext A a C F G K a id)) in
    let equal := inv-ap-is-emb (F = G) (ev F = ev G) ap-id
      (is-emb-is-equiv (F = G) (ev F = ev G) ap-id
        (second (equiv-ap-is-equiv T (C a) ev ev-equiv F G))) (encode H) (encode K) compare in
    \ t h →
      let eval := ap T (C t) F G (\ Q → Q t h) in
      let P := F t h = G t h in
      triple-concat P (H t h) (eval (encode H)) (eval (encode K)) (K t h)
        (rev P (eval (encode H)) (H t h) (evaluation-of-representable-homotopy funext A a C F G H t h))
        (ap (F = G) P (encode H) (encode K) eval equal)
        (evaluation-of-representable-homotopy funext A a C F G K t h)

#def change-cone-path-through-specified-intermediate-marks
  ( W : U)
  ( a b c d e f : W)
  ( p : a = b)
  ( l : a = c)
  ( r : b = d)
  ( l' : a = e)
  ( r' : b = f)
  : change-cone-path-endpoints W a b e f p l' r' =
    change-cone-path-endpoints W c d e f (change-cone-path-endpoints W a b c d p l r)
      (concat W c a e (rev W a c l) l')
      (concat W d b f (rev W b d r) r')
  :=
    let u := concat W c a e (rev W a c l) l' in
    let v := concat W d b f (rev W b d r) r' in
    let lu := concat W a c e l u in
    let rv := concat W b d f r v in
    let P := change-cone-path-endpoints W a b e f p in
    let chosen := P l' r' in
    let stage-one := P lu r' in
    let stage-two := P lu rv in
    let target := change-cone-path-endpoints W c d e f (change-cone-path-endpoints W a b c d p l r) u v in
    triple-concat (e = f) chosen stage-one stage-two target
      (ap (a = e) (e = f) l' lu (\ d0 → P d0 r')
        (rev (a = e) lu l' (section-preconcat W a c e l l')))
      (ap (b = f) (e = f) r' rv (P lu)
        (rev (b = f) rv r' (section-preconcat W b d f r r')))
      (change-cone-path-endpoints-composite W a b c d e f p l r u v)

#section image-of-a-specified-boundary-path

#variables L R W LL RR WW : U
#variable f : L → W
#variable g : R → W
#variable ff : LL → WW
#variable gg : RR → WW
#variable left : L → LL
#variable right : R → RR
#variable middle : W → WW
#variable left-path : (l : L) → ff (left l) = middle (f l)
#variable right-path : (r : R) → middle (g r) = gg (right r)

#def cospan-image-path-of-a-specified-cone
  uses (L R W LL RR WW f g ff gg left right middle left-path right-path)
  ( l : L)
  ( r : R)
  ( p : f l = g r)
  ( l' : L)
  ( r' : R)
  ( u : l = l')
  ( v : r = r')
  ( b : Σ (r0 : RR) , fib LL WW ff (gg r0))
  ( e : map-homotopy-pullback-of-cospans L R W LL RR WW f g ff gg left right middle left-path right-path
    (r , (l , p)) = b)
  : let E := map-homotopy-pullback-of-cospans L R W LL RR WW f g ff gg left right middle left-path right-path in
    let Cone := Σ (r0 : RR) , fib LL WW ff (gg r0) in
    let a := E (r , (l , p)) in
    let top := \ (q : Cone) → first (second q) in
    let low := \ (q : Cone) → first q in
    let l0 := ap LL WW (left l) (top b) ff (ap Cone LL a b top e) in
    let r0 := ap RR WW (right r) (low b) gg (ap Cone RR a b low e) in
    let a0 := ff (left l) in
    let a1 := gg (right r) in
    let b0 := ff (top b) in
    let b1 := gg (low b) in
    let c0 := ff (left l') in
    let c1 := gg (right r') in
    let l1 := ap L WW l l' (\ j → ff (left j)) u in
    let r1 := ap R WW r r' (\ j → gg (right j)) v in
    let p' := change-cone-path-endpoints W (f l) (g r) (f l') (g r') p (ap L W l l' f u) (ap R W r r' g v) in
    second (second (E (r' , (l' , p')))) =
      change-cone-path-endpoints WW b0 b1 c0 c1 (second (second b))
        (concat WW b0 a0 c0 (rev WW a0 b0 l0) l1)
        (concat WW b1 a1 c1 (rev WW a1 b1 r0) r1)
  :=
    let E := map-homotopy-pullback-of-cospans L R W LL RR WW f g ff gg left right middle left-path right-path in
    let Cone := Σ (r0 : RR) , fib LL WW ff (gg r0) in
    let a := E (r , (l , p)) in
    let top := \ (q : Cone) → first (second q) in
    let low := \ (q : Cone) → first q in
    let l0 := ap LL WW (left l) (top b) ff (ap Cone LL a b top e) in
    let r0 := ap RR WW (right r) (low b) gg (ap Cone RR a b low e) in
    let a0 := ff (left l) in
    let a1 := gg (right r) in
    let b0 := ff (top b) in
    let b1 := gg (low b) in
    let c0 := ff (left l') in
    let c1 := gg (right r') in
    let l1 := ap L WW l l' (\ j → ff (left j)) u in
    let r1 := ap R WW r r' (\ j → gg (right j)) v in
    let p' := change-cone-path-endpoints W (f l) (g r) (f l') (g r') p (ap L W l l' f u) (ap R W r r' g v) in
    let raw := second (second a) in
    let moved := change-cone-path-endpoints WW a0 a1 c0 c1 raw l1 r1 in
    let mid := change-cone-path-endpoints WW a0 a1 b0 b1 raw l0 r0 in
    let replace-path := \ (j : b0 = b1) → change-cone-path-endpoints WW b0 b1 c0 c1 j
      (concat WW b0 a0 c0 (rev WW a0 b0 l0) l1)
      (concat WW b1 a1 c1 (rev WW a1 b1 r0) r1) in
    let actual := second (second b) in
    triple-concat (c0 = c1) (second (second (E (r' , (l' , p'))))) moved (replace-path mid) (replace-path actual)
      (map-cospan-path-with-specified-legs L R W LL RR WW f g ff gg left right middle left-path right-path l r p l' r' u v)
      (change-cone-path-through-specified-intermediate-marks WW a0 a1 b0 b1 c0 c1 raw l0 r0 l1 r1)
      (ap (b0 = b1) (c0 = c1) mid actual replace-path (rev (b0 = b1) actual mid
        (cone-path-component-after-leg-projections LL RR WW ff gg a b e)))

#end image-of-a-specified-boundary-path
```
