# The commutation path with prescribed transported legs

The normalization used in the converse of Cnossen, Theorem 4.2.2,
transports the square along the recovered apex and uses the specified
paths on the two legs. Here we compute the actual resulting path in
the transported apex. See also Cnossen, Definition 1.3.13, and HoTT
Book, §2.7.

```rzk
#lang rzk-1

#def transport-span-composite
  ( A : U)
  ( seg-A : is-segal A)
  ( x y : A)
  ( f : hom A x y)
  ( a : A)
  ( b : A)
  ( e : a = b)
  ( r : hom A y a)
  : transport A (hom A x) a b e (comp-is-segal A seg-A x y a f r) =
    comp-is-segal A seg-A x y b f (transport A (hom A y) a b e r)
  :=
    ind-path A a
      (\ b' e' → transport A (hom A x) a b' e' (comp-is-segal A seg-A x y a f r) =
        comp-is-segal A seg-A x y b' f (transport A (hom A y) a b' e' r)) refl b e

#section prescribed-path-computation

#variable A : U
#variable seg-A : is-segal A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def transported-span-square-path uses (A seg-A x y w f g)
  ( v u : A)
  ( e : v = u)
  ( r : hom A y v)
  ( s : hom A w v)
  ( p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s)
  : let r' := transport A (hom A y) v u e r in
    let s' := transport A (hom A w) v u e s in
    comp-is-segal A seg-A x y u f r' = comp-is-segal A seg-A x w u g s'
  :=
    ind-path A v
      (\ u' e' →
        comp-is-segal A seg-A x y u' f (transport A (hom A y) v u' e' r) =
        comp-is-segal A seg-A x w u' g (transport A (hom A w) v u' e' s))
      p u e

#def computation-for-prescribed-transported-square-path uses (A seg-A x y w f g)
  ( v u : A)
  ( e : v = u)
  ( r : hom A y v)
  ( s : hom A w v)
  ( d : span-cocone-data A seg-A x y w f g u)
  ( hr : transport A (hom A y) v u e r = first (second d))
  ( hs : transport A (hom A w) v u e s = first d)
  : let W := hom A x u in
    let F := comp-is-segal A seg-A x y u f in
    let G := comp-is-segal A seg-A x w u g in
    let r' := transport A (hom A y) v u e r in
    let s' := transport A (hom A w) v u e s in
    let q := first (span-cocone-with-prescribed-transported-legs A seg-A x y w f g
      v u e r s d hr hs) in
    transported-span-square-path v u e r s q =
      path-with-endpoint-comparisons W (F r') (F (first (second d))) (G (first d)) (G s')
        (ap (hom A y u) W r' (first (second d)) F hr)
        (second (second d))
        (ap (hom A w u) W s' (first d) G hs)
  :=
    let C := span-cocone-data A seg-A x y w f g in
    let Goal := \ (u' : A) (e' : v = u') (d' : C u')
      (pr : transport A (hom A y) v u' e' r = first (second d'))
      (ps : transport A (hom A w) v u' e' s = first d') →
      let W := hom A x u' in
      let F := comp-is-segal A seg-A x y u' f in
      let G := comp-is-segal A seg-A x w u' g in
      let r' := transport A (hom A y) v u' e' r in
      let s' := transport A (hom A w) v u' e' s in
      let q := first (span-cocone-with-prescribed-transported-legs A seg-A x y w f g
        v u' e' r s d' pr ps) in
      transported-span-square-path v u' e' r s q =
        path-with-endpoint-comparisons W (F r') (F (first (second d'))) (G (first d')) (G s')
          (ap (hom A y u') W r' (first (second d')) F pr)
          (second (second d'))
          (ap (hom A w u') W s' (first d') G ps) in
    let W := hom A x v in
    let F := comp-is-segal A seg-A x y v f in
    let G := comp-is-segal A seg-A x w v g in
    let Base := \ ((s' , (r' , p')) : C v) (pr : r = r') (ps : s = s') →
      ind-path (hom A w v) s
        (\ s'' ps' →
          (r'' : hom A y v) → (pr' : r = r'') →
          (p'' : F r'' = G s'') → Goal v refl (s'' , (r'' , p'')) pr' ps')
        (\ r'' pr' →
          ind-path (hom A y v) r
            (\ r''' pr'' → (p'' : F r''' = G s) → Goal v refl (s , (r''' , p'')) pr'' refl)
            (\ p'' → rev (F r = G s) (concat W (F r) (F r) (G s) refl p'') p''
              (left-unit-concat W (F r) (G s) p''))
            r'' pr')
        s' ps r' pr p' in
    ind-path A v
      (\ u' e' →
        (d' : C u') →
        (pr : transport A (hom A y) v u' e' r = first (second d')) →
        (ps : transport A (hom A w) v u' e' s = first d') → Goal u' e' d' pr ps)
      Base u e d hr hs

#def transported-span-square-path-as-conjugation uses (A seg-A x y w f g)
  ( a b : A)
  ( e : a = b)
  ( r : hom A y a)
  ( s : hom A w a)
  ( q : comp-is-segal A seg-A x y a f r = comp-is-segal A seg-A x w a g s)
  : let W := hom A x b in
    let move := transport A (hom A x) a b e in
    let lhs := comp-is-segal A seg-A x y a f r in
    let rhs := comp-is-segal A seg-A x w a g s in
    let lr := comp-is-segal A seg-A x y b f (transport A (hom A y) a b e r) in
    let ls := comp-is-segal A seg-A x w b g (transport A (hom A w) a b e s) in
    transported-span-square-path a b e r s q =
      change-cone-path-endpoints W (move lhs) (move rhs) lr ls
        (ap (hom A x a) W lhs rhs move q)
        (transport-span-composite A seg-A x y f a b e r)
        (transport-span-composite A seg-A x w g a b e s)
  :=
    let lhs := comp-is-segal A seg-A x y a f r in
    let rhs := comp-is-segal A seg-A x w a g s in
    let X := hom A x a in
    let Goal := \ (b' : A) (e' : a = b') →
      let W := hom A x b' in
      let move := transport A (hom A x) a b' e' in
      let lr := comp-is-segal A seg-A x y b' f (transport A (hom A y) a b' e' r) in
      let ls := comp-is-segal A seg-A x w b' g (transport A (hom A w) a b' e' s) in
      transported-span-square-path a b' e' r s q =
        change-cone-path-endpoints W (move lhs) (move rhs) lr ls
          (ap X W lhs rhs move q)
          (transport-span-composite A seg-A x y f a b' e' r)
          (transport-span-composite A seg-A x w g a b' e' s) in
    let path := ap X X lhs rhs (identity X) q in
    let normalize := concat (lhs = rhs) (concat X lhs lhs rhs refl path) path q
      (left-unit-concat X lhs rhs path) (ap-id X lhs rhs q) in
    ind-path A a Goal (rev (lhs = rhs) (concat X lhs lhs rhs refl path) q normalize) b e

#end prescribed-path-computation

#section transport-square-along-isomorphism

#variable A : U
#variable rezk-A : is-rezk A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def transported-span-square-path-of-isomorphism uses (A rezk-A x y w f g)
  ( a b : A)
  ( j : Iso A (first rezk-A) a b)
  ( r : hom A y a)
  ( s : hom A w a)
  ( q : comp-is-segal A (first rezk-A) x y a f r = comp-is-segal A (first rezk-A) x w a g s)
  : let seg-A := first rezk-A in
    let e := eq-iso-is-rezk A rezk-A a b j in
    let X := hom A x a in
    let W := hom A x b in
    let move := transport A (hom A x) a b e in
    let post := postcomp-is-segal A seg-A a b (first j) x in
    let lhs := comp-is-segal A seg-A x y a f r in
    let rhs := comp-is-segal A seg-A x w a g s in
    let lr := comp-is-segal A seg-A x y b f (transport A (hom A y) a b e r) in
    let ls := comp-is-segal A seg-A x w b g (transport A (hom A w) a b e s) in
    let h := transport-hom-along-rezk-isomorphism A rezk-A x a b j in
    let l := concat W (post lhs) (move lhs) lr (rev W (move lhs) (post lhs) (h lhs))
      (transport-span-composite A seg-A x y f a b e r) in
    let k := concat W (post rhs) (move rhs) ls (rev W (move rhs) (post rhs) (h rhs))
      (transport-span-composite A seg-A x w g a b e s) in
    transported-span-square-path A seg-A x y w f g a b e r s q =
      change-cone-path-endpoints W (post lhs) (post rhs) lr ls (ap X W lhs rhs post q) l k
  :=
    let seg-A := first rezk-A in
    let e := eq-iso-is-rezk A rezk-A a b j in
    let X := hom A x a in
    let W := hom A x b in
    let move := transport A (hom A x) a b e in
    let post := postcomp-is-segal A seg-A a b (first j) x in
    let lhs := comp-is-segal A seg-A x y a f r in
    let rhs := comp-is-segal A seg-A x w a g s in
    let lr := comp-is-segal A seg-A x y b f (transport A (hom A y) a b e r) in
    let ls := comp-is-segal A seg-A x w b g (transport A (hom A w) a b e s) in
    let h := transport-hom-along-rezk-isomorphism A rezk-A x a b j in
    let a0 := transport-span-composite A seg-A x y f a b e r in
    let b0 := transport-span-composite A seg-A x w g a b e s in
    let l := concat W (post lhs) (move lhs) lr (rev W (move lhs) (post lhs) (h lhs)) a0 in
    let k := concat W (post rhs) (move rhs) ls (rev W (move rhs) (post rhs) (h rhs)) b0 in
    let moved := ap X W lhs rhs move q in
    let posted := ap X W lhs rhs post q in
    let near := change-cone-path-endpoints W (move lhs) (move rhs) (post lhs) (post rhs) moved (h lhs) (h rhs) in
    let direct := change-cone-path-endpoints W (move lhs) (move rhs) lr ls moved a0 b0 in
    let change := change-cone-path-endpoints W (move lhs) (move rhs) lr ls moved in
    let both := change (concat W (move lhs) (post lhs) lr (h lhs) l)
                       (concat W (move rhs) (post rhs) ls (h rhs) k) in
    let finish := (\ (u : post lhs = post rhs) → change-cone-path-endpoints W (post lhs) (post rhs) lr ls u l k) in
    let unfold := transported-span-square-path A seg-A x y w f g a b e r s q in
    let undo-l := section-preconcat W (move lhs) (post lhs) lr (h lhs) a0 in
    let undo-r := section-preconcat W (move rhs) (post rhs) ls (h rhs) b0 in
    let remap := concat (lr = ls) both (change a0 (concat W (move rhs) (post rhs) ls (h rhs) k)) direct
      (ap (move lhs = lr) (lr = ls) (concat W (move lhs) (post lhs) lr (h lhs) l) a0
        (\ z' → change z' (concat W (move rhs) (post rhs) ls (h rhs) k)) undo-l)
      (ap (move rhs = ls) (lr = ls) (concat W (move rhs) (post rhs) ls (h rhs) k) b0 (change a0) undo-r) in
    quadruple-concat (lr = ls) unfold direct both (finish near) (finish posted)
      (transported-span-square-path-as-conjugation A seg-A x y w f g a b e r s q)
      (rev (lr = ls) both direct remap)
      (change-cone-path-endpoints-composite W (move lhs) (move rhs) (post lhs) (post rhs) lr ls moved
        (h lhs) (h rhs) l k)
      (ap (post lhs = post rhs) (lr = ls) near posted finish (triple-concat-nat-htpy X W move post h lhs rhs q))

#end transport-square-along-isomorphism
```
