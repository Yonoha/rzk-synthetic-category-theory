# The path of a pointed action on paths

For a family of maps with two marked values, the actual path of the
induced action on paths is the naturality square of the family,
with both marks carried over the parameter path. The comparison
retains the specified naturality path rather than just its endpoints.
This is the path calculation used for actual loop squares in
Cnossen, Definitions 1.3.13 and 4.1.6 and Theorem 4.2.2.
See also HoTT Book, Lemma 2.4.3.

```rzk
#lang rzk-1

#def path-of-marked-path-actions
  ( W : U)
  ( x y x' y' a b : W)
  ( p : x = y)
  ( p' : x' = y')
  ( u : x = x')
  ( v : y = y')
  ( l : x = a)
  ( r : y = b)
  ( l' : x' = a)
  ( r' : y' = b)
  ( left-mark : l = concat W x x' a u l')
  ( right-mark : r = concat W y y' b v r')
  ( naturality : change-cone-path-endpoints W x y x' y' p u v = p')
  : change-cone-path-endpoints W x y a b p l r =
    change-cone-path-endpoints W x' y' a b p' l' r'
  :=
    let left := concat W x x' a u l' in
    let right := concat W y y' b v r' in
    let face := change-cone-path-endpoints W x y x' y' p u v in
    let Src := a = b in
    let original := change-cone-path-endpoints W x y a b p in
    let shifted := \ (q : x' = y') → change-cone-path-endpoints W x' y' a b q l' r' in
    quadruple-concat Src (original l r) (original left r) (original left right) (shifted face) (shifted p')
      (ap (x = a) Src l left (\ k → original k r) left-mark)
      (ap (y = b) Src r right (original left) right-mark)
      (change-cone-path-endpoints-composite W x y x' y' a b p u v l' r')
      (ap (x' = y') Src face p' shifted naturality)

#def marked-parameter-path-naturality
  ( I W : U)
  ( f : I → W)
  ( a : W)
  ( mark : (i : I) → f i = a)
  ( i j : I)
  ( e : i = j)
  : mark i = concat W (f i) (f j) a (ap I W i j f e) (mark j)
  :=
    ind-path I i
      (\ j' e' → mark i = concat W (f i) (f j') a (ap I W i j' f e') (mark j'))
      (rev (f i = a) (concat W (f i) (f i) a refl (mark i)) (mark i)
        (left-unit-concat W (f i) a (mark i))) j e

#def triple-concat-naturality-of-refl-homotopy
  ( X W : U)
  ( f : X → W)
  ( x y : X)
  ( p : x = y)
  : triple-concat-nat-htpy X W f f (\ _ → refl) x y p =
    left-unit-concat W (f x) (f y) (ap X W x y f p)
  :=
    ind-path X x
      (\ y' p' → triple-concat-nat-htpy X W f f (\ _ → refl) x y' p' =
        left-unit-concat W (f x) (f y') (ap X W x y' f p')) refl y p

#def path-of-marked-path-actions-refl
  ( W : U)
  ( x y a b : W)
  ( p : x = y)
  ( l : x = a)
  ( r : y = b)
  : path-of-marked-path-actions W x y x y a b p p refl refl l r l r
      (rev (x = a) (concat W x x a refl l) l (left-unit-concat W x a l))
      (rev (y = b) (concat W y y b refl r) r (left-unit-concat W y b r))
      (left-unit-concat W x y p) = refl
  :=
    let Goal := \ (y' a' b' : W) (p' : x = y') (l' : x = a') (r' : y' = b') →
      path-of-marked-path-actions W x y' x y' a' b' p' p' refl refl l' r' l' r'
        (rev (x = a') (concat W x x a' refl l') l' (left-unit-concat W x a' l'))
        (rev (y' = b') (concat W y' y' b' refl r') r' (left-unit-concat W y' b' r'))
        (left-unit-concat W x y' p') = refl in
    ind-path W x
      (\ y' p' → (a' b' : W) → (l' : x = a') → (r' : y' = b') → Goal y' a' b' p' l' r')
      (\ a' b' l' r' →
        ind-path W x
          (\ a'' l'' → (b'' : W) → (r'' : x = b'') → Goal x a'' b'' refl l'' r'')
          (\ b'' r'' → ind-path W x (\ b''' r''' → Goal x x b''' refl refl r''') refl b'' r'')
          a' l' b' r') y p a b l r

#def actual-path-of-marked-parameter-action
  ( I X W : U)
  ( H : I → X → W)
  ( x y : X)
  ( a b : W)
  ( l : (i : I) → H i x = a)
  ( r : (i : I) → H i y = b)
  ( p : x = y)
  ( i j : I)
  ( e : i = j)
  : let act := \ (k : I) → change-cone-path-endpoints W (H k x) (H k y) a b
      (ap X W x y (H k) p) (l k) (r k) in
    let h := \ (d : X) → ap I W i j (\ k → H k d) e in
    ap I (a = b) i j act e =
    path-of-marked-path-actions W (H i x) (H i y) (H j x) (H j y) a b
      (ap X W x y (H i) p) (ap X W x y (H j) p) (h x) (h y) (l i) (r i) (l j) (r j)
      (marked-parameter-path-naturality I W (\ k → H k x) a l i j e)
      (marked-parameter-path-naturality I W (\ k → H k y) b r i j e)
      (triple-concat-nat-htpy X W (H i) (H j) h x y p)
  :=
    let act := \ (k : I) → change-cone-path-endpoints W (H k x) (H k y) a b
      (ap X W x y (H k) p) (l k) (r k) in
    let compare := \ (j' : I) (e' : i = j') →
      let h := \ (d : X) → ap I W i j' (\ k → H k d) e' in
      path-of-marked-path-actions W (H i x) (H i y) (H j' x) (H j' y) a b
        (ap X W x y (H i) p) (ap X W x y (H j') p) (h x) (h y) (l i) (r i) (l j') (r j')
        (marked-parameter-path-naturality I W (\ k → H k x) a l i j' e')
        (marked-parameter-path-naturality I W (\ k → H k y) b r i j' e')
        (triple-concat-nat-htpy X W (H i) (H j') h x y p) in
    let raw := ap X W x y (H i) p in
    let moved := change-cone-path-endpoints W (H i x) (H i y) (H i x) (H i y) raw refl refl in
    let replace := \ (q : moved = raw) →
      path-of-marked-path-actions W (H i x) (H i y) (H i x) (H i y) a b
        raw raw refl refl (l i) (r i) (l i) (r i)
        (marked-parameter-path-naturality I W (\ k → H k x) a l i i refl)
        (marked-parameter-path-naturality I W (\ k → H k y) b r i i refl) q in
    let from := triple-concat-nat-htpy X W (H i) (H i) (\ _ → refl) x y p in
    let to := left-unit-concat W (H i x) (H i y) raw in
    let at-refl := concat (act i = act i) (compare i refl) (replace to) refl
      (ap (moved = raw) (act i = act i) from to replace
        (triple-concat-naturality-of-refl-homotopy X W (H i) x y p))
      (path-of-marked-path-actions-refl W (H i x) (H i y) a b raw (l i) (r i)) in
    ind-path I i (\ j' e' → ap I (a = b) i j' act e' = compare j' e')
      (rev (act i = act i) (compare i refl) refl at-refl) j e
#def cancel-left-of-face-square
  ( W : U)
  ( x y u v : W)
  ( start : x = y)
  ( finish : u = v)
  ( l : x = u)
  ( r : y = v)
  ( square : concat W x y v start r = concat W x u v l finish)
  : change-cone-path-endpoints W x y u v start l r = finish
  :=
    let moved := change-cone-path-endpoints W x y u v start l r in
    let backward := rev (x = v) (concat W x y v start r) (concat W x u v l finish) square in
    rev (u = v) finish moved
      (eq-top-cancel-commutative-square W u x y v (rev W x u l) l start finish r backward
        (left-inverse-concat W x u l))

#def marked-action-naturality-cancels-the-given-square
  ( X W : U)
  ( f g : X → W)
  ( H : homotopy X W f g)
  ( x y : X)
  ( e : x = y)
  : triple-concat-nat-htpy X W f g H x y e =
    cancel-left-of-face-square W (f x) (f y) (g x) (g y)
      (ap X W x y f e) (ap X W x y g e) (H x) (H y) (nat-htpy X W f g H x y e)
  :=
    let Goal := \ (y' : X) (e' : x = y') →
      triple-concat-nat-htpy X W f g H x y' e' =
      cancel-left-of-face-square W (f x) (f y') (g x) (g y')
        (ap X W x y' f e') (ap X W x y' g e') (H x) (H y') (nat-htpy X W f g H x y' e') in
    let at-refl := ind-path W (f x)
      (\ (b : W) (u : f x = b) →
        rev-refl-id-triple-concat W (f x) b u =
        cancel-left-of-face-square W (f x) (f x) b b refl refl u u
          (left-unit-concat W (f x) b u))
      refl (g x) (H x) in
    ind-path X x Goal at-refl y e

#def actual-path-of-normalized-family-of-faces
  ( I W : U)
  ( F G : I → W)
  ( H : homotopy I W F G)
  ( a b : W)
  ( l : (i : I) → F i = a)
  ( r : (i : I) → G i = b)
  ( i j : I)
  ( e : i = j)
  : let act := \ (k : I) → change-cone-path-endpoints W (F k) (G k) a b (H k) (l k) (r k) in
    ap I (a = b) i j act e =
    path-of-marked-path-actions W (F i) (G i) (F j) (G j) a b (H i) (H j)
      (ap I W i j F e) (ap I W i j G e) (l i) (r i) (l j) (r j)
      (marked-parameter-path-naturality I W F a l i j e)
      (marked-parameter-path-naturality I W G b r i j e)
      (cancel-left-of-face-square W (F i) (G i) (F j) (G j) (H i) (H j)
        (ap I W i j F e) (ap I W i j G e) (rev-nat-htpy I W F G H i j e))
  :=
    let act := \ (k : I) → change-cone-path-endpoints W (F k) (G k) a b (H k) (l k) (r k) in
    let compare := \ (j' : I) (e' : i = j') →
      path-of-marked-path-actions W (F i) (G i) (F j') (G j') a b (H i) (H j')
        (ap I W i j' F e') (ap I W i j' G e') (l i) (r i) (l j') (r j')
        (marked-parameter-path-naturality I W F a l i j' e')
        (marked-parameter-path-naturality I W G b r i j' e')
        (cancel-left-of-face-square W (F i) (G i) (F j') (G j') (H i) (H j')
          (ap I W i j' F e') (ap I W i j' G e') (rev-nat-htpy I W F G H i j' e')) in
    let k := H i in
    let start := concat W (F i) (F i) (G i) refl k in
    let unit-path := left-unit-concat W (F i) (G i) k in
    let rewrite-base := ind-path W (F i)
      (\ (w : W) (k' : F i = w) →
        cancel-left-of-face-square W (F i) w (F i) w k' k' refl refl
          (rev (F i = w) (concat W (F i) (F i) w refl k') k'
            (left-unit-concat W (F i) w k')) =
        left-unit-concat W (F i) w k') refl (G i) k in
    let replace := \ (r' : start = k) →
      path-of-marked-path-actions W (F i) (G i) (F i) (G i) a b k k
        refl refl (l i) (r i) (l i) (r i)
        (marked-parameter-path-naturality I W F a l i i refl)
        (marked-parameter-path-naturality I W G b r i i refl) r' in
    let raw := cancel-left-of-face-square W (F i) (G i) (F i) (G i) k k refl refl
      (rev (F i = G i) start k unit-path) in
    let base := concat (act i = act i) (compare i refl) (replace unit-path) refl
      (ap (start = k) (act i = act i) raw unit-path replace rewrite-base)
      (path-of-marked-path-actions-refl W (F i) (G i) a b k (l i) (r i)) in
    ind-path I i (\ j' e' → ap I (a = b) i j' act e' = compare j' e')
      (rev (act i = act i) (compare i refl) refl base) j e
```
