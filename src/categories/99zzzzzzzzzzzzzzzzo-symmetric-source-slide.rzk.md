# Sliding the same loop across a simultaneous fiber

For equal maps, the second transport equation of the source cone is
determined by the first. Vary the end of the source path and its first
coordinate together. This leaves only the cancellation in the second
coordinate, with the actual proof of cancellation fixed.

```rzk
#lang rzk-1

#section slide-in-the-symmetric-fiber

#variables X Y : U
#variable f : X → Y
#variable x : X
#variable y : Y
#variable a : f x = y
#variable d : y = y

#def simultaneous-path-with-two-marks uses (X Y f x y a d)
  ( j : X)
  ( u v : f j = y)
  ( e : x = j)
  ( p : transport X (\ i → f i = y) x j e (concat Y (f x) y y a d) = u)
  ( q : transport X (\ i → f i = y) x j e a = v)
  : let T := simultaneous-pointed-fiber X Y Y f f y y in
    (x , (concat Y (f x) y y a d , a)) =_{T} (j , (u , v))
  :=
    let E := \ (i : X) → f i = y in
    let P := \ (i : X) → product (E i) (E i) in
    let b := concat Y (f x) y y a d in
    let T := simultaneous-pointed-fiber X Y Y f f y y in
    let s : T := (x , (b , a)) in
    let t : T := (j , (u , v)) in
    let paths := \ (l : x = j) → transport X P x j l (b , a) = (u , v) in
    let coords := \ (l : x = j) →
      product (transport X E x j l b = u) (transport X E x j l a = v) in
    let C := Σ (l : x = j) , coords l in
    let B := Σ (l : x = j) , paths l in
    let Q := equiv-comp (s = t) B C (extensionality-Σ X P s t)
      (total-equiv-family-of-equiv (x = j) paths coords
        (\ l → equiv-transport-component-paths-of-product X E E x j l b a u v)) in
    first (inv-equiv (s = t) C Q) (e , (p , q))

#def simultaneous-path-across-diagonal uses (X Y f x y a d)
  ( j : X)
  ( e : x = j)
  ( u : f j = y)
  ( p : transport X (\ i → f i = y) x j e (concat Y (f x) y y a d) = u)
  : let T := simultaneous-pointed-fiber X Y Y f f y y in
    (x , (concat Y (f x) y y a d , a)) =_{T} (j , (u , concat Y (f j) y y u (rev Y y y d)))
  :=
    let E := \ (i : X) → f i = y in
    let t := transport X E x j e a in
    let b := concat Y (f j) y y t d in
    let w := transport X E x j e (concat Y (f x) y y a d) in
    let h := transport-fiber-source-with-trailing-loop X Y f x j y e a d in
    let solve := concat (E j) b w u (rev (E j) w b h) p in
    let append := \ (k : E j) → concat Y (f j) y y k (rev Y y y d) in
    let q := concat (E j) t (append b) (append u)
      (rev (E j) (append b) t (retraction-postconcat Y (f j) y y d t))
      (ap (E j) (E j) b u append solve) in
    simultaneous-path-with-two-marks j u (append u) e p q

#def decoded-symmetric-slide uses (X Y f x y a d)
  ( C : U)
  ( D : simultaneous-pointed-fiber X Y Y f f y y → C)
  ( c : C)
  ( H : (j : X) → (u : f j = y) → D (j , (u , concat Y (f j) y y u (rev Y y y d))) = c)
  ( j : X)
  ( e : x = j)
  ( u : f j = y)
  ( p : transport X (\ i → f i = y) x j e (concat Y (f x) y y a d) = u)
  : let T := simultaneous-pointed-fiber X Y Y f f y y in
    let b := concat Y (f x) y y a d in
    let s : T := (x , (b , a)) in
    let end-at : (i : X) → (f i = y) → T := \ (i : X) (v : f i = y) → (i , (v , concat Y (f i) y y v (rev Y y y d))) in
    concat C (D s) (D (end-at j u)) c (ap T C s (end-at j u) D (simultaneous-path-across-diagonal j e u p)) (H j u) =
    concat C (D s) (D (end-at x b)) c
      (ap T C s (end-at x b) D (simultaneous-path-across-diagonal x refl b refl)) (H x b)
  :=
    let T := simultaneous-pointed-fiber X Y Y f f y y in
    let b := concat Y (f x) y y a d in
    let s : T := (x , (b , a)) in
    let E := \ (i : X) → f i = y in
    let read := \ (i : X) (l : x = i) (v : E i) (q : transport X E x i l b = v) →
      let t : T := (i , (v , concat Y (f i) y y v (rev Y y y d))) in
      concat C (D s) (D t) c (ap T C s t D (simultaneous-path-across-diagonal i l v q)) (H i v) in
    let base := read x refl b refl in
    ind-path X x (\ i l → (v : E i) → (q : transport X E x i l b = v) → read i l v q = base)
      (\ v q → ind-path (E x) b (\ v' q' → read x refl v' q' = base) refl v q) j e u p


#def simultaneous-second-marking-path uses (X Y f x y a d)
  ( v : f x = y)
  ( q : a = v)
  : let T := simultaneous-pointed-fiber X Y Y f f y y in
    let b := concat Y (f x) y y a d in
    let vary : (f x = y) → T := \ w → (x , (b , w)) in
    simultaneous-path-with-two-marks x b v refl refl q = ap (f x = y) T a v vary q
  :=
    let T := simultaneous-pointed-fiber X Y Y f f y y in
    let b := concat Y (f x) y y a d in
    let vary : (f x = y) → T := \ w → (x , (b , w)) in
    ind-path (f x = y) a (\ v' q' →
      simultaneous-path-with-two-marks x b v' refl refl q' = ap (f x = y) T a v' vary q') refl v q

#end slide-in-the-symmetric-fiber

#def decoded-source-loop-via-diagonal
  ( X Y : U)
  ( f : X → Y)
  ( x : X)
  ( y : Y)
  ( a : f x = y)
  ( e : x = x)
  ( C : U)
  ( D : simultaneous-pointed-fiber X Y Y f f y y → C)
  ( c : C)
  : let T := simultaneous-pointed-fiber X Y Y f f y y in
    let K := source-loop-to-simultaneous-boundary-cone X Y Y f f x y y a a e in
    let d := first K in
    let b := concat Y (f x) y y a d in
    let s : T := (x , (b , a)) in
    let t : T := (x , (a , concat Y (f x) y y a (rev Y y y d))) in
    let w := concat Y (f x) y y b (rev Y y y d) in
    let move := \ (k : f x = y) → D (x , (b , k)) in
    let q := rev (f x = y) w a (retraction-postconcat Y (f x) y y d a) in
    (H : (j : X) → (u : f j = y) → D (j , (u , concat Y (f j) y y u (rev Y y y d))) = c) →
    concat C (D s) (D t) c (ap T C s t D (second (second K))) (H x a) =
    concat C (D s) (move w) c (ap (f x = y) C a w move q) (H x b)
  :=
    let T := simultaneous-pointed-fiber X Y Y f f y y in
    let K := source-loop-to-simultaneous-boundary-cone X Y Y f f x y y a a e in
    let d := first K in
    let b := concat Y (f x) y y a d in
    let s : T := (x , (b , a)) in
    let t : T := (x , (a , concat Y (f x) y y a (rev Y y y d))) in
    let w := concat Y (f x) y y b (rev Y y y d) in
    let vary : (f x = y) → T := \ k → (x , (b , k)) in
    let move := \ (k : f x = y) → D (vary k) in
    let q := rev (f x = y) w a (retraction-postconcat Y (f x) y y d a) in
    let p := first (simultaneous-source-loop-coordinate-data X Y Y f f x y y a a e) in
    let r := simultaneous-path-across-diagonal X Y f x y a d x refl b refl in
    let r' := ap (f x = y) T a w vary q in
    let v := ap T C s (vary w) D r in
    let v' := ap T C s (vary w) D r' in
    let v0 := ap (f x = y) C a w move q in
    let action := concat (D s = move w) v v' v0
      (ap (s = vary w) (D s = move w) r r' (ap T C s (vary w) D)
        (simultaneous-second-marking-path X Y f x y a d w q))
      (rev (D s = move w) v0 v' (ap-comp (f x = y) T C a w vary D q)) in
    \ H →
      concat (D s = c) (concat C (D s) (D t) c (ap T C s t D (second (second K))) (H x a))
        (concat C (D s) (move w) c v (H x b)) (concat C (D s) (move w) c v0 (H x b))
        (decoded-symmetric-slide X Y f x y a d C D c H x e a p)
        (concat-eq-left C (D s) (move w) c v v0 action (H x b))
```
