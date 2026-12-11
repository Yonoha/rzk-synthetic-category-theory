# Inverting simultaneous fiber decoding through the original cone

The simultaneous fiber over two specified legs is identified with
paths between their images. For the actual representable classifier,
the inverse starts with the prescribed full cone. The inverse
classifier gives an arrow and its comparison to that cone. The two
projection paths of this same comparison give the two simultaneous
fiber markings. This computes the inverse used in the loop recovery
from Cnossen, Definition 1.3.13 and Theorem 4.2.2. See also HoTT Book,
§§2.7 and 4.7.

```rzk
#lang rzk-1

#section simultaneous-fiber-classifier-inverse

#variables D L R W : U
#variable f : L → W
#variable g : R → W
#variable E : Equiv D (Σ (v : R) , fib L W f (g v))

#def simultaneous-fiber-witness-from-classifier-path uses (D L R W f g E)
  ( d : D)
  ( c : Σ (v : R) , fib L W f (g v))
  ( p : first E d = c)
  : Σ (h : D) , product (first (second (first E h)) = first (second c)) (first (first E h) = first c)
  :=
    let Cone := Σ (v : R) , fib L W f (g v) in
    (d , (ap Cone L (first E d) c (\ e → first (second e)) p ,
          ap Cone R (first E d) c (\ e → first e) p))

#def simultaneous-fiber-decode-of-classifier-path uses (D L R W f g E)
  ( d : D)
  ( c : Σ (v : R) , fib L W f (g v))
  ( p : first E d = c)
  : let down := \ (h : D) → first (second (first E h)) in
    let across := \ (h : D) → first (first E h) in
    first (equiv-simultaneous-fiber-of-pullback-to-base-path D L R W
      down across f g (first (second c)) (first c) E (\ _ → refl) (\ _ → refl))
      (simultaneous-fiber-witness-from-classifier-path d c p) =
    second (second c)
  :=
    let Cone := Σ (v : R) , fib L W f (g v) in
    let down := \ (h : D) → first (second (first E h)) in
    let across := \ (h : D) → first (first E h) in
    ind-path Cone (first E d)
      (\ c' p' →
        first (equiv-simultaneous-fiber-of-pullback-to-base-path D L R W
          down across f g (first (second c')) (first c') E (\ _ → refl) (\ _ → refl))
          (simultaneous-fiber-witness-from-classifier-path d c' p') =
        second (second c'))
      refl c p

#def simultaneous-fiber-over-original-cone uses (D L R W f g E)
  ( c : Σ (v : R) , fib L W f (g v))
  : Σ (h : D) , product (first (second (first E h)) = first (second c)) (first (first E h) = first c)
  :=
    let Cone := Σ (v : R) , fib L W f (g v) in
    let d := first (inv-equiv D Cone E) c in
    simultaneous-fiber-witness-from-classifier-path d c (inv-equiv-cancel' D Cone E c)

#def inverse-simultaneous-fiber-decoder-is-original-cone-recovery uses (D L R W f g E)
  ( l : L)
  ( r : R)
  ( p : f l = g r)
  : let down := \ (h : D) → first (second (first E h)) in
    let across := \ (h : D) → first (first E h) in
    let S := Σ (h : D) , product (down h = l) (across h = r) in
    let decode := equiv-simultaneous-fiber-of-pullback-to-base-path D L R W
      down across f g l r E (\ _ → refl) (\ _ → refl) in
    simultaneous-fiber-over-original-cone (r , (l , p)) =
      first (inv-equiv S (f l = g r) decode) p
  :=
    let down := \ (h : D) → first (second (first E h)) in
    let across := \ (h : D) → first (first E h) in
    let S := Σ (h : D) , product (down h = l) (across h = r) in
    let P := f l = g r in
    let Cone := Σ (v : R) , fib L W f (g v) in
    let c : Cone := (r , (l , p)) in
    let d := first (inv-equiv D Cone E) c in
    let compares := inv-equiv-cancel' D Cone E c in
    let lifted := simultaneous-fiber-over-original-cone c in
    let decode := equiv-simultaneous-fiber-of-pullback-to-base-path D L R W
      down across f g l r E (\ _ → refl) (\ _ → refl) in
    let inverse := first (inv-equiv S P decode) in
    let recovered := simultaneous-fiber-decode-of-classifier-path d c compares in
    concat S lifted (inverse (first decode lifted)) (inverse p)
      (rev S (inverse (first decode lifted)) lifted (inv-equiv-cancel S P decode lifted))
      (ap P S (first decode lifted) p inverse recovered)

#end simultaneous-fiber-classifier-inverse
```
