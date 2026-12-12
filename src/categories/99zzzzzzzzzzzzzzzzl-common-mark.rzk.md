# Comparing both unit-corrected markings by path induction

The marking function is arbitrary but common to both legs. The input
compares the decoded path after transport to the two specified tests.
The two changes of coordinates here use the parenthesization in the
actual cospan map.

```rzk
#lang rzk-1

#section common-mark-on-tests

#variables Y W T C : U
#variable post : Y → W
#variable E : Y → T
#variable D : T → C
#variable h : W
#variable z : C
#variable mark : (i : Y) → (a : T) → (l : E i = a) → (m : D a = z) → post i = h

#def corrected-mark uses (Y W T C post E D h z mark)
  ( x i : Y)
  ( u : x = i)
  ( a : T)
  ( l : E x = a)
  ( m : D a = z)
  : post x = h
  :=
    let back := rev T (E x) (E i) (ap Y T x i E u) in
    concat W (post x) (post i) h (ap Y W x i post u)
      (mark i a (concat T (E i) (E x) a back l) m)

#def decoded-path-agrees-on-tests uses (Y T C E D z)
  ( x y : Y)
  ( q : x = y)
  ( a b : T)
  ( l : E x = a)
  ( r : E y = b)
  ( m : D a = z)
  ( n : D b = z)
  : U
  :=
    let p := concat T a (E y) b
      (concat T a (E x) (E y) (rev T (E x) a l) (ap Y T x y E q)) r in
    concat C (D a) (D b) z (ap T C a b D p) n = m

#def compare-mark-at-same-test uses (Y W T C post E D h z mark)
  ( x : Y)
  ( a b : T)
  ( l : E x = a)
  ( r : E x = b)
  ( m : D a = z)
  ( n : D b = z)
  ( eq : decoded-path-agrees-on-tests x x refl a b l r m n)
  : corrected-mark x x refl b r n = corrected-mark x x refl a l m
  :=
    let Goal := \ (a' b' : T) (l' : E x = a') (r' : E x = b') →
      (m' : D a' = z) → (n' : D b' = z) →
      decoded-path-agrees-on-tests x x refl a' b' l' r' m' n' →
      corrected-mark x x refl b' r' n' = corrected-mark x x refl a' l' m' in
    let e := E x in
    let base : Goal e e refl refl :=
      \ m' n' eq' →
        let k := concat C (D e) (D e) z refl n' in
        let p := concat (D e = z) n' k m'
          (rev (D e = z) k n' (left-unit-concat C (D e) z n')) eq' in
        ap (D e = z) (post x = h) n' m' (corrected-mark x x refl e refl) p in
    ind-path T e (\ a' l' → (b' : T) → (r' : e = b') → Goal a' b' l' r')
      (\ b' r' → ind-path T e (\ b0 r0 → Goal e b0 refl r0) base b' r')
      a l b r m n eq

#def compare-corrected-marks uses (Y W T C post E D h z mark)
  ( x y : Y)
  ( q : x = y)
  ( i j : Y)
  ( u : x = i)
  ( v : y = j)
  ( a b : T)
  ( l : E x = a)
  ( r : E y = b)
  ( m : D a = z)
  ( n : D b = z)
  ( eq : decoded-path-agrees-on-tests x y q a b l r m n)
  : concat W (post x) (post y) h (ap Y W x y post q) (corrected-mark y j v b r n) =
      corrected-mark x i u a l m
  :=
    let Goal := \ (y' : Y) (q' : x = y') (i' j' : Y) (u' : x = i') (v' : y' = j') →
      (r' : E y' = b) → decoded-path-agrees-on-tests x y' q' a b l r' m n →
      concat W (post x) (post y') h (ap Y W x y' post q') (corrected-mark y' j' v' b r' n) =
        corrected-mark x i' u' a l m in
    let base : Goal x refl x x refl refl :=
      \ r' eq' →
        let w := corrected-mark x x refl b r' n in
        concat (post x = h) (concat W (post x) (post x) h refl w) w (corrected-mark x x refl a l m)
          (left-unit-concat W (post x) h w) (compare-mark-at-same-test x a b l r' m n eq') in
    ind-path Y x (\ y' q' → (i' j' : Y) → (u' : x = i') → (v' : y' = j') → Goal y' q' i' j' u' v')
      (\ i' j' u' v' →
        ind-path Y x (\ i0 u0 → Goal x refl i0 j' u0 v')
          (ind-path Y x (\ j0 v0 → Goal x refl x j0 refl v0) base j' v') i' u')
      y q i j u v r eq

#end common-mark-on-tests
```
