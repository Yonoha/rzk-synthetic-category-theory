# Evaluating a pair of paths differing by a right factor

Here the endpoints of the factor may vary independently. This permits
path induction even though the application to the source cone only uses
loops. The middle path retains the same associator on its two sides.

```rzk
#lang rzk-1

#section decode-pointed-pair

#variables Y W : U
#variable R : Y → W

#def diagonal-raw uses (W)
  ( b v : W)
  ( g : b = v)
  : b = b
  := triple-concat W b v v b g refl (rev W b v g)

#def diagonal-evaluation uses (Y W R)
  ( s y r : Y)
  ( v z w : W)
  ( g : R s = v)
  ( c : R y = z)
  ( k : R r = w)
  ( a : s = y)
  ( b : s = r)
  : z = w
  :=
    let p := change-cone-path-endpoints W (R s) (R s) (R y) (R r) (diagonal-raw (R s) v g)
      (ap Y W s y R a) (ap Y W s r R b) in
    concat W z (R r) w (concat W z (R y) (R r) (rev W (R y) z c) p) k

#def inverse-factor-image uses (Y W R)
  ( y r : Y)
  ( z w : W)
  ( c : R y = z)
  ( k : R r = w)
  ( d : r = y)
  : z = w
  := triple-concat W z (R y) (R r) w (rev W (R y) z c)
    (rev W (R r) (R y) (ap Y W r y R d)) (rev W w (R r) (rev W (R r) w k))

#def diagonal-evaluation-at-factor uses (Y W R)
  ( s y r : Y)
  ( v z w : W)
  ( g : R s = v)
  ( c : R y = z)
  ( k : R r = w)
  ( a : s = y)
  ( d : r = y)
  : diagonal-evaluation s y r v z w g c k a (concat Y s y r a (rev Y r y d)) =
    inverse-factor-image y r z w c k d
  :=
    let Goal := \ (y' r' : Y) (v' z' w' : W) (g' : R s = v') (c' : R y' = z') (k' : R r' = w')
        (a' : s = y') (d' : r' = y') →
      diagonal-evaluation s y' r' v' z' w' g' c' k' a' (concat Y s y' r' a' (rev Y r' y' d')) =
      inverse-factor-image y' r' z' w' c' k' d' in
    let b := R s in
    let base := \ (w' : W) (k' : b = w') →
      ind-path W b (\ w0 k0 → Goal s s b b w0 refl refl k0 refl refl) refl w' k' in
    let next := \ (z' : W) (c' : b = z') →
      ind-path W b (\ z0 c0 → (w' : W) → (k' : b = w') → Goal s s b z0 w' refl c0 k' refl refl)
        base z' c' in
    let same := \ (v' : W) (g' : b = v') →
      ind-path W b (\ v0 g0 → (z' : W) → (c' : b = z') → (w' : W) → (k' : b = w') →
        Goal s s v0 z' w' g0 c' k' refl refl) next v' g' in
    let rest := \ (y' r' : Y) (a' : s = y') (d' : r' = y') →
      (v' : W) → (g' : b = v') → (z' : W) → (c' : R y' = z') →
      (w' : W) → (k' : R r' = w') → Goal y' r' v' z' w' g' c' k' a' d' in
    ind-path Y s (\ y' a' → (r' : Y) → (d' : r' = y') → rest y' r' a' d')
      (\ r' d' → ind-path-end Y s (\ r0 d0 → rest s r0 refl d0) same r' d') y a r d v g z c w k

#end decode-pointed-pair
```
