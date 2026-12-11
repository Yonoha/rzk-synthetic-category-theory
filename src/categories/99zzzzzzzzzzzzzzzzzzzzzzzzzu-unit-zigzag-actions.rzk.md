# The identity naturality equation as a comparison of pointed actions

```rzk
#lang rzk-1

#def conjugated-action-from-naturality-equation
  ( W : U)
  ( b u v : W)
  ( l : u = u)
  ( r : v = v)
  ( k : u = v)
  ( p : b = u)
  ( q : b = v)
  ( marked : concat W b u v p k = q)
  ( commute : concat W u u v l k = concat W u v v k r)
  : conjugate-loop-along-path W b u p l = conjugate-loop-along-path W b v q r
  :=
    let move := conjugate-loop-along-path W b u p in
    let middle := conjugate-loop-along-path W u v k r in
    let paste := concat W b u v p k in
    let loop := \ (a : b = v) → conjugate-loop-along-path W b v a r in
    triple-concat (b = b) (move l) (move middle) (loop paste) (loop q)
      (ap (u = u) (b = b) l middle move (conjugate-loop-commuting-path W u v k l r commute))
      (conjugate-loop-along-concatenation W b u v p k r)
      (ap (b = v) (b = b) paste q loop marked)

#section unit-zigzag-of-pointed-actions

#variable W : U
#variable b : W
#variables L R : W → W
#variable h : (v : W) → L v = v
#variable k : (v : W) → R v = v
#variable m : L b = b
#variable n : R b = b
#variable hm : m = h b
#variable hn : n = k b

#def unit-zigzag-pointed-certificate
  uses (W b L R h k m n hm hn)
  : pointed-map-homotopy-type W W b b (L , rev W (L b) b m) (R , rev W (R b) b n)
  :=
    let P := pointed-map-type-at W W b b in
    let left : P := (L , rev W (L b) b m) in
    let right : P := (R , rev W (R b) b n) in
    let identity-map : P := (identity W , refl) in
    let certL := pointed-map-unit-certification W L h b m hm in
    let certR := pointed-map-unit-certification W R k b n hn in
    compose-pointed-map-certificates W W b b left identity-map right certL
      (reverse-pointed-map-certificate W W b b right identity-map certR)

#def conjugated-action-of-unit-certificates-from-naturality
  uses (W b L R h k m n hm hn)
  ( funext : FunExt)
  ( ell : b = b)
  : let P := pointed-map-type-at W W b b in
    let left : P := (L , rev W (L b) b m) in
    let right : P := (R , rev W (R b) b n) in
    let identity-map : P := (identity W , refl) in
    let act := pointed-map-loop-action W W b b ell in
    let certL := pointed-map-unit-certification W L h b m hm in
    let certR := pointed-map-unit-certification W R k b n hn in
    let zig := \ (v : W) → zig-zag-concat W (L v) v (R v) (h v) (k v) in
    let lp := ap W W b b L ell in
    let rp := ap W W b b R ell in
    let from := conjugated-action-from-naturality-equation W b (L b) (R b) lp rp (zig b)
      (second left) (second right) (second unit-zigzag-pointed-certificate)
      (nat-htpy W W L R zig b b ell) in
    let unitL := conjugated-ap-loops-agree-for-homotopy W W L (identity W) h b b
      (second left) refl (second certL) ell in
    let unitR := conjugated-ap-loops-agree-for-homotopy W W R (identity W) k b b
      (second right) refl (second certR) ell in
    from = zig-zag-concat (b = b) (act left) (act identity-map) (act right) unitL unitR
  :=
    let P := pointed-map-type-at W W b b in
    let left : P := (L , rev W (L b) b m) in
    let right : P := (R , rev W (R b) b n) in
    let identity-map : P := (identity W , refl) in
    let act := pointed-map-loop-action W W b b ell in
    let certL := pointed-map-unit-certification W L h b m hm in
    let certR := pointed-map-unit-certification W R k b n hn in
    let back := reverse-pointed-map-certificate W W b b right identity-map certR in
    let forward := conjugated-ap-loops-agree-for-homotopy W W L (identity W) h b b
      (second left) refl (second certL) ell in
    let right-unit := conjugated-ap-loops-agree-for-homotopy W W R (identity W) k b b
      (second right) refl (second certR) ell in
    let reverse := conjugated-ap-loops-agree-for-homotopy W W (identity W) R (first back) b b
      refl (second right) (second back) ell in
    let pre := concat (b = b) (act left) (act identity-map) (act right) forward in
    let zig := \ (v : W) → zig-zag-concat W (L v) v (R v) (h v) (k v) in
    let from := conjugated-ap-loops-agree-for-homotopy W W L R zig b b
      (second left) (second right) (second unit-zigzag-pointed-certificate) ell in
    concat (act left = act right) from (pre reverse)
      (pre (rev (b = b) (act right) (act identity-map) right-unit))
      (action-of-composed-pointed-map-certificates W W b b funext ell left identity-map right certL back)
      (ap (act identity-map = act right) (act left = act right) reverse
        (rev (b = b) (act right) (act identity-map) right-unit) pre
        (action-of-reversed-pointed-map-certificate W W b b funext ell right identity-map certR))

#end unit-zigzag-of-pointed-actions
```
