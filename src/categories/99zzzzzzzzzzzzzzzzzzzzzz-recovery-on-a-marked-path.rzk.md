# Marked paths under the recovered map

Mapping a path with the two specified boundary marks commutes with
pointwise comparison of the maps. The equation keeps the path of
paths, as needed for the commutation path of the looped square.

```rzk
#lang rzk-1

#def marked-path-recovery-naturality
  ( X Y C : U)
  ( E : X → Y)
  ( D : Y → C)
  ( F : X → C)
  ( H : (x : X) → F x = D (E x))
  ( x y : X)
  ( p : x = y)
  ( a b : Y)
  ( l : E x = a)
  ( r : E y = b)
  ( c d : C)
  ( u : D a = c)
  ( v : D b = d)
  : let P := change-cone-path-endpoints Y (E x) (E y) a b (ap X Y x y E p) l r in
    let L := triple-concat C (F x) (D (E x)) (D a) c (H x) (ap Y C (E x) a D l) u in
    let R := triple-concat C (F y) (D (E y)) (D b) d (H y) (ap Y C (E y) b D r) v in
    change-cone-path-endpoints C (F x) (F y) c d (ap X C x y F p) L R =
      change-cone-path-endpoints C (D a) (D b) c d (ap Y C a b D P) u v
  :=
    let data := \ (y' : X) (p' : x = y') (a' b' : Y) (l' : E x = a') (r' : E y' = b')
        (c' d' : C) (u' : D a' = c') (v' : D b' = d') →
      let P := change-cone-path-endpoints Y (E x) (E y') a' b' (ap X Y x y' E p') l' r' in
      let L := triple-concat C (F x) (D (E x)) (D a') c' (H x) (ap Y C (E x) a' D l') u' in
      let R := triple-concat C (F y') (D (E y')) (D b') d' (H y') (ap Y C (E y') b' D r') v' in
      change-cone-path-endpoints C (F x) (F y') c' d' (ap X C x y' F p') L R =
        change-cone-path-endpoints C (D a') (D b') c' d' (ap Y C a' b' D P) u' v' in
    let z := D (E x) in
    let h := H x in
    let back := rev C (F x) z h in
    let h0 := concat C (F x) (F x) z refl h in
    let base : data x refl (E x) (E x) refl refl z z refl refl :=
      concat (z = z) (concat C z (F x) z back h0) (concat C z (F x) z back h) refl
        (ap (F x = z) (z = z) h0 h (concat C z (F x) z back) (left-unit-concat C (F x) z h))
        (left-inverse-concat C (F x) z h) in
    let base-marks := \ (c' d' : C) (u' : z = c') (v' : z = d') →
      ind-path C z (\ c0 u0 → (d0 : C) → (v0 : z = d0) → data x refl (E x) (E x) refl refl c0 d0 u0 v0)
        (\ d0 v0 → ind-path C z (\ d1 v1 → data x refl (E x) (E x) refl refl z d1 refl v1) base d0 v0)
        c' u' d' v' in
    let base-edge := \ (a' b' : Y) (l' : E x = a') (r' : E x = b') →
      ind-path Y (E x) (\ a0 l0 → (b0 : Y) → (r0 : E x = b0) →
        (c0 d0 : C) → (u0 : D a0 = c0) → (v0 : D b0 = d0) → data x refl a0 b0 l0 r0 c0 d0 u0 v0)
        (\ b0 r0 → ind-path Y (E x) (\ b1 r1 →
          (c1 d1 : C) → (u1 : z = c1) → (v1 : D b1 = d1) → data x refl (E x) b1 refl r1 c1 d1 u1 v1)
          base-marks b0 r0) a' l' b' r' in
    ind-path X x
      (\ y' p' → (a' b' : Y) → (l' : E x = a') → (r' : E y' = b') →
        (c' d' : C) → (u' : D a' = c') → (v' : D b' = d') → data y' p' a' b' l' r' c' d' u' v')
      base-edge y p a b l r c d u v

#def ap-reflection-path-computation
  ( X Y : U)
  ( F : X → Y)
  ( emb : is-emb X Y F)
  ( a b : X)
  ( p : F a = F b)
  : ap X Y a b F (inv-ap-is-emb X Y F emb a b p) = p
  :=
    let M := a = b in
    let N := F a = F b in
    let f := ap X Y a b F in
    let equiv := emb a b in
    let s := section-is-equiv M N f equiv p in
    let r := retraction-is-equiv M N f equiv p in
    let compare := homotopy-section-retraction-is-equiv M N f equiv p in
    concat N (f r) (f s) p (ap M N r s f (rev M s r compare))
      (second (second equiv) p)

#def group-computed-recovery-boundary
  ( C : U)
  ( I : C → C)
  ( a b c d x y z : C)
  ( e0 : x = I a)
  ( e1 : a = b)
  ( e2 : b = c)
  ( e3 : c = d)
  ( e4 : I d = y)
  ( e5 : y = z)
  : quadruple-concat C x (I a) (I d) y z e0
      (ap C C a d I (concat C a c d (concat C a b c e1 e2) e3)) e4 e5 =
    triple-concat C x (I b) (I c) z (concat C x (I a) (I b) e0 (ap C C a b I e1))
      (ap C C b c I e2) (triple-concat C (I c) (I d) y z (ap C C c d I e3) e4 e5)
  :=
    let Goal := \ (b' c' d' : C) (q1 : a = b') (q2 : b' = c') (q3 : c' = d')
        (y' z' : C) (q4 : I d' = y') (q5 : y' = z') →
      quadruple-concat C x (I a) (I d') y' z' e0
        (ap C C a d' I (concat C a c' d' (concat C a b' c' q1 q2) q3)) q4 q5 =
      triple-concat C x (I b') (I c') z' (concat C x (I a) (I b') e0 (ap C C a b' I q1))
        (ap C C b' c' I q2) (triple-concat C (I c') (I d') y' z' (ap C C c' d' I q3) q4 q5) in
    let G5 := \ (z' : C) (q5 : I a = z') →
      Goal a a a refl refl refl (I a) z' refl q5 in
    let after-four := \ (z' : C) (q5 : I a = z') → ind-path C (I a) G5 refl z' q5 in
    let G4 := \ (y' : C) (q4 : I a = y') →
      (z' : C) → (q5 : y' = z') → Goal a a a refl refl refl y' z' q4 q5 in
    let after-three := \ (y' : C) (q4 : I a = y') (z' : C) (q5 : y' = z') →
      ind-path C (I a) G4 after-four y' q4 z' q5 in
    let G3 := \ (d' : C) (q3 : a = d') →
      (y' z' : C) → (q4 : I d' = y') → (q5 : y' = z') → Goal a a d' refl refl q3 y' z' q4 q5 in
    let after-two :=
      \ (d' : C) (q3 : a = d') (y' z' : C) (q4 : I d' = y') (q5 : y' = z') →
        ind-path C a G3 (\ y0 z0 q40 q50 → after-three y0 q40 z0 q50) d' q3 y' z' q4 q5 in
    let G2 := \ (c' : C) (q2 : a = c') →
      (d' : C) → (q3 : c' = d') →
        (y' z' : C) → (q4 : I d' = y') → (q5 : y' = z') → Goal a c' d' refl q2 q3 y' z' q4 q5 in
    let after-one := \ (c' : C) (q2 : a = c') (d' : C) (q3 : c' = d')
        (y' z' : C) (q4 : I d' = y') (q5 : y' = z') →
      ind-path C a G2 after-two c' q2 d' q3 y' z' q4 q5 in
    let G1 := \ (b' : C) (q1 : a = b') →
      (c' : C) → (q2 : b' = c') → (d' : C) → (q3 : c' = d') →
        (y' z' : C) → (q4 : I d' = y') → (q5 : y' = z') → Goal b' c' d' q1 q2 q3 y' z' q4 q5 in
    ind-path C a G1 after-one b e1 c e2 d e3 y z e4 e5

#def ap-change-cone-path-endpoints
  ( X C : U)
  ( D : X → C)
  ( a b u v : X)
  ( q : a = b)
  ( l : a = u)
  ( r : b = v)
  : ap X C u v D (change-cone-path-endpoints X a b u v q l r) =
    change-cone-path-endpoints C (D a) (D b) (D u) (D v) (ap X C a b D q)
      (ap X C a u D l) (ap X C b v D r)
  :=
    let m := ap X C a b D q in
    let n := ap X C b v D r in
    let original := ap X C u v D (change-cone-path-endpoints X a b u v q l r) in
    let im := ap X C u a D (rev X a u l) in
    let dest := rev C (D a) (D u) (ap X C a u D l) in
    let rest := \ (p : D u = D a) → triple-concat C (D u) (D a) (D b) (D v) p m n in
    concat (D u = D v) original (rest im) (rest dest)
      (ap-triple-concat X C u a b v D (rev X a u l) q r)
      (ap (D u = D a) (D u = D v) im dest rest (ap-rev X C a u D l))

#def normalize-marked-image-through-a-slide
  ( X C : U)
  ( D : X → C)
  ( x a b y : X)
  ( u v c d : C)
  ( wing-l : x = a)
  ( mid : a = b)
  ( wing-r : b = y)
  ( l : D a = c)
  ( r : D b = d)
  ( act : c = d)
  ( hc : ap X C a b D mid =
    path-with-endpoint-comparisons C (D a) c d (D b) l act r)
  ( mark-l : D x = u)
  ( mark-r : D y = v)
  : let p := triple-concat X x a b y wing-l mid wing-r in
    let L := triple-concat C u (D x) (D a) c (rev C (D x) u mark-l) (ap X C x a D wing-l) l in
    let R := triple-concat C v (D y) (D b) d (rev C (D y) v mark-r)
      (rev C (D b) (D y) (ap X C b y D wing-r)) r in
    change-cone-path-endpoints C (D x) (D y) u v (ap X C x y D p) mark-l mark-r =
      path-with-endpoint-comparisons C u c d v L act R
  :=
    let e0 := ap X C x a D wing-l in
    let e1 := ap X C a b D mid in
    let e2 := ap X C b y D wing-r in
    let e2' := rev C (D b) (D y) e2 in
    let p := triple-concat X x a b y wing-l mid wing-r in
    let actual := ap X C x y D p in
    let inner := path-with-endpoint-comparisons C (D x) (D a) (D b) (D y) e0 e1 e2' in
    let winged := triple-concat C (D x) (D a) (D b) (D y) e0 e1 e2 in
    let center := path-with-endpoint-comparisons C (D x) c d (D y)
      (concat C (D x) (D a) c e0 l) act (concat C (D y) (D b) d e2' r) in
    let wh := concat (D x = D y) actual winged inner
      (ap-triple-concat X C x a b y D wing-l mid wing-r)
      (ap (D b = D y) (D x = D y) e2 (rev C (D y) (D b) e2')
        (triple-concat C (D x) (D a) (D b) (D y) e0 e1)
        (rev (D b = D y) (rev C (D y) (D b) e2') e2 (rev-rev C (D b) (D y) e2))) in
    let center-eq := splice-path-comparisons-with-endpoint-marks C (D x) (D a) (D b) (D y) c d
      actual e1 act e0 e2' l r wh hc in
    let grow := change-cone-path-endpoints C (D x) (D y) u v in
    let l0 := rev C (D x) u mark-l in
    let r0 := rev C (D y) v mark-r in
    let put := \ (j : D x = D y) → path-with-endpoint-comparisons C u (D x) (D y) v l0 j r0 in
    let normalize := ap (D y = v) (u = v) mark-r (rev C v (D y) r0)
      (triple-concat C u (D x) (D y) v l0 actual)
      (rev (D y = v) (rev C v (D y) r0) mark-r (rev-rev C (D y) v mark-r)) in
    let left0 := concat C (D x) (D a) c e0 l in
    let right0 := concat C (D y) (D b) d e2' r in
    let left1 := concat C u (D x) c l0 left0 in
    let right1 := concat C v (D y) d r0 right0 in
    let result := path-with-endpoint-comparisons C u c d v left1 act right1 in
    concat (u = v) (grow actual mark-l mark-r) (put actual) result normalize
      (splice-path-comparisons-with-endpoint-marks C u (D x) (D y) v c d (put actual) actual act
        l0 r0 left0 right0 refl center-eq)
```
