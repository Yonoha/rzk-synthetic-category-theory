# The actual recovery on a source slide

The path of the reversed recovery on the actual mixed source slide is
the action of the supplied square on a represented loop, with the
specified zero marks. The calculation uses the directed composition
comparisons and Cnossen, Definitions 1.3.13 and 4.1.6 and Theorem 4.2.2.
See also HoTT Book §§2.1–2.2 and Lemma 2.4.3.

```rzk
#lang rzk-1

#section actual-recovery-at-the-marked-source-slide

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables t x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p

#def reversed-recovery-on-the-actual-zero-source-slide
  uses (extext A seg-A z zero-z t x y w v f g r s p universal)
  ( ell : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let zz := zero-morphism A seg-A z zero-z t in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let E := simultaneous-pointed-fiber X Y W F G (zz y) (zz w) in
    let C := zz v = zz v in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let move := \ (j : hom A x v) →
      let post := postcomp-is-segal A seg-A x v j t in
      let abs := postcompose-zero-morphism extext A seg-A z zero-z t x v j in
      change-cone-path-endpoints V (post (zz x)) (post (zz x)) (zz v) (zz v)
        (ap X V (zz x) (zz x) post ell) abs abs in
    let a := mixed-transport-start X Y W F G (zz y) (zz w) (zz x) (zz x) ell af ag in
    let b := mixed-transport-finish X Y W F G (zz y) (zz w) (zz x) (zz x) ell af ag in
    let rec := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    Σ (l : rec a = move L) , Σ (k : rec b = move R) ,
      ap E C a b rec (mixed-transport-source-path X Y W F G (zz y) (zz w) (zz x) (zz x) ell af ag) =
        path-with-endpoint-comparisons C (rec a) (move L) (move R) (rec b) l
          (ap (hom A x v) C L R move p) k
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let zz := zero-morphism A seg-A z zero-z t in
    let zx := zz x in
    let zy := zz y in
    let zw := zz w in
    let zv := zz v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let E := simultaneous-pointed-fiber X Y W F G zy zw in
    let C := zv = zv in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let L' := postcomp-is-segal A seg-A x v L t in
    let R' := postcomp-is-segal A seg-A x v R t in
    let M := map-markings-through-original-composites extext A seg-A z zero-z t x y w v f g r s in
    let H := whiskered-supplied-face A seg-A t x y w v f g r s p in
    let E' := simultaneous-pointed-fiber X V V L' R' zv zv in
    let D := reverse-marked-face-of-slide-test X V L' R' H zv zv in
    let m := mark-whiskered-composite-test extext A seg-A z zero-z t x y v f r in
    let n := mark-whiskered-composite-test extext A seg-A z zero-z t x w v g s in
    let m0 := m zx af in
    let n0 := n zx ag in
    let m1 := postcompose-zero-morphism extext A seg-A z zero-z t x v L in
    let n1 := postcompose-zero-morphism extext A seg-A z zero-z t x v R in
    let hm := mark-whiskered-composite-at-zero extext A seg-A z zero-z t x y v f r in
    let hn := mark-whiskered-composite-at-zero extext A seg-A z zero-z t x w v g s in
    let move := \ (j : hom A x v) →
      let post := postcomp-is-segal A seg-A x v j t in
      let abs := postcompose-zero-morphism extext A seg-A z zero-z t x v j in
      change-cone-path-endpoints V (post zx) (post zx) zv zv (ap X V zx zx post ell) abs abs in
    let rec := reversed-recovered-loop-of-original-test extext A seg-A z zero-z t x y w v f g r s p universal in
    let a := mixed-transport-start X Y W F G zy zw zx zx ell af ag in
    let b := mixed-transport-finish X Y W F G zy zw zx zx ell af ag in
    let e := mixed-transport-source-path X Y W F G zy zw zx zx ell af ag in
    let a0 := mixed-transport-start X V V L' R' zv zv zx zx ell m0 n0 in
    let b0 := mixed-transport-finish X V V L' R' zv zv zx zx ell m0 n0 in
    let e0 := mixed-transport-source-path X V V L' R' zv zv zx zx ell m0 n0 in
    let a1 := mixed-transport-start X V V L' R' zv zv zx zx ell m1 n1 in
    let b1 := mixed-transport-finish X V V L' R' zv zv zx zx ell m1 n1 in
    let e1 := mixed-transport-source-path X V V L' R' zv zv zx zx ell m1 n1 in
    let map-l := map-mixed-slide-source X Y W V F G L' R' zy zw zv zv m n zx zx ell af ag in
    let map-r := map-mixed-slide-target X Y W V F G L' R' zy zw zv zv m n zx zx ell af ag in
    let map-e := map-mixed-markings-on-actual-slide X Y W V F G L' R' zy zw zv zv m n zx zx ell af ag in
    let K := product (L' zx = zv) (R' zx = zv) in
    let lifts := \ ((k , h) : K) → mixed-transport-start X V V L' R' zv zv zx zx ell k h in
    let ends := \ ((k , h) : K) → mixed-transport-finish X V V L' R' zv zv zx zx ell k h in
    let change := concat K (m0 , n0) (m1 , n0) (m1 , n1)
      (ap (L' zx = zv) K m0 m1 (\ k → (k , n0)) hm)
      (ap (R' zx = zv) K n0 n1 (\ h → (m1 , h)) hn) in
    let change-l := ap K E' (m0 , n0) (m1 , n1) lifts change in
    let change-r := ap K E' (m0 , n0) (m1 , n1) ends change in
    let change-e := mixed-transport-slide-change-marks X V V L' R' zv zv zx zx ell m0 m1 n0 n1 hm hn in
    let end-l := concat E' (M a) a0 a1 map-l change-l in
    let end-r := concat E' (M b) b0 b1 map-r change-r in
    let side := path-with-endpoint-comparisons E' (M a) a0 b0 (M b) map-l e0 map-r in
    let end-e := splice-path-comparisons-with-endpoint-marks E' (M a) a0 b0 (M b) a1 b1
      (ap E E' a b M e) e0 e1 map-l map-r change-l change-r map-e
      (rev (a0 = b0) (path-with-endpoint-comparisons E' a0 a1 b1 b0 change-l e1 change-r) e0 change-e) in
    let cap := ap E' C (M a) (M b) D in
    let edge-l := ap E' C (M a) a1 D end-l in
    let edge-r := ap E' C (M b) b1 D end-r in
    let image := ap E' C a1 b1 D e1 in
    let side' := path-with-endpoint-comparisons E' (M a) a1 b1 (M b) end-l e1 end-r in
    let through := path-with-endpoint-comparisons C (D (M a)) (D a1) (D b1) (D (M b)) edge-l image edge-r in
    let proof-through := concat (D (M a) = D (M b)) (cap (ap E E' a b M e)) (cap side') through
      (ap (M a = M b) (D (M a) = D (M b)) (ap E E' a b M e) side' cap end-e)
      (ap-path-with-endpoint-marks E' C D (M a) a1 b1 (M b) end-l e1 end-r) in
    let phi := H zx in
    let tail := concat V (L' zx) (R' zx) zv phi n1 in
    let compatible := rev (L' zx = zv) tail m1
      (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t x v L R p) in
    let action := path-of-marked-path-actions V (L' zx) (L' zx) (R' zx) (R' zx) zv zv
      (ap X V zx zx L' ell) (ap X V zx zx R' ell) phi phi m1 m1 n1 n1
      compatible compatible (triple-concat-nat-htpy X V L' R' H zx zx ell) in
    let (start , (finish , center)) := reverse-marked-face-slide-with-specified-marks X V L' R' H
      zv zv zx n1 zx ell n1 m1 m1 compatible compatible in
    let true-action := ap (hom A x v) C L R move p in
    let compared := zero-marked-postcomposition-action-along-arrow-path extext A seg-A z zero-z t x v L R p ell in
    let norm0 := path-with-endpoint-comparisons C (D a1) (move L) (move R) (D b1) start action finish in
    let norm1 := path-with-endpoint-comparisons C (D a1) (move L) (move R) (D b1) start true-action finish in
    let cent := concat (D a1 = D b1) image norm0 norm1 center
      (ap (move L = move R) (D a1 = D b1) action true-action
        (\ q → path-with-endpoint-comparisons C (D a1) (move L) (move R) (D b1) start q finish)
        (rev (move L = move R) true-action action compared)) in
    let start' := concat C (D (M a)) (D a1) (move L) edge-l start in
    let finish' := concat C (D (M b)) (D b1) (move R) edge-r finish in
    let middle := splice-path-comparisons-with-endpoint-marks C (D (M a)) (D a1) (D b1) (D (M b))
      (move L) (move R) (cap (ap E E' a b M e)) image true-action edge-l edge-r start finish proof-through cent in
    let move-l := reversed-recovered-loop-from-whiskered-markings extext A seg-A z zero-z t x y w v f g r s p universal a in
    let move-r := reversed-recovered-loop-from-whiskered-markings extext A seg-A z zero-z t x y w v f g r s p universal b in
    (concat C (rec a) (D (M a)) (move L) move-l start' ,
      (concat C (rec b) (D (M b)) (move R) move-r finish' ,
        splice-path-comparisons-with-endpoint-marks C (rec a) (D (M a)) (D (M b)) (rec b)
          (move L) (move R) (ap E C a b rec e) (cap (ap E E' a b M e)) true-action
          move-l move-r start' finish'
          (reversed-recovered-loop-action-through-whiskered-markings extext A seg-A z zero-z t x y w v
            f g r s p universal a b e) middle))

#end actual-recovery-at-the-marked-source-slide

#def reverse-composite-pointed-mark
  ( W : U)
  ( a b z : W)
  ( h : a = b)
  ( n : b = z)
  : concat W z a b (rev W a z (concat W a b z h n)) h = rev W b z n
  :=
    ind-path W a
      (\ b' h' → (z' : W) → (n' : b' = z') →
        concat W z' a b' (rev W a z' (concat W a b' z' h' n')) h' = rev W b' z' n')
      (\ z' n' → ind-path W a
        (\ z'' n'' → concat W z'' a a (rev W a z'' (concat W a a z'' refl n'')) refl = rev W a z'' n'')
        refl z' n') b h z n

#section actual-composite-pointed-loop-action

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables t x y v : A
#variable f : hom A x y
#variable g : hom A y v

#def composed-actual-loop-actions-compare-by-pointed-associativity
  uses (extext A seg-A z zero-z t x y v f g)
  ( ell : zero-morphism A seg-A z zero-z t x = zero-morphism A seg-A z zero-z t x)
  : let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t v in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A y v g t in
    let fg := comp-is-segal A seg-A x y v f g in
    let H := postcomp-is-segal A seg-A x v fg t in
    let mf := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let mg := postcompose-zero-morphism extext A seg-A z zero-z t y v g in
    let mfg := postcompose-zero-morphism extext A seg-A z zero-z t x v fg in
    let moved := change-cone-path-endpoints Y (F zx) (F zx) zy zy (ap X Y zx zx F ell) mf mf in
    change-cone-path-endpoints W (G zy) (G zy) zv zv (ap Y W zy zy G moved) mg mg =
    change-cone-path-endpoints W (H zx) (H zx) zv zv (ap X W zx zx H ell) mfg mfg
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t v in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A y v g t in
    let fg := comp-is-segal A seg-A x y v f g in
    let H := postcomp-is-segal A seg-A x v fg t in
    let K := comp X Y W G F in
    let eta := \ (d : X) → associative-is-segal extext A seg-A t x y v d f g in
    let mf := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let mg := postcompose-zero-morphism extext A seg-A z zero-z t y v g in
    let mfg := postcompose-zero-morphism extext A seg-A z zero-z t x v fg in
    let m := concat W (K zx) (G zy) zv (ap Y W (F zx) zy G mf) mg in
    let a := rev Y (F zx) zy mf in
    let b := rev W (G zy) zv mg in
    let c := rev W (H zx) zv mfg in
    let p0 := ap X Y zx zx F ell in
    let p1 := ap X W zx zx K ell in
    let p2 := ap X W zx zx H ell in
    let move := change-cone-path-endpoints Y (F zx) (F zx) zy zy p0 mf mf in
    let first-action := conjugate-loop-along-path Y zy (F zx) a p0 in
    let outer := \ (q : zy = zy) → conjugate-loop-along-path W zv (G zy) b
      (ap Y W zy zy G q) in
    let target := change-cone-path-endpoints W (H zx) (H zx) zv zv p2 mfg mfg in
    let moved := change-cone-path-endpoints W (G zy) (G zy) zv zv (ap Y W zy zy G move) mg mg in
    let c0 := concat W zv (G zy) (K zx) b (ap Y W zy (F zx) G a) in
    let c1 := rev W (K zx) zv m in
    let q0 := concat W (K zx) (H zx) zv (eta zx) mfg in
    let left-normal := conjugate-loop-along-path W zv (K zx) c0 p1 in
    let right-normal := conjugate-loop-along-path W zv (K zx) c1 p1 in
    let mark-eq := concat (zv = H zx)
      (concat W zv (K zx) (H zx) c1 (eta zx))
      (concat W zv (K zx) (H zx) (rev W (K zx) zv q0) (eta zx)) c
      (ap (K zx = zv) (zv = H zx) m q0
        (\ q → concat W zv (K zx) (H zx) (rev W (K zx) zv q) (eta zx))
        (postcompose-zero-morphism-composite extext A seg-A z zero-z t x y v f g))
      (reverse-composite-pointed-mark W (K zx) (H zx) zv (eta zx) mfg) in
    quintuple-concat (zv = zv) moved (outer move) (outer first-action) left-normal
      right-normal target
      (rev (zv = zv) (outer move) moved
        (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t y v g move))
      (ap (zy = zy) (zv = zv) move first-action outer
        (rev (zy = zy) first-action move
          (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t x y f ell)))
      (compose-conjugated-ap-loops X Y W F G zx zy zv a b ell)
      (ap (zv = K zx) (zv = zv) c0 c1
        (\ q → conjugate-loop-along-path W zv (K zx) q p1)
        (concatenate-reverse-whiskered-path Y W G (F zx) zy zv mf mg))
      (concat (zv = zv) right-normal (conjugate-loop-along-path W zv (H zx) c p2) target
        (conjugated-ap-loops-agree-for-homotopy X W K H eta zx zv c1 c mark-eq ell)
        (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t x v fg ell))

#end actual-composite-pointed-loop-action

#section represented-original-square-at-the-loop-apex

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s

#def marked-action-of-original-arrow-at-loop-apex
  uses (extext A seg-A z zero-z fibers x v)
  ( k : hom A x v)
  : let t := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x) in
    let b := zero-morphism A seg-A z zero-z t v in
    b = b
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let t := first (loops x) in
    let V := hom A t v in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zv := zero-morphism A seg-A z zero-z t v in
    let P := postcomp-is-segal A seg-A x v k t in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x v k in
    change-cone-path-endpoints V (P zx) (P zx) zv zv
      (ap (hom A t x) V zx zx P (first (second (loops x)))) m m

#def represented-original-arrow-at-loop-apex
  uses (extext A seg-A z zero-z fibers x v)
  ( k : hom A x v)
  : let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers (O x) v)
      (ap-hom A A O x v k) = marked-action-of-original-arrow-at-loop-apex k
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (d : A) → first (loops d) in
    let t := O x in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let zx := zero-morphism A seg-A z zero-z t x in
    let P := postcomp-is-segal A seg-A x v k t in
    let abs := postcompose-zero-morphism extext A seg-A z zero-z t x v k in
    let Q := zv = zv in
    let raw := ap (hom A t x) V zx zx P (first (second (loops x))) in
    let old := conjugate-loop-along-path V zv (P zx) (rev V (P zx) zv abs) raw in
    let rep := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v)
      (ap-hom A A O x v k) in
    concat Q rep old (marked-action-of-original-arrow-at-loop-apex k)
      (represented-path-of-chosen-loop-map-via-absorption extext A seg-A z zero-z fibers x v k)
      (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t x v k
        (first (second (loops x))))

#def represented-original-square-action-at-loop-apex
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  : let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let W := hom A (O x) (O v) in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers (O x) v) in
    let zV := zero-morphism A seg-A z zero-z (O x) v in
    let C := zV = zV in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let encode := ap-hom A A O x v in
    let l := comp-is-segal A seg-A (O x) (O y) (O v) (ap-hom A A O x y f) (ap-hom A A O y v r) in
    let r' := comp-is-segal A seg-A (O x) (O w) (O v) (ap-hom A A O x w g) (ap-hom A A O w v s) in
    let ml := ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f r in
    let mr := ap-hom-pullback-cone-composition A A seg-A seg-A O x w v g s in
    let step := marked-action-of-original-arrow-at-loop-apex in
    let pl := concat C (eval l) (eval (encode L)) (step L) (ap W C l (encode L) eval ml)
      (represented-original-arrow-at-loop-apex L) in
    let pr := concat C (eval r') (eval (encode R)) (step R) (ap W C r' (encode R) eval mr)
      (represented-original-arrow-at-loop-apex R) in
    ap W C l r' eval (ap-hom-square-path A A seg-A seg-A O x y w v f g r s p) =
      path-with-endpoint-comparisons C (eval l) (step L) (step R) (eval r') pl
        (ap (hom A x v) C L R step p) pr
  :=
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let W := hom A (O x) (O v) in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers (O x) v) in
    let zV := zero-morphism A seg-A z zero-z (O x) v in
    let C := zV = zV in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let encode := ap-hom A A O x v in
    let l := comp-is-segal A seg-A (O x) (O y) (O v) (ap-hom A A O x y f) (ap-hom A A O y v r) in
    let r' := comp-is-segal A seg-A (O x) (O w) (O v) (ap-hom A A O x w g) (ap-hom A A O w v s) in
    let ml := ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f r in
    let mr := ap-hom-pullback-cone-composition A A seg-A seg-A O x w v g s in
    let step := marked-action-of-original-arrow-at-loop-apex in
    let compare := represented-original-arrow-at-loop-apex in
    let native := ap-hom-square-path A A seg-A seg-A O x y w v f g r s p in
    let image := ap (hom A x v) W L R encode p in
    let work := ap W C l r' eval in
    let pl := ap W C l (encode L) eval ml in
    let pr := ap W C r' (encode R) eval mr in
    let middle := ap W C (encode L) (encode R) eval image in
    let eq := ap-path-with-endpoint-marks W C eval l (encode L) (encode R) r' ml image mr in
    let G := \ (a : hom A x v) → eval (encode a) in
    let action := ap (hom A x v) C L R step p in
    let inner := path-with-endpoint-comparisons C (G L) (step L) (step R) (G R)
      (compare L) action (compare R) in
    let c := ap (hom A x v) C L R G p in
    let natural := triple-concat-nat-htpy (hom A x v) C step G
      (\ a → rev C (G a) (step a) (compare a)) L R p in
    let l' := rev C (step L) (G L) (rev C (G L) (step L) (compare L)) in
    let middle-certified := triple-concat (G L = G R) middle c
      (triple-concat C (G L) (step L) (step R) (G R) l' action (rev C (G R) (step R) (compare R))) inner
      (rev-ap-comp (hom A x v) W C L R encode eval p)
      (rev (G L = G R)
        (triple-concat C (G L) (step L) (step R) (G R) l' action (rev C (G R) (step R) (compare R))) c natural)
      (ap (G L = step L) (G L = G R) l' (compare L)
        (\ k → triple-concat C (G L) (step L) (step R) (G R) k action (rev C (G R) (step R) (compare R)))
        (rev-rev C (G L) (step L) (compare L))) in
    splice-path-comparisons-with-endpoint-marks C (eval l) (G L) (G R) (eval r') (step L) (step R)
      (work native) middle action pl pr (compare L) (compare R) eq middle-certified

#end represented-original-square-at-the-loop-apex
```
