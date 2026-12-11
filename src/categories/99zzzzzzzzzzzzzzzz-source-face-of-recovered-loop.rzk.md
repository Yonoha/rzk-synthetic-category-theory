# The original face used in loop recovery

The loop decoder on a simultaneous test is the original square's
representable face, normalized in one step by the two marked
composites to zero. This retains the original specified path.
See Cnossen, Definitions 1.3.13 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section recovered-source-face

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p

#def recovered-loop-as-original-face-with-marked-endpoints
  uses (extext A seg-A z zero-z x y w v f g r s p universal)
  ( t : A)
  ( e : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  : let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let zero := zero-morphism A seg-A z zero-z t in
    let d := first e in
    let a := ap Y V (F d) (zero y) R (first (second e)) in
    let b := ap W V (G d) (zero w) S (second (second e)) in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let rest := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let face := second (second (rest d)) in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t e =
    change-cone-path-endpoints V (R (F d)) (S (G d)) (zero v) (zero v) face
      (concat V (R (F d)) (R (zero y)) (zero v) a m)
      (concat V (S (G d)) (S (zero w)) (zero v) b n)
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let zero := zero-morphism A seg-A z zero-z t in
    let zV := zero v in
    let l := R (zero y) in
    let k := S (zero w) in
    let d := first e in
    let a := ap Y V (F d) (zero y) R (first (second e)) in
    let b := ap W V (G d) (zero w) S (second (second e)) in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let n := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let rest := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let E : Equiv X (pullback-hom-cones A seg-A y w v r s t) := (rest , universal t) in
    let face := second (second (rest d)) in
    let normalized := change-cone-path-endpoints V (R (F d)) (S (G d)) l k face a b in
    let actual := first (equiv-simultaneous-fiber-of-pullback-to-base-path X Y W V F G R S
      (zero y) (zero w) E (\ _ → refl) (\ _ → refl)) e in
    let close := \ (q : l = k) → concat V zV k zV (concat V zV l k (rev V l zV m) q) n in
    let once := change-cone-path-endpoints V (R (F d)) (S (G d)) zV zV face
      (concat V (R (F d)) l zV a m) (concat V (S (G d)) k zV b n) in
    let twice := change-cone-path-endpoints V l k zV zV normalized m n in
    triple-concat (zV = zV) (close actual) (close normalized) twice once
      (ap (l = k) (zV = zV) actual normalized close
        (simultaneous-fiber-to-base-path-computation X Y W V R S E d (zero y) (zero w)
          (first (second e)) (second (second e))))
      (associative-concat V zV l k zV (rev V l zV m) normalized n)
      (rev (zV = zV) once twice
        (change-cone-path-endpoints-composite V (R (F d)) (S (G d)) l k zV zV face a b m n))

#variable t : A

#def source-marked-tests uses (A seg-A z zero-z x y w f g t)
  : U
  := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t

#def original-top-value-of-marked-test uses (A seg-A z zero-z x y w v f g r t)
  ( e : source-marked-tests)
  : hom A t v
  :=
    let F := postcomp-is-segal A seg-A x y f t in
    let R := postcomp-is-segal A seg-A y v r t in
    R (F (first e))

#def original-left-value-of-marked-test uses (A seg-A z zero-z x y w v f g s t)
  ( e : source-marked-tests)
  : hom A t v
  :=
    let G := postcomp-is-segal A seg-A x w g t in
    let S := postcomp-is-segal A seg-A w v s t in
    S (G (first e))

#def original-face-of-marked-test uses (extext A seg-A z zero-z x y w v f g r s p t)
  ( e : source-marked-tests)
  : original-top-value-of-marked-test e = original-left-value-of-marked-test e
  :=
    second (second (restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t (first e)))

#def original-top-mark-of-marked-test uses (extext A seg-A z zero-z x y w v f g r t)
  ( e : source-marked-tests)
  : original-top-value-of-marked-test e = zero-morphism A seg-A z zero-z t v
  :=
    let Y := hom A t y in
    let V := hom A t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let R := postcomp-is-segal A seg-A y v r t in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zv := zero-morphism A seg-A z zero-z t v in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    concat V (original-top-value-of-marked-test e) (R zy) zv
      (ap Y V (F (first e)) zy R (first (second e))) m

#def original-left-mark-of-marked-test uses (extext A seg-A z zero-z x y w v f g s t)
  ( e : source-marked-tests)
  : original-left-value-of-marked-test e = zero-morphism A seg-A z zero-z t v
  :=
    let W := hom A t w in
    let V := hom A t v in
    let G := postcomp-is-segal A seg-A x w g t in
    let S := postcomp-is-segal A seg-A w v s t in
    let zw := zero-morphism A seg-A z zero-z t w in
    let zv := zero-morphism A seg-A z zero-z t v in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    concat V (original-left-value-of-marked-test e) (S zw) zv
      (ap W V (G (first e)) zw S (second (second e))) m

#def recovered-loop-action-on-simultaneous-test-path
  uses (extext A seg-A z zero-z x y w v f g r s p universal t)
  ( e e' : source-marked-tests)
  ( q : e = e')
  : let M := source-marked-tests in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := zv = zv in
    let F := original-top-value-of-marked-test in
    let G := original-left-value-of-marked-test in
    let H := original-face-of-marked-test in
    let l := original-top-mark-of-marked-test in
    let r' := original-left-mark-of-marked-test in
    let recover := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    let normal := \ (k : M) → change-cone-path-endpoints V (F k) (G k) zv zv (H k) (l k) (r' k) in
    let certify := recovered-loop-as-original-face-with-marked-endpoints t in
    let lq := ap M V e e' F q in
    let rq := ap M V e e' G q in
    let face := cancel-left-of-face-square V (F e) (G e) (F e') (G e') (H e) (H e') lq rq
      (rev-nat-htpy M V F G H e e' q) in
    let computed := path-of-marked-path-actions V (F e) (G e) (F e') (G e') zv zv (H e) (H e') lq rq
      (l e) (r' e) (l e') (r' e')
      (marked-parameter-path-naturality M V F zv l e e' q)
      (marked-parameter-path-naturality M V G zv r' e e' q) face in
    ap M L e e' recover q =
    triple-concat L (recover e) (normal e) (normal e') (recover e')
      (rev L (normal e) (recover e) (rev L (recover e) (normal e) (certify e))) computed
      (rev L (recover e') (normal e') (certify e'))
  :=
    let M := source-marked-tests in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := zv = zv in
    let F := original-top-value-of-marked-test in
    let G := original-left-value-of-marked-test in
    let H := original-face-of-marked-test in
    let l := original-top-mark-of-marked-test in
    let r' := original-left-mark-of-marked-test in
    let recover := recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t in
    let normal := \ (k : M) → change-cone-path-endpoints V (F k) (G k) zv zv (H k) (l k) (r' k) in
    let certify := recovered-loop-as-original-face-with-marked-endpoints t in
    let back := \ (k : M) → rev L (recover k) (normal k) (certify k) in
    let lq := ap M V e e' F q in
    let rq := ap M V e e' G q in
    let face := cancel-left-of-face-square V (F e) (G e) (F e') (G e') (H e) (H e') lq rq
      (rev-nat-htpy M V F G H e e' q) in
    let computed := path-of-marked-path-actions V (F e) (G e) (F e') (G e') zv zv (H e) (H e') lq rq
      (l e) (r' e) (l e') (r' e')
      (marked-parameter-path-naturality M V F zv l e e' q)
      (marked-parameter-path-naturality M V G zv r' e e' q) face in
    let tr := \ (a' : normal e = normal e') →
      triple-concat L (recover e) (normal e) (normal e') (recover e')
        (rev L (normal e) (recover e) (back e)) a' (back e') in
    concat (recover e = recover e') (ap M L e e' recover q) (tr (ap M L e e' normal q)) (tr computed)
      (rev (recover e = recover e') (tr (ap M L e e' normal q)) (ap M L e e' recover q)
        (triple-concat-nat-htpy M L normal recover back e e' q))
      (ap (normal e = normal e') (recover e = recover e') (ap M L e e' normal q) computed tr
        (actual-path-of-normalized-family-of-faces M V F G H zv zv l r' e e' q))

#end recovered-source-face

#section slide-of-original-face

#variables X Y Z W : U
#variable F : X → Y
#variable G : X → Z
#variable R : Y → W
#variable S : Z → W
#variable H : (x : X) → R (F x) = S (G x)
#variable y : Y
#variable z : Z
#variable w : W
#variable m : R y = w
#variable n : S z = w

#def top-mark-of-transport-test uses (X Y Z W F G R y z w m)
  ( c : simultaneous-pointed-fiber X Y Z F G y z)
  : R (F (first c)) = w
  := concat W (R (F (first c))) (R y) w
    (ap Y W (F (first c)) y R (first (second c))) m

#def left-mark-of-transport-test uses (X Y Z W F G S y z w n)
  ( c : simultaneous-pointed-fiber X Y Z F G y z)
  : S (G (first c)) = w
  := concat W (S (G (first c))) (S z) w
    (ap Z W (G (first c)) z S (second (second c))) n

#def original-face-normalized-at-transport-test uses (X Y Z W F G R S H y z w m n)
  ( c : simultaneous-pointed-fiber X Y Z F G y z)
  : w = w
  :=
    change-cone-path-endpoints W (R (F (first c))) (S (G (first c))) w w (H (first c))
      (top-mark-of-transport-test c) (left-mark-of-transport-test c)

#def top-mark-across-mixed-slide uses (X Y Z W F G R y z w m)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : let c := mixed-transport-start X Y Z F G y z x x' e a b in
    let d := mixed-transport-finish X Y Z F G y z x x' e a b in
    top-mark-of-transport-test c =
      concat W (R (F x)) (R (F x')) w (ap X W x x' (\ u → R (F u)) e) (top-mark-of-transport-test d)
  :=
    let Goal := \ (x'' : X) (e' : x = x'') (a' : F x'' = y) →
      let c := mixed-transport-start X Y Z F G y z x x'' e' a' b in
      let d := mixed-transport-finish X Y Z F G y z x x'' e' a' b in
      top-mark-of-transport-test c =
        concat W (R (F x)) (R (F x'')) w (ap X W x x'' (\ u → R (F u)) e') (top-mark-of-transport-test d) in
    ind-path X x (\ x'' e' → (a' : F x'' = y) → Goal x'' e' a')
      (\ a' →
        let v := top-mark-of-transport-test (x , (a' , b)) in
        rev (R (F x) = w) (concat W (R (F x)) (R (F x)) w refl v) v
          (left-unit-concat W (R (F x)) w v)) x' e a

#def left-mark-across-mixed-slide uses (X Y Z W F G S y z w n)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : let c := mixed-transport-start X Y Z F G y z x x' e a b in
    let d := mixed-transport-finish X Y Z F G y z x x' e a b in
    left-mark-of-transport-test c =
      concat W (S (G x)) (S (G x')) w (ap X W x x' (\ u → S (G u)) e) (left-mark-of-transport-test d)
  :=
    let Goal := \ (x'' : X) (e' : x = x'') (a' : F x'' = y) →
      let c := mixed-transport-start X Y Z F G y z x x'' e' a' b in
      let d := mixed-transport-finish X Y Z F G y z x x'' e' a' b in
      left-mark-of-transport-test c =
        concat W (S (G x)) (S (G x'')) w (ap X W x x'' (\ u → S (G u)) e') (left-mark-of-transport-test d) in
    ind-path X x (\ x'' e' → (a' : F x'' = y) → Goal x'' e' a')
      (\ a' →
        let v := left-mark-of-transport-test (x , (a' , b)) in
        rev (S (G x) = w) (concat W (S (G x)) (S (G x)) w refl v) v
          (left-unit-concat W (S (G x)) w v)) x' e a

#def original-face-action-across-mixed-slide uses (X Y Z W F G R S H y z w m n)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : let M := simultaneous-pointed-fiber X Y Z F G y z in
    let c := mixed-transport-start X Y Z F G y z x x' e a b in
    let d := mixed-transport-finish X Y Z F G y z x x' e a b in
    let L := \ (u : X) → R (F u) in
    let Q := \ (u : X) → S (G u) in
    let p := ap X W x x' L e in
    let q := ap X W x x' Q e in
    ap M (w = w) c d original-face-normalized-at-transport-test
      (mixed-transport-source-path X Y Z F G y z x x' e a b) =
      path-of-marked-path-actions W (L x) (Q x) (L x') (Q x') w w (H x) (H x') p q
        (top-mark-of-transport-test c) (left-mark-of-transport-test c)
        (top-mark-of-transport-test d) (left-mark-of-transport-test d)
        (top-mark-across-mixed-slide x x' e a b)
        (left-mark-across-mixed-slide x x' e a b)
        (cancel-left-of-face-square W (L x) (Q x) (L x') (Q x') (H x) (H x') p q
          (rev-nat-htpy X W L Q H x x' e))
  :=
    let M := simultaneous-pointed-fiber X Y Z F G y z in
    let L := \ (u : X) → R (F u) in
    let Q := \ (u : X) → S (G u) in
    let expression := \ (x'' : X) (e' : x = x'') (a' : F x'' = y) →
      let c := mixed-transport-start X Y Z F G y z x x'' e' a' b in
      let d := mixed-transport-finish X Y Z F G y z x x'' e' a' b in
      let p := ap X W x x'' L e' in
      let q := ap X W x x'' Q e' in
      path-of-marked-path-actions W (L x) (Q x) (L x'') (Q x'') w w (H x) (H x'') p q
        (top-mark-of-transport-test c) (left-mark-of-transport-test c)
        (top-mark-of-transport-test d) (left-mark-of-transport-test d)
        (top-mark-across-mixed-slide x x'' e' a' b)
        (left-mark-across-mixed-slide x x'' e' a' b)
        (cancel-left-of-face-square W (L x) (Q x) (L x'') (Q x'') (H x) (H x'') p q
          (rev-nat-htpy X W L Q H x x'' e')) in
    let base := \ (a' : F x = y) →
      let c : M := (x , (a' , b)) in
      let l := top-mark-of-transport-test c in
      let r := left-mark-of-transport-test c in
      let Z := original-face-normalized-at-transport-test c = original-face-normalized-at-transport-test c in
      let v := concat W (L x) (L x) (Q x) refl (H x) in
      let unit-path := left-unit-concat W (L x) (Q x) (H x) in
      let r0 := cancel-left-of-face-square W (L x) (Q x) (L x) (Q x) (H x) (H x) refl refl
        (rev-nat-htpy X W L Q H x x refl) in
      let fixed := \ (q' : v = H x) →
        path-of-marked-path-actions W (L x) (Q x) (L x) (Q x) w w (H x) (H x) refl refl l r l r
          (top-mark-across-mixed-slide x x refl a' b)
          (left-mark-across-mixed-slide x x refl a' b) q' in
      let reduce := ind-path W (L x)
        (\ q' k →
          cancel-left-of-face-square W (L x) q' (L x) q' k k refl refl
            (rev (L x = q') (concat W (L x) (L x) q' refl k) k (left-unit-concat W (L x) q' k))
          = left-unit-concat W (L x) q' k) refl (Q x) (H x) in
      let eq := concat Z (expression x refl a') (fixed unit-path) refl
        (ap (v = H x) Z r0 unit-path fixed reduce)
        (path-of-marked-path-actions-refl W (L x) (Q x) w w (H x) l r) in
      rev Z (expression x refl a') refl eq in
    ind-path X x
      (\ x'' e' → (a' : F x'' = y) →
        let c := mixed-transport-start X Y Z F G y z x x'' e' a' b in
        let d := mixed-transport-finish X Y Z F G y z x x'' e' a' b in
        ap M (w = w) c d original-face-normalized-at-transport-test
          (mixed-transport-source-path X Y Z F G y z x x'' e' a' b) = expression x'' e' a')
      base x' e a

#end slide-of-original-face

#def normalize-face-with-composition-comparisons
  ( W : U)
  ( a b l r z : W)
  ( left : l = a)
  ( right : r = b)
  ( face : a = b)
  ( mark-l : l = z)
  ( mark-r : r = z)
  : change-cone-path-endpoints W l r z z
      (path-with-endpoint-comparisons W l a b r left face right) mark-l mark-r =
    change-cone-path-endpoints W a b z z face
      (concat W a l z (rev W l a left) mark-l)
      (concat W b r z (rev W r b right) mark-r)
  :=
    let A := path-with-endpoint-comparisons W l a b r left face right in
    let B := change-cone-path-endpoints W a b l r face (rev W l a left) (rev W r b right) in
    let move := change-cone-path-endpoints W l r z z in
    let fixed := \ (p : l = a) → triple-concat W l a b r p face (rev W r b right) in
    let da := rev W a l (rev W l a left) in
    let combined := change-cone-path-endpoints W a b z z face
      (concat W a l z (rev W l a left) mark-l)
      (concat W b r z (rev W r b right) mark-r) in
    concat (z = z) (move A mark-l mark-r) (move B mark-l mark-r) combined
      (ap (l = r) (z = z) A B (\ p → move p mark-l mark-r)
        (ap (l = a) (l = r) left da fixed
          (rev (l = a) da left (rev-rev W l a left))))
      (rev (z = z) combined (move B mark-l mark-r)
        (change-cone-path-endpoints-composite W a b l r z z face
          (rev W l a left) (rev W r b right) mark-l mark-r))

#section original-loop-from-whiskered-supplied-path

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p
#variable t : A

#def recovered-loop-as-whiskered-supplied-path
  uses (extext A seg-A z zero-z x y w v f g r s p universal t)
  ( e : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  : let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t v in
    let d := first e in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let whisker := comp-is-segal A seg-A t x v d in
    let a := associative-is-segal extext A seg-A t x y v d f r in
    let b := associative-is-segal extext A seg-A t x w v d g s in
    let top := original-top-value-of-marked-test A seg-A z zero-z x y w v f g r t e in
    let left := original-left-value-of-marked-test A seg-A z zero-z x y w v f g s t e in
    let mark-top := original-top-mark-of-marked-test extext A seg-A z zero-z x y w v f g r t e in
    let mark-left := original-left-mark-of-marked-test extext A seg-A z zero-z x y w v f g s t e in
    recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t e =
      change-cone-path-endpoints V (whisker L) (whisker R) Z Z
        (ap (hom A x v) V L R whisker p)
        (concat V (whisker L) top Z (rev V top (whisker L) a) mark-top)
        (concat V (whisker R) left Z (rev V left (whisker R) b) mark-left)
  :=
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t v in
    let d := first e in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let whisker := comp-is-segal A seg-A t x v d in
    let a := associative-is-segal extext A seg-A t x y v d f r in
    let b := associative-is-segal extext A seg-A t x w v d g s in
    let top := original-top-value-of-marked-test A seg-A z zero-z x y w v f g r t e in
    let left := original-left-value-of-marked-test A seg-A z zero-z x y w v f g s t e in
    let mark-top := original-top-mark-of-marked-test extext A seg-A z zero-z x y w v f g r t e in
    let mark-left := original-left-mark-of-marked-test extext A seg-A z zero-z x y w v f g s t e in
    let f' := ap (hom A x v) V L R whisker p in
    let mid := path-with-endpoint-comparisons V top (whisker L) (whisker R) left a f' b in
    let shallow := change-cone-path-endpoints V top left Z Z mid mark-top mark-left in
    let target := change-cone-path-endpoints V (whisker L) (whisker R) Z Z f'
      (concat V (whisker L) top Z (rev V top (whisker L) a) mark-top)
      (concat V (whisker R) left Z (rev V left (whisker R) b) mark-left) in
    concat (Z = Z)
      (recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t e) shallow target
      (recovered-loop-as-original-face-with-marked-endpoints extext A seg-A z zero-z x y w v f g r s p universal t e)
      (normalize-face-with-composition-comparisons V (whisker L) (whisker R) top left Z a b f' mark-top mark-left)

#end original-loop-from-whiskered-supplied-path

#def reverse-marked-face-at-identity-data
  ( W : U)
  ( a b z z' : W)
  ( h : a = b)
  ( n : b = z)
  ( n' : b = z')
  : let L := z = z' in
    let m := concat W a b z h n in
    let m' := concat W a b z' h n' in
    let face := change-cone-path-endpoints W a b z' z h m' n in
    let from := rev W z' z face in
    let left := change-cone-path-endpoints W a a z z' refl m m' in
    let right := change-cone-path-endpoints W b b z z' refl n n' in
    let middle := path-of-marked-path-actions W a a b b z z' refl refl h h m m' n n'
      refl refl (rev-refl-id-triple-concat W a b h) in
    Σ (p : from = left) , Σ (q : from = right) ,
      path-with-endpoint-comparisons L from left right from p middle q = refl
  :=
    let Goal := \ (b' z0 z1 : W) (h' : a = b') (n0 : b' = z0) (n1 : b' = z1) →
      let L := z0 = z1 in
      let m0 := concat W a b' z0 h' n0 in
      let m1 := concat W a b' z1 h' n1 in
      let face := change-cone-path-endpoints W a b' z1 z0 h' m1 n0 in
      let from := rev W z1 z0 face in
      let left := change-cone-path-endpoints W a a z0 z1 refl m0 m1 in
      let right := change-cone-path-endpoints W b' b' z0 z1 refl n0 n1 in
      let middle := path-of-marked-path-actions W a a b' b' z0 z1 refl refl h' h'
        m0 m1 n0 n1 refl refl (rev-refl-id-triple-concat W a b' h') in
      Σ (p : from = left) , Σ (q : from = right) ,
        path-with-endpoint-comparisons L from left right from p middle q = refl in
    ind-path W a
      (\ b' h' → (z0 z1 : W) → (n0 : b' = z0) → (n1 : b' = z1) → Goal b' z0 z1 h' n0 n1)
      (\ z0 z1 n0 n1 →
        ind-path W a
          (\ z2 m0 → (z3 : W) → (m1 : a = z3) → Goal a z2 z3 refl m0 m1)
          (\ z3 m1 → ind-path W a (\ z4 m2 → Goal a a z4 refl refl m2) (refl , (refl , refl)) z3 m1)
          z0 n0 z1 n1) b h z z' n n'

#section reverse-face-on-marked-slide

#variables X W : U
#variable F : X → W
#variable G : X → W
#variable H : (x : X) → F x = G x
#variables z z' : W
#variable x : X
#variable n : G x = z

#def reverse-marked-face-of-slide-test uses (X W F G H z z')
  ( d : simultaneous-pointed-fiber X W W F G z' z)
  : z = z'
  :=
    rev W z' z
      (change-cone-path-endpoints W (F (first d)) (G (first d)) z' z (H (first d))
        (first (second d)) (second (second d)))

#def start-of-reverse-marked-face-slide uses (X W F G H z z' x n)
  ( y : X)
  ( e : x = y)
  ( n' : G y = z')
  : let m := concat W (F x) (G x) z (H x) n in
    let m' := concat W (F y) (G y) z' (H y) n' in
    let a := mixed-transport-start X W W F G z' z x y e m' n in
    reverse-marked-face-of-slide-test a =
      change-cone-path-endpoints W (F x) (F y) z z' (ap X W x y F e) m m'
  :=
    let m := concat W (F x) (G x) z (H x) n in
    ind-path X x
      (\ y' e' → (target-mark : G y' = z') →
        let m' := concat W (F y') (G y') z' (H y') target-mark in
        let a := mixed-transport-start X W W F G z' z x y' e' m' n in
        reverse-marked-face-of-slide-test a =
          change-cone-path-endpoints W (F x) (F y') z z' (ap X W x y' F e') m m')
      (\ target-mark → first (reverse-marked-face-at-identity-data W (F x) (G x) z z' (H x) n target-mark)) y e n'

#def finish-of-reverse-marked-face-slide uses (X W F G H z z' x n)
  ( y : X)
  ( e : x = y)
  ( n' : G y = z')
  : let m' := concat W (F y) (G y) z' (H y) n' in
    let b := mixed-transport-finish X W W F G z' z x y e m' n in
    reverse-marked-face-of-slide-test b =
      change-cone-path-endpoints W (G x) (G y) z z' (ap X W x y G e) n n'
  :=
    ind-path X x
      (\ y' e' → (target-mark : G y' = z') →
        let m' := concat W (F y') (G y') z' (H y') target-mark in
        let b := mixed-transport-finish X W W F G z' z x y' e' m' n in
        reverse-marked-face-of-slide-test b =
          change-cone-path-endpoints W (G x) (G y') z z' (ap X W x y' G e') n target-mark)
      (\ target-mark → first (second (reverse-marked-face-at-identity-data W (F x) (G x) z z' (H x) n target-mark)))
      y e n'

#def reverse-marked-face-slide-is-pointed-action uses (X W F G H z z' x n)
  ( y : X)
  ( e : x = y)
  ( n' : G y = z')
  : let L := z = z' in
    let m := concat W (F x) (G x) z (H x) n in
    let m' := concat W (F y) (G y) z' (H y) n' in
    let a := mixed-transport-start X W W F G z' z x y e m' n in
    let b := mixed-transport-finish X W W F G z' z x y e m' n in
    let D := reverse-marked-face-of-slide-test in
    let l := change-cone-path-endpoints W (F x) (F y) z z' (ap X W x y F e) m m' in
    let r := change-cone-path-endpoints W (G x) (G y) z z' (ap X W x y G e) n n' in
    let p := path-of-marked-path-actions W (F x) (F y) (G x) (G y) z z'
      (ap X W x y F e) (ap X W x y G e) (H x) (H y) m m' n n'
      refl refl (triple-concat-nat-htpy X W F G H x y e) in
    ap (simultaneous-pointed-fiber X W W F G z' z) L a b D
      (mixed-transport-source-path X W W F G z' z x y e m' n) =
      path-with-endpoint-comparisons L (D a) l r (D b)
        (start-of-reverse-marked-face-slide y e n') p (finish-of-reverse-marked-face-slide y e n')
  :=
    let L := z = z' in
    let E := simultaneous-pointed-fiber X W W F G z' z in
    let D := reverse-marked-face-of-slide-test in
    let m := concat W (F x) (G x) z (H x) n in
    let Goal := \ (y' : X) (e' : x = y') (target-mark : G y' = z') →
      let m' := concat W (F y') (G y') z' (H y') target-mark in
      let a := mixed-transport-start X W W F G z' z x y' e' m' n in
      let b := mixed-transport-finish X W W F G z' z x y' e' m' n in
      let l := change-cone-path-endpoints W (F x) (F y') z z' (ap X W x y' F e') m m' in
      let r := change-cone-path-endpoints W (G x) (G y') z z' (ap X W x y' G e') n target-mark in
      let p := path-of-marked-path-actions W (F x) (F y') (G x) (G y') z z'
        (ap X W x y' F e') (ap X W x y' G e') (H x) (H y') m m' n target-mark
        refl refl (triple-concat-nat-htpy X W F G H x y' e') in
      ap E L a b D (mixed-transport-source-path X W W F G z' z x y' e' m' n) =
        path-with-endpoint-comparisons L (D a) l r (D b)
          (start-of-reverse-marked-face-slide y' e' target-mark) p (finish-of-reverse-marked-face-slide y' e' target-mark) in
    ind-path X x
      (\ y' e' → (target-mark : G y' = z') → Goal y' e' target-mark)
      (\ target-mark →
        let m' := concat W (F x) (G x) z' (H x) target-mark in
        let a : E := (x , (m' , n)) in
        let info := reverse-marked-face-at-identity-data W (F x) (G x) z z' (H x) n target-mark in
        let (u , (v , cert)) := info in
        let l := change-cone-path-endpoints W (F x) (F x) z z' refl m m' in
        let r := change-cone-path-endpoints W (G x) (G x) z z' refl n target-mark in
        let middle := path-of-marked-path-actions W (F x) (F x) (G x) (G x) z z'
          refl refl (H x) (H x) m m' n target-mark refl refl (rev-refl-id-triple-concat W (F x) (G x) (H x)) in
        rev (D a = D a) (path-with-endpoint-comparisons L (D a) l r (D a) u middle v) refl cert)
      y e n'

#end reverse-face-on-marked-slide

#def transport-mapping-a-marking
  ( X : U)
  ( P Q : X → U)
  ( h : (x : X) → P x → Q x)
  ( x y : X)
  ( e : x = y)
  ( u : P x)
  : h y (transport X P x y e u) = transport X Q x y e (h x u)
  :=
    ind-path X x
      (\ y' e' → h y' (transport X P x y' e' u) = transport X Q x y' e' (h x u)) refl y e

#section comparison-of-mixed-transport-slides

#variables X Y Z W : U
#variable F : X → Y
#variable G : X → Z
#variables L R : X → W
#variable a : Y
#variable b : Z
#variables z z' : W
#variable left-marking : (x : X) → (F x = a) → L x = z'
#variable right-marking : (x : X) → (G x = b) → R x = z

#def map-mixed-markings uses (X Y Z W F G L R a b z z' left-marking right-marking)
  ( c : simultaneous-pointed-fiber X Y Z F G a b)
  : simultaneous-pointed-fiber X W W L R z' z
  := (first c , (left-marking (first c) (first (second c)), right-marking (first c) (second (second c))))

#def map-mixed-slide-source uses (X Y Z W F G L R a b z z' left-marking right-marking)
  ( x x' : X)
  ( e : x = x')
  ( u : F x' = a)
  ( v : G x = b)
  : map-mixed-markings (mixed-transport-start X Y Z F G a b x x' e u v) =
    mixed-transport-start X W W L R z' z x x' e (left-marking x' u) (right-marking x v)
  :=
    let Q := simultaneous-pointed-fiber X W W L R z' z in
    let p := rev X x x' e in
    let U0 := \ (d : X) → F d = a in
    let U1 := \ (d : X) → L d = z' in
    let u0 := left-marking x (transport X U0 x' x p u) in
    let u1 := transport X U1 x' x p (left-marking x' u) in
    ap (L x = z') Q u0 u1 (\ w → (x , (w , right-marking x v)))
      (transport-mapping-a-marking X U0 U1 left-marking x' x p u)

#def map-mixed-slide-target uses (X Y Z W F G L R a b z z' left-marking right-marking)
  ( x x' : X)
  ( e : x = x')
  ( u : F x' = a)
  ( v : G x = b)
  : map-mixed-markings (mixed-transport-finish X Y Z F G a b x x' e u v) =
    mixed-transport-finish X W W L R z' z x x' e (left-marking x' u) (right-marking x v)
  :=
    let Q := simultaneous-pointed-fiber X W W L R z' z in
    let V0 := \ (d : X) → G d = b in
    let V1 := \ (d : X) → R d = z in
    let v0 := right-marking x' (transport X V0 x x' e v) in
    let v1 := transport X V1 x x' e (right-marking x v) in
    ap (R x' = z) Q v0 v1 (\ w → (x' , (left-marking x' u , w)))
      (transport-mapping-a-marking X V0 V1 right-marking x x' e v)

#def map-mixed-markings-on-actual-slide uses (X Y Z W F G L R a b z z' left-marking right-marking)
  ( x x' : X)
  ( e : x = x')
  ( u : F x' = a)
  ( v : G x = b)
  : let P := simultaneous-pointed-fiber X Y Z F G a b in
    let Q := simultaneous-pointed-fiber X W W L R z' z in
    let M := map-mixed-markings in
    let c := mixed-transport-start X Y Z F G a b x x' e u v in
    let d := mixed-transport-finish X Y Z F G a b x x' e u v in
    let c' := mixed-transport-start X W W L R z' z x x' e (left-marking x' u) (right-marking x v) in
    let d' := mixed-transport-finish X W W L R z' z x x' e (left-marking x' u) (right-marking x v) in
    ap P Q c d M (mixed-transport-source-path X Y Z F G a b x x' e u v) =
      path-with-endpoint-comparisons Q (M c) c' d' (M d)
        (map-mixed-slide-source x x' e u v)
        (mixed-transport-source-path X W W L R z' z x x' e (left-marking x' u) (right-marking x v))
        (map-mixed-slide-target x x' e u v)
  :=
    let P := simultaneous-pointed-fiber X Y Z F G a b in
    let Q := simultaneous-pointed-fiber X W W L R z' z in
    let M := map-mixed-markings in
    ind-path X x
      (\ x'' e' → (u' : F x'' = a) →
        let c := mixed-transport-start X Y Z F G a b x x'' e' u' v in
        let d := mixed-transport-finish X Y Z F G a b x x'' e' u' v in
        let c' := mixed-transport-start X W W L R z' z x x'' e' (left-marking x'' u') (right-marking x v) in
        let d' := mixed-transport-finish X W W L R z' z x x'' e' (left-marking x'' u') (right-marking x v) in
        ap P Q c d M (mixed-transport-source-path X Y Z F G a b x x'' e' u' v) =
          path-with-endpoint-comparisons Q (M c) c' d' (M d)
            (map-mixed-slide-source x x'' e' u' v)
            (mixed-transport-source-path X W W L R z' z x x'' e' (left-marking x'' u') (right-marking x v))
            (map-mixed-slide-target x x'' e' u' v))
      (\ _ → refl) x' e u

#end comparison-of-mixed-transport-slides

#section mark-a-composite-of-the-original-span

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables t x y v : A
#variable f : hom A x y
#variable r : hom A y v

#def mark-whiskered-composite-test uses (extext A seg-A z zero-z t x y v f r)
  ( d : hom A t x)
  ( e : comp-is-segal A seg-A t x y d f = zero-morphism A seg-A z zero-z t y)
  : comp-is-segal A seg-A t x v d (comp-is-segal A seg-A x y v f r) =
    zero-morphism A seg-A z zero-z t v
  :=
    let V := hom A t v in
    let Y := hom A t y in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let R := postcomp-is-segal A seg-A y v r t in
    let composite := comp-is-segal A seg-A x y v f r in
    let L := postcomp-is-segal A seg-A x v composite t in
    let a := associative-is-segal extext A seg-A t x y v d f r in
    let tail := concat V (R (F d)) (R zy) zv
      (ap Y V (F d) zy R e) (postcompose-zero-morphism extext A seg-A z zero-z t y v r) in
    concat V (L d) (R (F d)) zv (rev V (R (F d)) (L d) a) tail

#def mark-whiskered-composite-at-zero uses (extext A seg-A z zero-z t x y v f r)
  : let zx := zero-morphism A seg-A z zero-z t x in
    let e := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let composite := comp-is-segal A seg-A x y v f r in
    mark-whiskered-composite-test zx e =
      postcompose-zero-morphism extext A seg-A z zero-z t x v composite
  :=
    let V := hom A t v in
    let Y := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let R := postcomp-is-segal A seg-A y v r t in
    let composite := comp-is-segal A seg-A x y v f r in
    let L := postcomp-is-segal A seg-A x v composite t in
    let a := associative-is-segal extext A seg-A t x y v zx f r in
    let e := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x v composite in
    let tail := concat V (R (F zx)) (R zy) zv
      (ap Y V (F zx) zy R e) (postcompose-zero-morphism extext A seg-A z zero-z t y v r) in
    let put := concat V (L zx) (R (F zx)) zv (rev V (R (F zx)) (L zx) a) in
    concat (L zx = zv) (put tail) (put (concat V (R (F zx)) (L zx) zv a m)) m
      (ap (R (F zx) = zv) (L zx = zv) tail (concat V (R (F zx)) (L zx) zv a m) put
        (postcompose-zero-morphism-composite extext A seg-A z zero-z t x y v f r))
      (retraction-preconcat V (R (F zx)) (L zx) zv a m)

#end mark-a-composite-of-the-original-span

#section map-recovered-path-through-whiskered-face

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

#def whiskered-supplied-face uses (A seg-A t x y w v f g r s p)
  ( d : hom A t x)
  : let L := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t in
    let R := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t in
    L d = R d
  :=
    ap (hom A x v) (hom A t v) (comp-is-segal A seg-A x y v f r) (comp-is-segal A seg-A x w v g s)
      (comp-is-segal A seg-A t x v d) p

#def map-markings-through-original-composites
  uses (extext A seg-A z zero-z t x y w v f g r s)
  : let X := hom A t x in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t in
    let R := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t in
    simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t →
      simultaneous-pointed-fiber X V V L R zv zv
  :=
    map-mixed-markings (hom A t x) (hom A t y) (hom A t w) (hom A t v)
      (postcomp-is-segal A seg-A x y f t) (postcomp-is-segal A seg-A x w g t)
      (postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t)
      (postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t)
      (zero-morphism A seg-A z zero-z t y) (zero-morphism A seg-A z zero-z t w)
      (zero-morphism A seg-A z zero-z t v) (zero-morphism A seg-A z zero-z t v)
      (mark-whiskered-composite-test extext A seg-A z zero-z t x y v f r)
      (mark-whiskered-composite-test extext A seg-A z zero-z t x w v g s)

#def reversed-recovered-loop-of-original-test
  uses (extext A seg-A z zero-z t x y w v f g r s p universal)
  ( e : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  : zero-morphism A seg-A z zero-z t v = zero-morphism A seg-A z zero-z t v
  :=
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    rev V zv zv (recovered-loop-of-simultaneous-test
      extext A seg-A z zero-z x y w v f g r s p universal t e)

#def reversed-recovered-loop-from-whiskered-markings
  uses (extext A seg-A z zero-z t x y w v f g r s p universal)
  ( e : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  : let X := hom A t x in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t in
    let R := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t in
    reversed-recovered-loop-of-original-test e =
      reverse-marked-face-of-slide-test X V L R whiskered-supplied-face zv zv
        (map-markings-through-original-composites e)
  :=
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t in
    let R := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t in
    let d := first e in
    let data := map-markings-through-original-composites e in
    ap (zv = zv) (zv = zv)
      (recovered-loop-of-simultaneous-test extext A seg-A z zero-z x y w v f g r s p universal t e)
      (change-cone-path-endpoints V (L d) (R d) zv zv (whiskered-supplied-face d)
        (first (second data)) (second (second data)))
      (rev V zv zv)
      (recovered-loop-as-whiskered-supplied-path extext A seg-A z zero-z x y w v f g r s p universal t e)

#def reversed-recovered-loop-action-through-whiskered-markings
  uses (extext A seg-A z zero-z t x y w v f g r s p universal)
  ( c d : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  ( h : c = d)
  : let X := hom A t x in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t in
    let R := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t in
    let M := map-markings-through-original-composites in
    let D := reverse-marked-face-of-slide-test X V L R whiskered-supplied-face zv zv in
    let Test := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let Test' := simultaneous-pointed-fiber X V V L R zv zv in
    let F := reversed-recovered-loop-of-original-test in
    ap Test (zv = zv) c d F h =
      path-with-endpoint-comparisons (zv = zv) (F c) (D (M c)) (D (M d)) (F d)
        (reversed-recovered-loop-from-whiskered-markings c)
        (ap Test' (zv = zv) (M c) (M d) D (ap Test Test' c d M h))
        (reversed-recovered-loop-from-whiskered-markings d)
  :=
    let X := hom A t x in
    let V := hom A t v in
    let zv := zero-morphism A seg-A z zero-z t v in
    let L := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x y v f r) t in
    let R := postcomp-is-segal A seg-A x v (comp-is-segal A seg-A x w v g s) t in
    let M := map-markings-through-original-composites in
    let D := reverse-marked-face-of-slide-test X V L R whiskered-supplied-face zv zv in
    let Test := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let Test' := simultaneous-pointed-fiber X V V L R zv zv in
    let F := reversed-recovered-loop-of-original-test in
    let G := \ (a : Test) → D (M a) in
    let eq := reversed-recovered-loop-from-whiskered-markings in
    let C := zv = zv in
    let l := eq c in
    let end-mark := eq d in
    let assemble := \ (q : G c = G d) → path-with-endpoint-comparisons C (F c) (G c) (G d) (F d) l q end-mark in
    let k := ap Test C c d G h in
    let k' := ap Test' C (M c) (M d) D (ap Test Test' c d M h) in
    let nat := triple-concat-nat-htpy Test C G F
      (\ a → rev C (F a) (G a) (eq a)) c d h in
    let back := rev C (F d) (G d) end-mark in
    let turn := ap (F c = G c) (F c = F d) (rev C (G c) (F c) (rev C (F c) (G c) l)) l
      (\ q → triple-concat C (F c) (G c) (G d) (F d) q k back)
      (rev-rev C (F c) (G c) l) in
    triple-concat (F c = F d) (ap Test C c d F h)
      (triple-concat C (F c) (G c) (G d) (F d) (rev C (G c) (F c) (rev C (F c) (G c) l)) k back)
      (assemble k) (assemble k')
      (rev (F c = F d)
        (triple-concat C (F c) (G c) (G d) (F d) (rev C (G c) (F c) (rev C (F c) (G c) l)) k back)
        (ap Test C c d F h) nat) turn
      (ap (G c = G d) (F c = F d) k k' assemble (ap-comp Test Test' C c d M D h))

#end map-recovered-path-through-whiskered-face

#section reverse-slide-with-actual-marks

#variables X W : U
#variable F : X → W
#variable G : X → W
#variable H : (x : X) → F x = G x
#variables z z' : W
#variable x : X
#variable n : G x = z

#def reverse-marked-face-slide-with-specified-marks uses (X W F G H z z' x n)
  ( y : X)
  ( e : x = y)
  ( n' : G y = z')
  ( m : F x = z)
  ( m' : F y = z')
  ( h : m = concat W (F x) (G x) z (H x) n)
  ( h' : m' = concat W (F y) (G y) z' (H y) n')
  : let Test := simultaneous-pointed-fiber X W W F G z' z in
    let L := z = z' in
    let a := mixed-transport-start X W W F G z' z x y e m' n in
    let b := mixed-transport-finish X W W F G z' z x y e m' n in
    let D := reverse-marked-face-of-slide-test X W F G H z z' in
    let left := change-cone-path-endpoints W (F x) (F y) z z' (ap X W x y F e) m m' in
    let right := change-cone-path-endpoints W (G x) (G y) z z' (ap X W x y G e) n n' in
    let p := path-of-marked-path-actions W (F x) (F y) (G x) (G y) z z'
      (ap X W x y F e) (ap X W x y G e) (H x) (H y) m m' n n'
      h h' (triple-concat-nat-htpy X W F G H x y e) in
    Σ (c : D a = left) , Σ (d : D b = right) ,
      ap Test L a b D (mixed-transport-source-path X W W F G z' z x y e m' n) =
        path-with-endpoint-comparisons L (D a) left right (D b) c p d
  :=
    let Test := simultaneous-pointed-fiber X W W F G z' z in
    let L := z = z' in
    let D := reverse-marked-face-of-slide-test X W F G H z z' in
    let u := concat W (F x) (G x) z (H x) n in
    let v := concat W (F y) (G y) z' (H y) n' in
    let Goal := \ (m0 : F x = z) (m1 : F y = z') (h0 : m0 = u) (h1 : m1 = v) →
      let a := mixed-transport-start X W W F G z' z x y e m1 n in
      let b := mixed-transport-finish X W W F G z' z x y e m1 n in
      let left := change-cone-path-endpoints W (F x) (F y) z z' (ap X W x y F e) m0 m1 in
      let right := change-cone-path-endpoints W (G x) (G y) z z' (ap X W x y G e) n n' in
      let p := path-of-marked-path-actions W (F x) (F y) (G x) (G y) z z'
        (ap X W x y F e) (ap X W x y G e) (H x) (H y) m0 m1 n n'
        h0 h1 (triple-concat-nat-htpy X W F G H x y e) in
      Σ (c : D a = left) , Σ (d : D b = right) ,
        ap Test L a b D (mixed-transport-source-path X W W F G z' z x y e m1 n) =
          path-with-endpoint-comparisons L (D a) left right (D b) c p d in
    let base : Goal u v refl refl := (start-of-reverse-marked-face-slide X W F G H z z' x n y e n' ,
      (finish-of-reverse-marked-face-slide X W F G H z z' x n y e n' ,
       reverse-marked-face-slide-is-pointed-action X W F G H z z' x n y e n')) in
    ind-path-end (F x = z) u
      (\ m0 h0 → (m1 : F y = z') → (h1 : m1 = v) → Goal m0 m1 h0 h1)
      (\ m1 h1 → ind-path-end (F y = z') v
        (\ m2 h2 → Goal u m2 refl h2) base m1 h1) m h m' h'

#end reverse-slide-with-actual-marks

#def ap-path-with-endpoint-marks
  ( A B : U)
  ( F : A → B)
  ( a b c d : A)
  ( l : a = b)
  ( p : b = c)
  ( r : d = c)
  : ap A B a d F (path-with-endpoint-comparisons A a b c d l p r) =
    path-with-endpoint-comparisons B (F a) (F b) (F c) (F d)
      (ap A B a b F l) (ap A B b c F p) (ap A B d c F r)
  :=
    let Goal := \ (b' c' d' : A) (l' : a = b') (p' : b' = c') (r' : d' = c') →
      ap A B a d' F (path-with-endpoint-comparisons A a b' c' d' l' p' r') =
      path-with-endpoint-comparisons B (F a) (F b') (F c') (F d')
        (ap A B a b' F l') (ap A B b' c' F p') (ap A B d' c' F r') in
    ind-path A a
      (\ b' l' → (c' d' : A) → (p' : b' = c') → (r' : d' = c') → Goal b' c' d' l' p' r')
      (\ c' d' p' r' → ind-path A a
        (\ c'' p'' → (d'' : A) → (r'' : d'' = c'') → Goal a c'' d'' refl p'' r'')
        (\ d'' r'' → ind-path-end A a (\ d''' r''' → Goal a a d''' refl refl r''') refl d'' r'')
        c' p' d' r') b l c d p r

#def change-endpoint-marks-twice
  ( A : U)
  ( a b c d b' c' : A)
  ( l : a = b)
  ( r : d = c)
  ( k : b = b')
  ( m : c = c')
  ( p : b' = c')
  : path-with-endpoint-comparisons A a b c d l
      (path-with-endpoint-comparisons A b b' c' c k p m) r =
    path-with-endpoint-comparisons A a b' c' d
      (concat A a b b' l k) p (concat A d c c' r m)
  :=
    let Goal := \ (b0 b1 d0 c0 c1 : A) (l0 : a = b0) (k0 : b0 = b1)
        (p0 : b1 = c1) (m0 : c0 = c1) (r0 : d0 = c0) →
      path-with-endpoint-comparisons A a b0 c0 d0 l0
        (path-with-endpoint-comparisons A b0 b1 c1 c0 k0 p0 m0) r0 =
      path-with-endpoint-comparisons A a b1 c1 d0
        (concat A a b0 b1 l0 k0) p0 (concat A d0 c0 c1 r0 m0) in
    ind-path A a
      (\ b0 l0 → (b1 d0 c0 c1 : A) → (k0 : b0 = b1) → (p0 : b1 = c1) → (m0 : c0 = c1) → (r0 : d0 = c0) →
        Goal b0 b1 d0 c0 c1 l0 k0 p0 m0 r0)
      (\ b1 d0 c0 c1 k0 p0 m0 r0 → ind-path A a
        (\ b2 k2 → (c2 d2 c3 : A) → (p2 : b2 = c3) → (m2 : c2 = c3) → (r2 : d2 = c2) →
          Goal a b2 d2 c2 c3 refl k2 p2 m2 r2)
        (\ c2 d2 c3 p2 m2 r2 → ind-path A a
          (\ c4 p4 → (c5 d5 : A) → (m4 : c5 = c4) → (r4 : d5 = c5) →
            Goal a a d5 c5 c4 refl refl p4 m4 r4)
          (\ c5 d5 m4 r4 → ind-path-end A a
            (\ c6 m6 → (d6 : A) → (r6 : d6 = c6) → Goal a a d6 c6 a refl refl refl m6 r6)
            (\ d6 r6 → ind-path-end A a
              (\ d7 r7 → Goal a a d7 a a refl refl refl refl r7) refl d6 r6) c5 m4 d5 r4)
          c3 p2 c2 d2 m2 r2) b1 k0 c0 d0 c1 p0 m0 r0) b l b' d c c' k p m r

#section mixed-transport-slide-with-changed-marks

#variables X Y Z : U
#variable F : X → Y
#variable G : X → Z
#variables a : Y
#variable b : Z
#variables x y : X
#variable e : x = y

#def mixed-transport-slide-change-marks uses (X Y Z F G a b x y e)
  ( u u' : F y = a)
  ( v v' : G x = b)
  ( c : u = u')
  ( d : v = v')
  : let P := simultaneous-pointed-fiber X Y Z F G a b in
    let K := product (F y = a) (G x = b) in
    let left := \ ((l , r) : K) → mixed-transport-start X Y Z F G a b x y e l r in
    let right := \ ((l , r) : K) → mixed-transport-finish X Y Z F G a b x y e l r in
    let k := concat K (u , v) (u' , v) (u' , v')
      (ap (F y = a) K u u' (\ l → (l , v)) c)
      (ap (G x = b) K v v' (\ r → (u' , r)) d) in
    path-with-endpoint-comparisons P (left (u , v)) (left (u' , v')) (right (u' , v')) (right (u , v))
      (ap K P (u , v) (u' , v') left k)
      (mixed-transport-source-path X Y Z F G a b x y e u' v')
      (ap K P (u , v) (u' , v') right k)
    = mixed-transport-source-path X Y Z F G a b x y e u v
  :=
    let P := simultaneous-pointed-fiber X Y Z F G a b in
    let K := product (F y = a) (G x = b) in
    let left := \ ((l , r) : K) → mixed-transport-start X Y Z F G a b x y e l r in
    let right := \ ((l , r) : K) → mixed-transport-finish X Y Z F G a b x y e l r in
    let h := \ ((l , r) : K) → mixed-transport-source-path X Y Z F G a b x y e l r in
    let source : K := (u , v) in
    let target : K := (u' , v') in
    let k := concat K (u , v) (u' , v) (u' , v')
      (ap (F y = a) K u u' (\ l → (l , v)) c)
      (ap (G x = b) K v v' (\ r → (u' , r)) d) in
    ind-path K source
      (\ j q → path-with-endpoint-comparisons P (left source) (left j) (right j) (right source)
        (ap K P source j left q) (h j) (ap K P source j right q) = h source)
      (left-unit-concat P (left source) (right source) (h source)) target k

#end mixed-transport-slide-with-changed-marks

#def splice-path-comparisons-with-endpoint-marks
  ( A : U)
  ( a b c d b' c' : A)
  ( actual : a = d)
  ( middle : b = c)
  ( wanted : b' = c')
  ( l : a = b)
  ( r : d = c)
  ( k : b = b')
  ( m : c = c')
  ( eq0 : actual = path-with-endpoint-comparisons A a b c d l middle r)
  ( eq1 : middle = path-with-endpoint-comparisons A b b' c' c k wanted m)
  : actual = path-with-endpoint-comparisons A a b' c' d
      (concat A a b b' l k) wanted (concat A d c c' r m)
  :=
    let put := \ (q : b = c) → path-with-endpoint-comparisons A a b c d l q r in
    let part := path-with-endpoint-comparisons A b b' c' c k wanted m in
    let full := path-with-endpoint-comparisons A a b' c' d (concat A a b b' l k) wanted (concat A d c c' r m) in
    triple-concat (a = d) actual (put middle) (put part) full eq0
      (ap (b = c) (a = d) middle part put eq1)
      (change-endpoint-marks-twice A a b c d b' c' l r k m wanted)
```
