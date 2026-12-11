# Forward recovery marks of a cocone

```rzk
#lang rzk-1

#def forward-simultaneous-fiber-to-base-path-computation
  ( D L R W : U)
  ( f : L → W)
  ( g : R → W)
  ( classify : D → Σ (v : R) , fib L W f (g v))
  ( h : D)
  ( l : L)
  ( r : R)
  ( a : first (second (classify h)) = l)
  ( b : first (classify h) = r)
  : let down := \ (d : D) → first (second (classify d)) in
    let across := \ (d : D) → first (classify d) in
    let p := second (second (classify h)) in
    simultaneous-zero-test-to-cocone-path D L R W down across f g l r classify (\ _ → refl) (\ _ → refl) (h , (a , b)) =
    change-cone-path-endpoints W (f (down h)) (g (across h)) (f l) (g r) p
      (ap L W (down h) l f a) (ap R W (across h) r g b)
  :=
    let down := \ (d : D) → first (second (classify d)) in
    let across := \ (d : D) → first (classify d) in
    let p := second (second (classify h)) in
    let Goal := \ (j : L) (k : R) (c : down h = j) (d : across h = k) →
      simultaneous-zero-test-to-cocone-path D L R W down across f g j k classify (\ _ → refl) (\ _ → refl) (h , (c , d)) =
      change-cone-path-endpoints W (f (down h)) (g (across h)) (f j) (g k) p
        (ap L W (down h) j f c) (ap R W (across h) k g d) in
    ind-path L (down h) (\ j c → (k : R) → (d : across h = k) → Goal j k c d)
      (\ k d → ind-path R (across h) (\ k' d' → Goal (down h) k' refl d')
        (rev (f (down h) = g (across h)) (concat W (f (down h)) (f (down h)) (g (across h)) refl p) p
          (left-unit-concat W (f (down h)) (g (across h)) p)) k d) l a r b

#section forward-recovery-marks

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

#def forward-recovered-loop-of-simultaneous-test uses (extext A seg-A z zero-z x y w v f g r s p)
  ( t : A)
  ( e : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t)
  : let zv := zero-morphism A seg-A z zero-z t v in zv = zv
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let zero := zero-morphism A seg-A z zero-z t in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let classify := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let c := simultaneous-zero-test-to-cocone-path X Y W V F G R S (zero y) (zero w) classify
      (\ _ → refl) (\ _ → refl) e in
    concat V (zero v) (S (zero w)) (zero v)
      (concat V (zero v) (R (zero y)) (S (zero w))
        (rev V (R (zero y)) (zero v) (postcompose-zero-morphism extext A seg-A z zero-z t y v r)) c)
      (postcompose-zero-morphism extext A seg-A z zero-z t w v s)

#def forward-recovered-loop-of-zero-leg-loops uses (extext A seg-A z zero-z x y w v f g r s p)
  ( t : A)
  ( l : let zy := zero-morphism A seg-A z zero-z t y in zy = zy)
  ( m : let zw := zero-morphism A seg-A z zero-z t w in zw = zw)
  : let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let zero := zero-morphism A seg-A z zero-z t in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let left-loop := ap Y V (zero y) (zero y) R l in
    let right-loop := ap W V (zero w) (zero w) S m in
    forward-recovered-loop-of-simultaneous-test t
      (zero x , (concat Y (F (zero x)) (zero y) (zero y) (absorb x y f) l ,
        concat W (G (zero x)) (zero w) (zero w) (absorb x w g) m)) =
    concat V (zero v) (zero v) (zero v)
      (conjugate-loop-along-path V (zero v) (R (zero y)) (rev V (R (zero y)) (zero v) (absorb y v r))
        (rev V (R (zero y)) (R (zero y)) left-loop))
      (conjugate-loop-along-path V (zero v) (S (zero w)) (rev V (S (zero w)) (zero v) (absorb w v s)) right-loop)
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let zero := zero-morphism A seg-A z zero-z t in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let rest := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let raw := second (second (rest (zero x))) in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let a := absorb x y f in
    let b := absorb x w g in
    let c := absorb y v r in
    let d := absorb w v s in
    let a' := concat Y (F (zero x)) (zero y) (zero y) a l in
    let b' := concat W (G (zero x)) (zero w) (zero w) b m in
    let e : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t := (zero x , (a' , b')) in
    let Path := R (zero y) = S (zero w) in
    let close := \ (q : Path) → concat V (zero v) (S (zero w)) (zero v)
      (concat V (zero v) (R (zero y)) (S (zero w)) (rev V (R (zero y)) (zero v) c) q) d in
    let before := simultaneous-zero-test-to-cocone-path X Y W V F G R S
      (zero y) (zero w) rest (\ _ → refl) (\ _ → refl) e in
    let after := change-cone-path-endpoints V (R (F (zero x))) (S (G (zero x))) (R (zero y)) (S (zero w))
      raw (ap Y V (F (zero x)) (zero y) R a') (ap W V (G (zero x)) (zero w) S b') in
    let goal := concat V (zero v) (zero v) (zero v)
      (conjugate-loop-along-path V (zero v) (R (zero y)) (rev V (R (zero y)) (zero v) c)
        (rev V (R (zero y)) (R (zero y)) (ap Y V (zero y) (zero y) R l)))
      (conjugate-loop-along-path V (zero v) (S (zero w)) (rev V (S (zero w)) (zero v) d)
        (ap W V (zero w) (zero w) S m)) in
    let eq := restrict-hom-to-pullback-cone-at-zero-commutes extext A seg-A z zero-z x y w v f g r s p t in
    let base := normalized-cone-path-from-absorption-square V (R (F (zero x))) (S (G (zero x)))
      (R (zero y)) (S (zero w)) (zero v) raw
      (ap Y V (F (zero x)) (zero y) R a) (ap W V (G (zero x)) (zero w) S b) c d eq in
    concat (zero v = zero v) (close before) (close after) goal
      (ap Path (zero v = zero v) before after close
        (forward-simultaneous-fiber-to-base-path-computation X Y W V R S rest (zero x) (zero y) (zero w) a' b'))
      (normalized-cone-loop-after-leg-loops Y W V R S (F (zero x)) (zero y) (G (zero x)) (zero w)
        (zero v) a b c d raw base l m)

#def forward-recovered-loop-of-first-mixed-span-boundary-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)))
  : let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A y v r t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let (oy , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t y oy null h in
    forward-recovered-loop-of-simultaneous-test t
      (first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t h) =
      conjugate-loop-along-path V (Z v) (R (Z y)) (rev V (R (Z y)) (Z v) c)
        (rev V (R (Z y)) (R (Z y)) (ap (hom A t y) V (Z y) (Z y) R q))
  :=
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let d := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let (oy , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t y oy null h in
    let left := conjugate-loop-along-path V (Z v) (R (Z y)) (rev V (R (Z y)) (Z v) c)
      (rev V (R (Z y)) (R (Z y)) (ap (hom A t y) V (Z y) (Z y) R q)) in
    let right := conjugate-loop-along-path V (Z v) (S (Z w)) (rev V (S (Z w)) (Z v) d) refl in
    let actual := forward-recovered-loop-of-simultaneous-test t
      (first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t h) in
    concat (Z v = Z v) actual (concat V (Z v) (Z v) (Z v) left right) left
      (forward-recovered-loop-of-zero-leg-loops t q refl)
      (concat-eq-right V (Z v) (Z v) (Z v) left right refl
        (conjugate-reflexive-loop V (Z v) (S (Z w)) (rev V (S (Z w)) (Z v) d)))

#def forward-recovered-loop-of-second-mixed-span-boundary-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w)))
  : let V := hom A t v in
    let W := hom A t w in
    let Z := zero-morphism A seg-A z zero-z t in
    let S := postcomp-is-segal A seg-A w v s t in
    let d := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let (ow , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t w ow null h in
    forward-recovered-loop-of-simultaneous-test t
      (second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t h) =
      conjugate-loop-along-path V (Z v) (S (Z w)) (rev V (S (Z w)) (Z v) d)
        (rev V (S (Z w)) (S (Z w)) (ap W V (Z w) (Z w) S q))
  :=
    let V := hom A t v in
    let W := hom A t w in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let d := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let (ow , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t w ow null h in
    let left := conjugate-loop-along-path V (Z v) (R (Z y)) (rev V (R (Z y)) (Z v) c) refl in
    let conj := conjugate-loop-along-path V (Z v) (S (Z w)) (rev V (S (Z w)) (Z v) d) in
    let image := ap W V (Z w) (Z w) S (rev W (Z w) (Z w) q) in
    let inverse := rev V (S (Z w)) (S (Z w)) (ap W V (Z w) (Z w) S q) in
    let right := conj image in
    let actual := forward-recovered-loop-of-simultaneous-test t
      (second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t h) in
    quadruple-concat (Z v = Z v) actual (concat V (Z v) (Z v) (Z v) left right)
      (concat V (Z v) (Z v) (Z v) refl right) right (conj inverse)
      (forward-recovered-loop-of-zero-leg-loops t refl (rev W (Z w) (Z w) q))
      (concat-eq-left V (Z v) (Z v) (Z v) left refl
        (conjugate-reflexive-loop V (Z v) (R (Z y)) (rev V (R (Z y)) (Z v) c)) right)
      (left-unit-concat V (Z v) (Z v) right)
      (ap (S (Z w) = S (Z w)) (Z v = Z v) image inverse conj (ap-rev W V (Z w) (Z w) S q))

#def forward-loop-recovery-agrees-with-leg-at-identity
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( u : A)
  ( j : hom A u v)
  ( δ : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    hom A (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)) a)
  ( test : simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g
    (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u)))
  ( computes : let t := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) δ = test)
  ( boundary : let (t , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t u t null (id-hom A t) in
    forward-recovered-loop-of-simultaneous-test t test =
    conjugate-loop-along-path V (Z v) (R (Z u)) (rev V (R (Z u)) (Z v) c)
      (rev V (R (Z u)) (R (Z u)) (ap (hom A t u) V (Z u) (Z u) R q)))
  : let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := forward-looped-recovery-comparison extext A seg-A z zero-z fibers x y w v f g r s p in
    comp-is-segal A seg-A (O u) a (O v) δ κ = ap-hom A A O u v j
  :=
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let (t , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let κ := forward-looped-recovery-comparison extext A seg-A z zero-z fibers x y w v f g r s p in
    let compare := forward-looped-recovery-comparison-at-test extext A seg-A z zero-z fibers x y w v f g r s p in
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let Path := Z v = Z v in
    let inverse := rev V (Z v) (Z v) in
    let K := hom A t (O v) in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v in
    let enc := first E in
    let original := forward-mixed-span-loop extext A seg-A z zero-z fibers x y w v f g r s p t δ in
    let extract := forward-recovered-loop-of-simultaneous-test t in
    let classifier := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let norm := extract test in
    let normalize := concat Path original (extract (classifier δ)) norm
      refl
      (ap C Path (classifier δ) test extract computes) in
    let R := postcomp-is-segal A seg-A u v j t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t u v j in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t u t null (id-hom A t) in
    let image := ap (hom A t u) V (Z u) (Z u) R q in
    let base := rev V (R (Z u)) (Z v) c in
    let neg := conjugate-loop-along-path V (Z v) (R (Z u)) base (rev V (R (Z u)) (R (Z u)) image) in
    let pos := conjugate-loop-along-path V (Z v) (R (Z u)) base image in
    let actual := comp-is-segal A seg-A t a (O v) δ κ in
    let leg := ap-hom A A O u v j in
    let leg-at-id := comp-is-segal A seg-A t t (O v) (id-hom A t) leg in
    let leg-action := represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t u v j (id-hom A t) in
    let equal := quintuple-concat Path (enc actual) (inverse original) (inverse neg) pos (enc leg-at-id) (enc leg)
      (compare t δ)
      (ap Path Path original neg inverse (concat Path original norm neg normalize boundary))
      (reverse-conjugate-of-reversed-loop V (Z v) (R (Z u)) base image)
      (rev Path (enc leg-at-id) pos leg-action)
      (ap K Path leg-at-id leg enc (id-comp-is-segal A seg-A t (O v) leg)) in
    inv-ap-is-emb K Path enc (is-emb-is-equiv K Path enc (second E)) actual leg equal

#def forward-looped-recovery-on-legs
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let δy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let δw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let κ := forward-looped-recovery-comparison extext A seg-A z zero-z fibers x y w v f g r s p in
    product
      (comp-is-segal A seg-A (O y) a (O v) δy κ = ap-hom A A O y v r)
      (comp-is-segal A seg-A (O w) a (O v) δw κ = ap-hom A A O w v s)
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let O := \ (d : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers d) in
    let (δy , fy) := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let (δw , fw) := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let C := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g in
    let enc := \ (t : A) → first (equiv-hom-mixed-span-fiber-to-simultaneous-tests
      extext A seg-A z zero-z fibers x y w f g t) in
    let unit-test := \ (t : A) (δ : hom A t a) →
      ap (hom A t a) (C t) (comp-is-segal A seg-A t t a (id-hom A t) δ) δ (enc t)
        (id-comp-is-segal A seg-A t a δ) in
    let norm := \ (t : A) (δ : hom A t a) (test : C t)
        (formula : enc t (comp-is-segal A seg-A t t a (id-hom A t) δ) = test) →
      concat (C t) (enc t δ) (enc t (comp-is-segal A seg-A t t a (id-hom A t) δ)) test
        (rev (C t) (enc t (comp-is-segal A seg-A t t a (id-hom A t) δ)) (enc t δ) (unit-test t δ)) formula in
    let hy := id-hom A (O y) in
    let hw := id-hom A (O w) in
    let testy := first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g (O y) hy in
    let testw := second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g (O w) hw in
    (forward-loop-recovery-agrees-with-leg-at-identity y r δy testy (norm (O y) δy testy (fy (O y) hy))
      (forward-recovered-loop-of-first-mixed-span-boundary-test (O y) hy) ,
     forward-loop-recovery-agrees-with-leg-at-identity w s δw testw (norm (O w) δw testw (fw (O w) hw))
      (forward-recovered-loop-of-second-mixed-span-boundary-test (O w) hw))

#def forward-recovery-marks-are-actual
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p)
  : forward-looped-recovery-on-legs =
    oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism-on-legs
      extext A seg-A z zero-z fibers x y w v f g r s p universal
  := refl

#end forward-recovery-marks
```
