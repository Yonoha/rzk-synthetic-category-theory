# Forward loop recovery for a supplied cocone

```rzk
#lang rzk-1

#def simultaneous-zero-test-to-cocone-path
  ( D L R W : U)
  ( down : D → L)
  ( across : D → R)
  ( f : L → W)
  ( g : R → W)
  ( l : L)
  ( r : R)
  ( classify : D → Σ (v : R) , fib L W f (g v))
  ( first-leg : (d : D) → first (second (classify d)) = down d)
  ( second-leg : (d : D) → first (classify d) = across d)
  ( s : Σ (d : D) , product (down d = l) (across d = r))
  : f l = g r
  :=
    let P := product L R in
    let h : D → P := \ d → (down d , across d) in
    let Face := \ (q : P) → f (first q) = g (second q) in
    let Total := Σ (q : P) , Face q in
    let classifier : D → Total := \ d → let (v , (u , p)) := classify d in ((u , v) , p) in
    let proj : Total → P := \ (q , _) → q in
    let witness := \ (d : D) →
      path-product L R (first (proj (classifier d))) (down d)
        (second (proj (classifier d))) (across d) (first-leg d) (second-leg d) in
    let sq : map-of-maps D P h Total P proj := ((classifier , identity P) , witness) in
    let (d , proof) := s in
    let p := first (inv-equiv (h d = (l , r)) (product (down d = l) (across d = r))
      (equiv-component-paths-of-product L R (down d) l (across d) r)) proof in
    let F2 := fib Total P proj (l , r) in
    let decode := inv-equiv (f l = g r) F2 (equiv-family-to-first-projection-fiber P Face (l , r)) in
    first decode (map-of-fibers-map-of-maps D P h Total P proj sq (l , r) (d , p))

#def simultaneous-zero-test-path-is-actual-equivalence
  ( D L R W : U)
  ( down : D → L)
  ( across : D → R)
  ( f : L → W)
  ( g : R → W)
  ( l : L)
  ( r : R)
  ( classify : D → Σ (v : R) , fib L W f (g v))
  ( universal : is-equiv D (Σ (v : R) , fib L W f (g v)) classify)
  ( first-leg : (d : D) → first (second (classify d)) = down d)
  ( second-leg : (d : D) → first (classify d) = across d)
  ( s : Σ (d : D) , product (down d = l) (across d = r))
  : simultaneous-zero-test-to-cocone-path D L R W down across f g l r classify first-leg second-leg s =
    first (equiv-simultaneous-fiber-of-pullback-to-base-path D L R W down across f g l r
      (classify , universal) first-leg second-leg) s
  := refl

#section forward-loop-recovery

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

#def forward-mixed-span-loop
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( t : A)
  ( h : hom A t (looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g))
  : let zero := zero-morphism A seg-A z zero-z t v in zero = zero
  :=
    let X := hom A t x in
    let Y := hom A t y in
    let W := hom A t w in
    let V := hom A t v in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let zv := zero-morphism A seg-A z zero-z t v in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let classify := restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t in
    let data := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) in
    let face := simultaneous-zero-test-to-cocone-path X Y W V F G R S zy zw classify
      (\ d → refl) (\ d → refl) (data h) in
    let pr := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let ps := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    concat V zv (S zw) zv (concat V zv (R zy) (S zw) (rev V (R zy) zv pr) face) ps

#def forward-mixed-span-loop-is-actual-recovery
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p)
  ( t : A)
  ( h : hom A t (looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g))
  : forward-mixed-span-loop t h = first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
      extext A seg-A z zero-z fibers x y w v f g r s p universal t) h
  := refl

#def forward-looped-recovery-comparison
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  : let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    hom A a (O v)
  :=
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let V := hom A a v in
    let zz := zero-morphism A seg-A z zero-z a v in
    let E := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers a v in
    first (inv-equiv (hom A a (O v)) (zz = zz) E)
      (rev V zz zz (forward-mixed-span-loop a (id-hom A a)))

#def forward-looped-recovery-comparison-is-actual
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p)
  : forward-looped-recovery-comparison =
      first (first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
        extext A seg-A z zero-z fibers x y w v f g r s p universal))
  := refl

#def forward-looped-recovery-comparison-at-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( t : A)
  ( h : hom A t (looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g))
  : let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let W := hom A t v in
    let b := zero-morphism A seg-A z zero-z t v in
    first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v)
      (comp-is-segal A seg-A t a (O v) h forward-looped-recovery-comparison) =
    rev W b b (forward-mixed-span-loop t h)
  :=
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let H := \ (d : A) → hom A d a in
    let K := \ (d : A) → hom A d (O v) in
    let zero := \ (d : A) → zero-morphism A seg-A z zero-z d v in
    let C := \ (d : A) → zero d = zero d in
    let E := \ (d : A) → equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers d v in
    let reverse := \ (d : A) (l : C d) → rev (hom A d v) (zero d) (zero d) l in
    let action := \ (d : A) (k : H d) → reverse d (forward-mixed-span-loop d k) in
    let decode := \ (d : A) → first (inv-equiv (K d) (C d) (E d)) in
    let compose := \ (d : A) (k : H d) → decode d (action d k) in
    let computes := contra-yon-evid-twice-pointwise A seg-A a K
      (is-contravariant-representable-is-segal A seg-A (O v)) compose in
    let actual := comp-is-segal A seg-A t a (O v) h forward-looped-recovery-comparison in
    let expected := compose t h in
    let eval := first (E t) in
    concat (C t) (eval actual) (eval expected) (action t h)
      (ap (K t) (C t) actual expected eval (computes t h))
      (inv-equiv-cancel' (K t) (C t) (E t) (action t h))

#def forward-recovery-at-test-is-actual
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p)
  ( t : A)
  ( h : hom A t (looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g))
  : forward-looped-recovery-comparison-at-test t h =
    second (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal) t h
  := refl

#end forward-loop-recovery
```
