# Test loops recovered from a supplied pullback completion

Mapping into the mixed fiber of the two upper legs of an actual
pullback square is equivalent to the loop type of maps into the
fourth vertex at the zero arrow. First identify a simultaneous
fiber with the fiber of the pair of projections. Then compute
that fiber for the actual pullback cone and use the two zero
absorptions to change the endpoints to the same basepoint.
See Cnossen Definitions 1.3.13 and 4.1.5 and Theorem 4.2.2,
and HoTT Book §§2.7 and 4.7.

```rzk
#lang rzk-1

#def equiv-simultaneous-fiber-of-pullback-to-base-path
  ( D L R W : U)
  ( down : D → L)
  ( across : D → R)
  ( f : L → W)
  ( g : R → W)
  ( l : L)
  ( r : R)
  ( E : Equiv D (Σ (v : R) , fib L W f (g v)))
  ( first-leg : (d : D) → first (second (first E d)) = down d)
  ( second-leg : (d : D) → first (first E d) = across d)
  : Equiv (Σ (d : D) , product (down d = l) (across d = r)) (f l = g r)
  :=
    let P := product L R in
    let h : D → P := \ d → (down d , across d) in
    let Face := \ (q : P) → f (first q) = g (second q) in
    let Cone := Σ (v : R) , fib L W f (g v) in
    let Total := Σ (q : P) , Face q in
    let turn : Equiv Cone Total :=
      ( (\ (v , (u , p)) → ((u , v) , p))
      , ( ((\ ((u , v) , p) → (v , (u , p))) , \ _ → refl)
        , ((\ ((u , v) , p) → (v , (u , p))) , \ _ → refl))) in
    let classifier := equiv-comp D Cone Total E turn in
    let proj : Total → P := \ (q , _) → q in
    let witness := \ (d : D) →
      path-product L R (first (proj (first classifier d))) (down d)
        (second (proj (first classifier d))) (across d) (first-leg d) (second-leg d) in
    let sq : map-of-maps D P h Total P proj := ((first classifier , identity P) , witness) in
    let S := Σ (d : D) , product (down d = l) (across d = r) in
    let F1 := fib D P h (l , r) in
    let F2 := fib Total P proj (l , r) in
    let split := total-equiv-family-of-equiv D
      (\ d → product (down d = l) (across d = r)) (\ d → h d = (l , r))
      (\ d → inv-equiv (h d = (l , r)) (product (down d = l) (across d = r))
        (equiv-component-paths-of-product L R (down d) l (across d) r)) in
    let move : Equiv F1 F2 :=
      (map-of-fibers-map-of-maps D P h Total P proj sq (l , r) ,
        is-equiv-map-of-fibers-is-equiv-map-of-maps D P h Total P proj sq
          (second classifier) (is-equiv-identity P) (l , r)) in
    let decode := inv-equiv (f l = g r) F2 (equiv-family-to-first-projection-fiber P Face (l , r)) in
    equiv-comp S F1 (f l = g r) split (equiv-comp F1 F2 (f l = g r) move decode)

#section actual-completion-test-loops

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
#variable universal : has-pullback-hom-mapping-property extext A seg-A x y w v f g r s p

#def equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t : A)
  : let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let zero := zero-morphism A seg-A z zero-z t v in
    Equiv (hom A t a) (zero = zero)
  :=
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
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
    let E : Equiv X (pullback-hom-cones A seg-A y w v r s t) :=
      (restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t , universal t) in
    let data := equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t in
    let Mixed := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let path := equiv-simultaneous-fiber-of-pullback-to-base-path X Y W V F G R S zy zw E
      (\ d → refl) (\ d → refl) in
    let pr := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let ps := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let loop := equiv-comp (R zy = S zw) (zv = S zw) (zv = zv)
      (equiv-preconcat V zv (R zy) (S zw) (rev V (R zy) zv pr))
      (equiv-postconcat V zv (S zw) zv ps) in
    equiv-comp (hom A t a) Mixed (zv = zv) data (equiv-comp Mixed (R zy = S zw) (zv = zv) path loop)

#end actual-completion-test-loops
```
