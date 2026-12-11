# The two boundary paths of the recovered pullback loop

The classifier of simultaneous projection fibers changes the endpoints
of the actual cone path by the inverses of the left coordinate path and
the forward right coordinate path. This determines the orientations of
the two represented boundaries after changing to the zero basepoint.
Both boundaries yield inverse loops after transport to the common basepoint.

See Cnossen, Definitions 1.3.13 and 4.1.1 and Theorem 4.2.2, and HoTT Book
§§2.1–2.2 and 2.7.

```rzk
#lang rzk-1

#def change-cone-path-endpoints
  ( W : U)
  ( x y u v : W)
  ( p : x = y)
  ( a : x = u)
  ( b : y = v)
  : u = v
  := triple-concat W u x y v (rev W x u a) p b

#def change-cone-path-endpoints-composite
  ( W : U)
  ( x y u v u' v' : W)
  ( p : x = y)
  ( a : x = u)
  ( b : y = v)
  ( c : u = u')
  ( d : v = v')
  : change-cone-path-endpoints W x y u' v' p (concat W x u u' a c) (concat W y v v' b d) =
      change-cone-path-endpoints W u v u' v' (change-cone-path-endpoints W x y u v p a b) c d
  :=
    let base := change-cone-path-endpoints W x y u v p a b in
    let Goal := \ (j k : W) (e : u = j) (f : v = k) →
      change-cone-path-endpoints W x y j k p (concat W x u j a e) (concat W y v k b f) =
      change-cone-path-endpoints W u v j k base e f in
    ind-path W u (\ j e → (k : W) → (f : v = k) → Goal j k e f)
      (\ k f → ind-path W v (\ k' f' → Goal u k' refl f')
        (rev (u = v) (concat W u u v refl base) base (left-unit-concat W u v base)) k f) u' c v' d

#def simultaneous-fiber-to-base-path-computation
  ( D L R W : U)
  ( f : L → W)
  ( g : R → W)
  ( E : Equiv D (Σ (v : R) , fib L W f (g v)))
  ( h : D)
  ( l : L)
  ( r : R)
  ( a : first (second (first E h)) = l)
  ( b : first (first E h) = r)
  : let down := \ (d : D) → first (second (first E d)) in
    let across := \ (d : D) → first (first E d) in
    let p := second (second (first E h)) in
    first (equiv-simultaneous-fiber-of-pullback-to-base-path D L R W down across f g l r E
      (\ _ → refl) (\ _ → refl)) (h , (a , b)) =
    change-cone-path-endpoints W (f (down h)) (g (across h)) (f l) (g r) p
      (ap L W (down h) l f a) (ap R W (across h) r g b)
  :=
    let down := \ (d : D) → first (second (first E d)) in
    let across := \ (d : D) → first (first E d) in
    let p := second (second (first E h)) in
    let Goal := \ (j : L) (k : R) (c : down h = j) (d : across h = k) →
      first (equiv-simultaneous-fiber-of-pullback-to-base-path D L R W down across f g j k E
        (\ _ → refl) (\ _ → refl)) (h , (c , d)) =
      change-cone-path-endpoints W (f (down h)) (g (across h)) (f j) (g k) p
        (ap L W (down h) j f c) (ap R W (across h) k g d) in
    ind-path L (down h) (\ j c → (k : R) → (d : across h = k) → Goal j k c d)
      (\ k d → ind-path R (across h) (\ k' d' → Goal (down h) k' refl d')
        (rev (f (down h) = g (across h)) (concat W (f (down h)) (f (down h)) (g (across h)) refl p) p
          (left-unit-concat W (f (down h)) (g (across h)) p)) k d) l a r b

#def normalized-cone-path-from-absorption-square
  ( W : U)
  ( x y u v z : W)
  ( p : x = y)
  ( a : x = u)
  ( b : y = v)
  ( r : u = z)
  ( s : v = z)
  ( eq : concat W x y v p b = concat W x u v a (zig-zag-concat W u z v r s))
  : zig-zag-concat W u z v r s = change-cone-path-endpoints W x y u v p a b
  :=
    let base := zig-zag-concat W u z v r s in
    eq-top-cancel-commutative-square W u x y v (rev W x u a) a p base b
      (rev (x = v) (concat W x y v p b) (concat W x u v a base) eq)
      (left-inverse-concat W x u a)

#def loop-of-zig-zag-after-changing-endpoints
  ( W : U)
  ( u v z : W)
  ( r : u = z)
  ( s : v = z)
  ( l : u = u)
  ( m : v = v)
  : let path := change-cone-path-endpoints W u v u v (zig-zag-concat W u z v r s) l m in
    concat W z v z (concat W z u v (rev W u z r) path) s =
      concat W z z z
        (conjugate-loop-along-path W z u (rev W u z r) (rev W u u l))
        (conjugate-loop-along-path W z v (rev W v z s) m)
  :=
    let Goal := \ (a b : W) (p : a = z) (q : b = z) (i : a = a) (j : b = b) →
      let path := change-cone-path-endpoints W a b a b (zig-zag-concat W a z b p q) i j in
      concat W z b z (concat W z a b (rev W a z p) path) q =
        concat W z z z
          (conjugate-loop-along-path W z a (rev W a z p) (rev W a a i))
          (conjugate-loop-along-path W z b (rev W b z q) j) in
    ind-path-end W z (\ a p → (b : W) → (q : b = z) → (i : a = a) → (j : b = b) → Goal a b p q i j)
      (\ b q → ind-path-end W z (\ b' q' → (i : z = z) → (j : b' = b') → Goal z b' refl q' i j)
        (\ i j → rev-associative-concat W z z z z refl (rev W z z i) (concat W z z z refl j)) b q)
      u r v s l m

#def normalized-cone-loop-after-leg-loops
  ( L R W : U)
  ( f : L → W)
  ( g : R → W)
  ( x u : L)
  ( y v : R)
  ( z : W)
  ( a : x = u)
  ( b : y = v)
  ( r : f u = z)
  ( s : g v = z)
  ( p : f x = g y)
  ( h : zig-zag-concat W (f u) z (g v) r s =
    change-cone-path-endpoints W (f x) (g y) (f u) (g v) p
      (ap L W x u f a) (ap R W y v g b))
  ( l : u = u)
  ( m : v = v)
  : let path := change-cone-path-endpoints W (f x) (g y) (f u) (g v) p
      (ap L W x u f (concat L x u u a l)) (ap R W y v g (concat R y v v b m)) in
    concat W z (g v) z (concat W z (f u) (g v) (rev W (f u) z r) path) s =
      concat W z z z
        (conjugate-loop-along-path W z (f u) (rev W (f u) z r) (rev W (f u) (f u) (ap L W u u f l)))
        (conjugate-loop-along-path W z (g v) (rev W (g v) z s) (ap R W v v g m))
  :=
    let a' := ap L W x u f a in
    let b' := ap R W y v g b in
    let l' := ap L W u u f l in
    let m' := ap R W v v g m in
    let Path := f u = g v in
    let base := change-cone-path-endpoints W (f x) (g y) (f u) (g v) p a' b' in
    let step := \ (q : Path) → change-cone-path-endpoints W (f u) (g v) (f u) (g v) q l' m' in
    let close := \ (q : Path) → concat W z (g v) z (concat W z (f u) (g v) (rev W (f u) z r) q) s in
    let actual := change-cone-path-endpoints W (f x) (g y) (f u) (g v) p
      (ap L W x u f (concat L x u u a l)) (ap R W y v g (concat R y v v b m)) in
    let composed := change-cone-path-endpoints W (f x) (g y) (f u) (g v) p
      (concat W (f x) (f u) (f u) a' l') (concat W (g y) (g v) (g v) b' m') in
    let compare := triple-concat Path actual composed (step base)
      (step (zig-zag-concat W (f u) z (g v) r s))
      (let a-img := ap L W x u f (concat L x u u a l) in
       let b-img := ap R W y v g (concat R y v v b m) in
       let a-norm := concat W (f x) (f u) (f u) a' l' in
       let b-norm := concat W (g y) (g v) (g v) b' m' in
       let change := change-cone-path-endpoints W (f x) (g y) (f u) (g v) p in
       concat Path actual (change a-norm b-img) composed
         (ap (f x = f u) Path a-img a-norm (\ q → change q b-img) (ap-concat L W x u u f a l))
         (ap (g y = g v) Path b-img b-norm (change a-norm) (ap-concat R W y v v g b m)))
      (change-cone-path-endpoints-composite W (f x) (g y) (f u) (g v) (f u) (g v) p a' b' l' m')
      (ap Path Path base (zig-zag-concat W (f u) z (g v) r s) step
        (rev Path (zig-zag-concat W (f u) z (g v) r s) base h)) in
    let goal := concat W z z z
      (conjugate-loop-along-path W z (f u) (rev W (f u) z r) (rev W (f u) (f u) l'))
      (conjugate-loop-along-path W z (g v) (rev W (g v) z s) m') in
    concat (z = z) (close actual) (close (step (zig-zag-concat W (f u) z (g v) r s))) goal
      (ap Path (z = z) actual (step (zig-zag-concat W (f u) z (g v) r s)) close compare)
      (loop-of-zig-zag-after-changing-endpoints W (f u) (g v) z r s l' m')

#section recovered-loop-boundary-tests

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

#def recovered-loop-of-simultaneous-test uses (extext A seg-A z zero-z x y w v f g r s p universal)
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
    let E : Equiv X (pullback-hom-cones A seg-A y w v r s t) :=
      (restrict-hom-to-pullback-cone extext A seg-A x y w v f g r s p t , universal t) in
    let c := first (equiv-simultaneous-fiber-of-pullback-to-base-path X Y W V F G R S (zero y) (zero w) E
      (\ _ → refl) (\ _ → refl)) e in
    concat V (zero v) (S (zero w)) (zero v)
      (concat V (zero v) (R (zero y)) (S (zero w))
        (rev V (R (zero y)) (zero v) (postcompose-zero-morphism extext A seg-A z zero-z t y v r)) c)
      (postcompose-zero-morphism extext A seg-A z zero-z t w v s)

#def recovered-loop-of-simultaneous-test-agrees uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t : A)
  ( h : let (b , (i , _)) := fibers x y f in
    hom A t (first (fibers b w (comp-is-segal A seg-A b x w i g))))
  : first (equiv-hom-mixed-span-fiber-to-loop-tests-of-pullback extext A seg-A z zero-z fibers x y w v f g r s p universal t) h =
    recovered-loop-of-simultaneous-test t
      (first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t) h)
  := refl

#def recovered-loop-of-zero-leg-loops uses (extext A seg-A z zero-z x y w v f g r s p universal)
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
    recovered-loop-of-simultaneous-test t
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
    let E : Equiv X (pullback-hom-cones A seg-A y w v r s t) := (rest , universal t) in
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
    let before := first (equiv-simultaneous-fiber-of-pullback-to-base-path X Y W V F G R S
      (zero y) (zero w) E (\ _ → refl) (\ _ → refl)) e in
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
        (simultaneous-fiber-to-base-path-computation X Y W V R S E (zero x) (zero y) (zero w) a' b'))
      (normalized-cone-loop-after-leg-loops Y W V R S (F (zero x)) (zero y) (G (zero x)) (zero w)
        (zero v) a b c d raw base l m)

#def recovered-loop-of-zero-test uses (extext A seg-A z zero-z x y w v f g r s p universal)
  ( t : A)
  : let Z := zero-morphism A seg-A z zero-z t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    recovered-loop-of-simultaneous-test t (Z x , (absorb x y f , absorb x w g)) = refl
  :=
    let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A y v r t in
    let S := postcomp-is-segal A seg-A w v s t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let a := rev V (R (Z y)) (Z v) (absorb y v r) in
    let b := rev V (S (Z w)) (Z v) (absorb w v s) in
    let left := conjugate-loop-along-path V (Z v) (R (Z y)) a refl in
    let right := conjugate-loop-along-path V (Z v) (S (Z w)) b refl in
    let actual := recovered-loop-of-simultaneous-test t (Z x , (absorb x y f , absorb x w g)) in
    triple-concat (Z v = Z v) actual (concat V (Z v) (Z v) (Z v) left right) left refl
      (recovered-loop-of-zero-leg-loops t refl refl)
      (concat-eq-right V (Z v) (Z v) (Z v) left right refl (conjugate-reflexive-loop V (Z v) (S (Z w)) b))
      (conjugate-reflexive-loop V (Z v) (R (Z y)) a)

#def recovered-loop-of-first-mixed-span-boundary-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)))
  : let V := hom A t v in
    let Z := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A y v r t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t y v r in
    let (oy , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t y oy null h in
    recovered-loop-of-simultaneous-test t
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
    let actual := recovered-loop-of-simultaneous-test t
      (first-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t h) in
    concat (Z v = Z v) actual (concat V (Z v) (Z v) (Z v) left right) left
      (recovered-loop-of-zero-leg-loops t q refl)
      (concat-eq-right V (Z v) (Z v) (Z v) left right refl
        (conjugate-reflexive-loop V (Z v) (S (Z w)) (rev V (S (Z w)) (Z v) d)))

#def recovered-loop-of-second-mixed-span-boundary-test
  uses (extext A seg-A z zero-z fibers x y w v f g r s p universal)
  ( t : A)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w)))
  : let V := hom A t v in
    let W := hom A t w in
    let Z := zero-morphism A seg-A z zero-z t in
    let S := postcomp-is-segal A seg-A w v s t in
    let d := postcompose-zero-morphism extext A seg-A z zero-z t w v s in
    let (ow , (null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers w in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t w ow null h in
    recovered-loop-of-simultaneous-test t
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
    let actual := recovered-loop-of-simultaneous-test t
      (second-mixed-span-boundary-test extext A seg-A z zero-z fibers x y w f g t h) in
    quadruple-concat (Z v = Z v) actual (concat V (Z v) (Z v) (Z v) left right)
      (concat V (Z v) (Z v) (Z v) refl right) right (conj inverse)
      (recovered-loop-of-zero-leg-loops t refl (rev W (Z w) (Z w) q))
      (concat-eq-left V (Z v) (Z v) (Z v) left refl
        (conjugate-reflexive-loop V (Z v) (R (Z y)) (rev V (R (Z y)) (Z v) c)) right)
      (left-unit-concat V (Z v) (Z v) right)
      (ap (S (Z w) = S (Z w)) (Z v = Z v) image inverse conj (ap-rev W V (Z w) (Z w) S q))

#end recovered-loop-boundary-tests
```
