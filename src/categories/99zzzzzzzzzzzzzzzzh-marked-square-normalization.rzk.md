# Recovering a normalized square from the constant-square comparison

The readback first extends the comparison from the source constant
square by covariance. The marked normalization calculation then uses
the exact two leg paths, including the representable transport unit,
before applying reflection of the full dependent completion. The
constant-square comparison itself remains an input.

```rzk
#lang rzk-1

#section reflection-at-constant

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable x : A

#def constant-directed-square-readback uses (A seg-A x)
  : comp-eq-square-is-segal A seg-A (directed-square-constant-at-source A x) = refl
  :=
    let h := id-hom A x in
    let c := comp-is-segal A seg-A x x x h h in
    right-inverse-concat (hom A x x) c h (id-comp-is-segal A seg-A x x h)

#def duplicate-composite-image-is-reflexive uses (A seg-A x)
  ( O : A → A)
  : let h := id-hom A x in
    ap-hom-square-path A A seg-A seg-A O x x x x h h h h refl = refl
  :=
    let h := id-hom A x in
    let c := comp-is-segal A seg-A x x x h h in
    let t := O x in
    let W := hom A t t in
    let a := comp-is-segal A seg-A t t t (id-hom A t) (id-hom A t) in
    let b := ap-hom A A O x x c in
    let e := ap-hom-pullback-cone-composition A A seg-A seg-A O x x x h h in
    let k := rev W a b e in
    let l := concat W b b a refl k in
    concat (a = a) (concat W a b a e l) (concat W a b a e k) refl
      (concat-eq-right W a b a e l k (left-unit-concat W b a k))
      (right-inverse-concat W a b e)

#def constant-test-by-reflexive-commutation uses (funext extext A seg-A z zero-z fibers x)
  : let h := id-hom A x in
    let data := forward-recovered-square-data funext extext A seg-A z zero-z fibers x x x x h h h h refl in
    (first (second (second data)) = refl) →
    forward-recovered-square-comparison-family funext extext A seg-A z zero-z fibers x
      (directed-square-constant-at-source A x)
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let h := id-hom A x in
    let c := comp-is-segal A seg-A x x x h h in
    let w := comp-is-segal A seg-A t t t (id-hom A t) (id-hom A t) in
    let D := \ (p : c = c) →
      forward-recovered-square-data funext extext A seg-A z zero-z fibers x x x x h h h h p in
    let Goal := \ (p : c = c) →
      first (second (second (D p))) = second (second (second (D p))) in
    let Q := comp-eq-square-is-segal A seg-A (directed-square-constant-at-source A x) in
    let path := duplicate-composite-image-is-reflexive O in
    let P := w = w in
    let q := second (second (second (D refl))) in
    \ input →
      transport (c = c) Goal refl Q (rev (c = c) Q refl constant-directed-square-readback)
        (concat P (first (second (second (D refl)))) refl q input (rev P q refl path))

#end reflection-at-constant
```
```rzk

#def projection-of-path-between-lifts
  ( S D K : U)
  ( lift : S → D)
  ( π : D → K)
  ( c : is-contr D)
  ( a b : S)
  ( w : a = b)
  ( v : lift a = lift b)
  : ap D K (lift a) (lift b) π v = ap S K a b (\ t → π (lift t)) w
  :=
    let w' := ap S D a b lift w in
    let P := π (lift a) = π (lift b) in
    let path := ap D K (lift a) (lift b) π in
    concat P (path v) (path w') (ap S K a b (\ t → π (lift t)) w)
      (ap (lift a = lift b) P v w' path
        (all-paths-equal-is-prop D (is-prop-is-contr D c) (lift a) (lift b) v w'))
      (rev P (ap S K a b (\ t → π (lift t)) w) (path w') (ap-comp S D K a b lift π w))

#section unit-calculation

#variable A : U
#variable seg-A : is-segal A
#variables t x : A
#variable f : hom A t x

#def representable-unit-lift uses (A seg-A t x f)
  : (Σ (h : hom A t x) , hom2 A t x x f (id-hom A x) h) →
    dhom-from-representable A t x x (id-hom A x) f
  := first (first (second (is-segal-representable-dhom-from-hom2 A seg-A t x x (id-hom A x) f)))

#def representable-covariant-unit-is-comp-id uses (A seg-A t x f)
  : id-arr-covariant-transport A x (hom A t)
      (is-covariant-representable-is-segal A seg-A t) f =
    comp-id-is-segal A seg-A t x f
  :=
    let K := hom A t x in
    let I := id-hom A x in
    let S := Σ (h : K) , hom2 A t x x f I h in
    let D := dhom-from-representable A t x x I f in
    let lift := representable-unit-lift in
    let π := \ (d : D) → first d in
    let s := seg-A t x x f I in
    let d := is-covariant-representable-is-segal A seg-A t x x I f in
    let u : S := (f , comp-id-witness A t x f) in
    let a := first s in
    let w := second s u in
    let v := second d (f , id-dhom A x (hom A t) f) in
    projection-of-path-between-lifts S D K lift π d a u w v

#end unit-calculation

#section square-normalization

#variable A : U
#variable seg-A : is-segal A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def normalize-square-at-target uses (A seg-A x y w f g)
  ( a b : A)
  ( e : a = b)
  ( r : hom A y a)
  ( s : hom A w a)
  ( d : span-cocone-data A seg-A x y w f g b)
  ( l : transport A (hom A y) a b e r = first (second d))
  ( k : transport A (hom A w) a b e s = first d)
  : comp-is-segal A seg-A x y a f r = comp-is-segal A seg-A x w a g s
  := first (span-cocone-with-prescribed-transported-legs A seg-A x y w f g a b e r s d l k)

#def normalize-square-at-reflexivity uses (A seg-A x y w f g)
  ( a : A)
  ( u : hom A y a)
  ( v : hom A w a)
  ( p : comp-is-segal A seg-A x y a f u = comp-is-segal A seg-A x w a g v)
  : let R := hom A y a in
    let S := hom A w a in
    let W := hom A x a in
    let F := comp-is-segal A seg-A x y a f in
    let G := comp-is-segal A seg-A x w a g in
    (r : R) → (s : S) → (l : u = r) → (k : v = s) → (q : F r = G s) →
    (concat W (F u) (G v) (G s) p (ap S W v s G k) =
     concat W (F u) (F r) (G s) (ap R W u r F l) q) →
    normalize-square-at-target a a refl r s (v , (u , p)) (rev R u r l) (rev S v s k) = q
  :=
    let R := hom A y a in
    let S := hom A w a in
    let W := hom A x a in
    let F := comp-is-segal A seg-A x y a f in
    let G := comp-is-segal A seg-A x w a g in
    let Goal := \ (r : R) (s : S) (l : u = r) (k : v = s) →
      (q : F r = G s) →
      (concat W (F u) (G v) (G s) p (ap S W v s G k) =
       concat W (F u) (F r) (G s) (ap R W u r F l) q) →
      normalize-square-at-target a a refl r s (v , (u , p)) (rev R u r l) (rev S v s k) = q in
    let base : Goal u v refl refl := \ q h →
      concat (F u = G v) p (concat W (F u) (F u) (G v) refl q) q h
        (left-unit-concat W (F u) (G v) q) in
    \ r s l k →
      ind-path R u (\ r' l' → (s' : S) → (k' : v = s') → Goal r' s' l' k')
        (\ s' k' → ind-path S v (\ s'' k'' → Goal u s'' refl k'') base s' k') r l s k

#end square-normalization

#section square-target-calibration

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w
#variable v : A
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s

#def normalize-postcomposed-identity uses (extext A seg-A x y w f g v r s p)
  : let d := postcompose-span-cocone-with-arrow extext A seg-A x y w f g v v (id-hom A v)
      (s , (r , p)) in
    let l := id-arr-covariant-transport A v (hom A y)
      (is-covariant-representable-is-segal A seg-A y) r in
    let k := id-arr-covariant-transport A v (hom A w)
      (is-covariant-representable-is-segal A seg-A w) s in
    normalize-square-at-target A seg-A x y w f g v v refl r s d
      (rev (hom A y v) (first (second d)) r l)
      (rev (hom A w v) (first d) s k) = p
  :=
    let R := hom A y v in
    let S := hom A w v in
    let H := hom A x v in
    let F := comp-is-segal A seg-A x y v f in
    let G := comp-is-segal A seg-A x w v g in
    let post := postcomp-is-segal A seg-A v v (id-hom A v) x in
    let terminal-units := comp-id-is-segal A seg-A x v in
    let r-id := comp-is-segal A seg-A y v v r (id-hom A v) in
    let s-id := comp-is-segal A seg-A w v v s (id-hom A v) in
    let r-path := comp-id-is-segal A seg-A y v r in
    let s-path := comp-id-is-segal A seg-A w v s in
    let c0 := F r in
    let d0 := G s in
    let a := associative-is-segal extext A seg-A x y v v f r (id-hom A v) in
    let b := associative-is-segal extext A seg-A x w v v g s (id-hom A v) in
    let moved := ap H H c0 d0 post p in
    let raw := triple-concat H (F r-id) (post c0) (post d0) (G s-id)
      (rev H (post c0) (F r-id) a) moved b in
    let commute := concat ((post c0) = d0)
      (concat H (post c0) (post d0) d0 moved (terminal-units d0))
      (concat H (post c0) c0 d0 (terminal-units c0) (ap H H c0 d0 (identity H) p))
      (concat H (post c0) c0 d0 (terminal-units c0) p)
      (nat-htpy H H post (identity H) terminal-units c0 d0 p)
      (concat-eq-right H (post c0) c0 d0 (terminal-units c0) (ap H H c0 d0 (identity H) p) p (ap-id H c0 d0 p)) in
    let d := postcompose-span-cocone-with-arrow extext A seg-A x y w f g v v (id-hom A v)
      (s , (r , p)) in
    let P := c0 = d0 in
    let N := \ (l : r-id = r) (k : s-id = s) →
      normalize-square-at-target A seg-A x y w f g v v refl r s d
        (rev R r-id r l) (rev S s-id s k) in
    let l := id-arr-covariant-transport A v (hom A y)
      (is-covariant-representable-is-segal A seg-A y) r in
    let k := id-arr-covariant-transport A v (hom A w)
      (is-covariant-representable-is-segal A seg-A w) s in
    triple-concat P (N l k) (N r-path k) (N r-path s-path) p
      (ap (r-id = r) P l r-path (\ mark → N mark k)
        (representable-covariant-unit-is-comp-id A seg-A y v r))
      (ap (s-id = s) P k s-path (N r-path)
        (representable-covariant-unit-is-comp-id A seg-A w v s))
      (normalize-square-at-reflexivity A seg-A x y w f g v r-id s-id raw r s r-path s-path p
      (postcomposed-square-path-with-coordinate-units H (post c0) (F r-id) (post d0) (G s-id) c0 d0
        a b moved (ap R H r-id r F r-path) (ap S H s-id s G s-path) p (terminal-units c0) (terminal-units d0)
        (segal-associator-right-identity-coherence extext A seg-A x y v f r)
        (segal-associator-right-identity-coherence extext A seg-A x w v g s) commute))


#def target-mark-of-path-and-isomorphism uses (A seg-A v)
  ( t : A)
  ( h : hom A t v)
  ( u : A)
  ( e : v = u)
  ( j : Iso A seg-A v u)
  ( k : iso-eq A seg-A v u e = j)
  : transport A (hom A t) v u e h = comp-is-segal A seg-A t v u h (first j)
  :=
    let C := hom A t in
    let L := \ (i : Iso A seg-A v u) → comp-is-segal A seg-A t v u h (first i) in
    let d := iso-eq A seg-A v u e in
    let a := transport A C v u e h in
    concat (C u) a (L d) (L j)
      (rev (C u) (L d) a (compute-covariant-transport-of-hom-family-iso-eq-is-segal
        A seg-A C (is-covariant-representable-is-segal A seg-A t) v u e h))
      (ap (Iso A seg-A v u) (C u) d j L k)

#def normalize-postcomposed-isomorphism uses (extext A seg-A x y w f g v r s p)
  ( u : A)
  ( e : v = u)
  ( j : Iso A seg-A v u)
  ( k : iso-eq A seg-A v u e = j)
  : let d := postcompose-span-cocone-with-arrow extext A seg-A x y w f g v u (first j)
      (s , (r , p)) in
    normalize-square-at-target A seg-A x y w f g v u e r s d
      (target-mark-of-path-and-isomorphism y r u e j k)
      (target-mark-of-path-and-isomorphism w s u e j k) = p
  :=
    let Goal := \ (b : A) (a : v = b) (i : Iso A seg-A v b) (c : iso-eq A seg-A v b a = i) →
      let d := postcompose-span-cocone-with-arrow extext A seg-A x y w f g v b (first i)
        (s , (r , p)) in
      normalize-square-at-target A seg-A x y w f g v b a r s d
        (target-mark-of-path-and-isomorphism y r b a i c)
        (target-mark-of-path-and-isomorphism w s b a i c) = p in
    let base := ind-path A v (\ b a → Goal b a (iso-eq A seg-A v b a) refl)
      normalize-postcomposed-identity u e in
    ind-path (Iso A seg-A v u) (iso-eq A seg-A v u e) (Goal u e) base j k


#def normalize-postcomposed-square-with-marks uses (extext A seg-A x y w f g v r s p)
  ( u : A)
  ( e : v = u)
  ( j : Iso A seg-A v u)
  ( k : iso-eq A seg-A v u e = j)
  : let R := hom A y u in
    let S := hom A w u in
    let W := hom A x u in
    let F := comp-is-segal A seg-A x y u f in
    let G := comp-is-segal A seg-A x w u g in
    let d := postcompose-span-cocone-with-arrow extext A seg-A x y w f g v u (first j)
      (s , (r , p)) in
    let (b , (a , h)) := d in
    let L := target-mark-of-path-and-isomorphism y r u e j k in
    let K := target-mark-of-path-and-isomorphism w s u e j k in
    let N := normalize-square-at-target A seg-A x y w f g v u e r s in
    let rr := transport A (hom A y) v u e r in
    let ss := transport A (hom A w) v u e s in
    (i : R) → (o : S) → (l : a = i) → (m : b = o) →
      (q : F i = G o) →
      (change-cone-path-endpoints W (F a) (G b) (F i) (G o) h
        (ap R W a i F l) (ap S W b o G m) = q) →
      N (o , (i , q)) (concat R rr a i L l) (concat S ss b o K m) = p
  :=
    let R := hom A y u in
    let S := hom A w u in
    let W := hom A x u in
    let F := comp-is-segal A seg-A x y u f in
    let G := comp-is-segal A seg-A x w u g in
    let d := postcompose-span-cocone-with-arrow extext A seg-A x y w f g v u (first j)
      (s , (r , p)) in
    let (b , (a , h)) := d in
    let L := target-mark-of-path-and-isomorphism y r u e j k in
    let K := target-mark-of-path-and-isomorphism w s u e j k in
    let N := normalize-square-at-target A seg-A x y w f g v u e r s in
    let rr := transport A (hom A y) v u e r in
    let ss := transport A (hom A w) v u e s in
    let Goal := \ (i : R) (o : S) (l : a = i) (m : b = o) →
      (q : F i = G o) →
      (change-cone-path-endpoints W (F a) (G b) (F i) (G o) h
        (ap R W a i F l) (ap S W b o G m) = q) →
      N (o , (i , q)) (concat R rr a i L l) (concat S ss b o K m) = p in
    let P := comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s in
    let Q := F a = G b in
    let read := \ (q : Q) → N (b , (a , q)) L K in
    let base : Goal a b refl refl := \ q eq →
      let start := concat W (F a) (F a) (G b) refl h in
      let adjust := concat Q q start h (rev Q start q eq) (left-unit-concat W (F a) (G b) h) in
      concat P (read q) (read h) p (ap Q P q h read adjust)
        (normalize-postcomposed-isomorphism u e j k) in
    \ i o l m →
      ind-path R a (\ i' l' → (o' : S) → (m' : b = o') → Goal i' o' l' m')
        (\ o' m' → ind-path S b (\ o'' m'' → Goal a o'' refl m'') base o' m') i l o m

#end square-target-calibration

#def readback-square-predicate
  ( A : U)
  ( seg-A : is-segal A)
  ( x : A)
  ( P : (y w v : A) → (f : hom A x y) → (g : hom A x w) →
    (r : hom A y v) → (s : hom A w v) →
    (comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s) → U)
  ( all : (q : directed-square-with-fixed-source A x) →
    P (q (0₂ , 1₂)) (q (1₂ , 0₂)) (q (1₂ , 1₂))
      (\ k → q (0₂ , k)) (\ k → q (k , 0₂)) (\ k → q (k , 1₂)) (\ k → q (1₂ , k))
      (comp-eq-square-is-segal A seg-A q))
  ( y w v : A)
  ( f : hom A x y)
  ( g : hom A x w)
  ( r : hom A y v)
  ( s : hom A w v)
  ( p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s)
  : P y w v f g r s p
  :=
    let Q := comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s in
    let D := actual-square-from-composite-path A seg-A x y w v f g r s p in
    transport Q (P y w v f g r s) (comp-eq-square-is-segal A seg-A D) p
      (read-actual-square-from-composite-path A seg-A x y w v f g r s p) (all D)

#section compare-directed-readback

#variable funext : FunExt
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
#variable p : comp-is-segal A seg-A x y v f r =
  comp-is-segal A seg-A x w v g s

#def forward-recovered-square-readback uses (funext extext A seg-A z zero-z fibers x y w v f g r s p)
  ( at-constant : forward-recovered-square-comparison-family funext extext A seg-A
      z zero-z fibers x (directed-square-constant-at-source A x))
  : let (_ , (_ , (recovered , original))) :=
      forward-recovered-square-data funext extext A seg-A z zero-z fibers x y w v f g r s p in
    recovered = original
  :=
    let P := \ (a b c : A) (u : hom A x a) (v' : hom A x b) (j : hom A a c) (k : hom A b c)
      (h : comp-is-segal A seg-A x a c u j = comp-is-segal A seg-A x b c v' k) →
      let (_ , (_ , (recovered , original))) :=
        forward-recovered-square-data funext extext A seg-A z zero-z fibers x a b c u v' j k h in
      recovered = original in
    readback-square-predicate A seg-A x P
      (forward-recovered-square-comparison-from-constant funext extext A seg-A z zero-z fibers x at-constant)
      y w v f g r s p

#end compare-directed-readback

#section reflect-after-marked-comparison

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A (first rezk-A) z zero-z
#variable loop-equiv : is-equiv A A
  (\ (u : A) → first (chosen-loop-square-from-fibers extext A (first rezk-A) z zero-z fibers u))
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A (first rezk-A) x y v f r =
  comp-is-segal A (first rezk-A) x w v g s
#variable universal : has-pullback-hom-mapping-property extext A (first rezk-A) x y w v f g r s p

#def normalized-square-equality-from-constant uses (funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  ( at-constant : forward-recovered-square-comparison-family funext extext A (first rezk-A)
      z zero-z fibers x (directed-square-constant-at-source A x))
  : let seg-A := first rezk-A in
    let chosen := actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext in
    let norm := normalized-supplied-looped-pullback-cocone
      extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal in
    first norm = first chosen
  :=
    let seg-A := first rezk-A in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let dy := first-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let dw := second-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let F := ap-hom A A O x y f in
    let G := ap-hom A A O x w g in
    let R := ap-hom A A O y v r in
    let S := ap-hom A A O w v s in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let j := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let e := eq-iso-is-rezk A rezk-A a (O v) j in
    let k := compute-iso-eq-eq-iso-is-rezk A rezk-A a (O v) j in
    let (l , m) := forward-looped-recovery-on-legs extext A seg-A z zero-z fibers x y w v f g r s p in
    let equality := forward-recovered-square-readback
      funext extext A seg-A z zero-z fibers x y w v f g r s p at-constant in
    normalize-postcomposed-square-with-marks extext A seg-A (O x) (O y) (O w) F G a dy dw q
      (O v) e j k R S l m (ap-hom-square-path A A seg-A seg-A O x y w v f g r s p) equality

#def actual-completion-equality-from-constant uses (funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  ( at-constant : forward-recovered-square-comparison-family funext extext A (first rezk-A)
      z zero-z fibers x (directed-square-constant-at-source A x))
  : let seg-A := first rezk-A in
    let (v0 , (_ , (c0 , (_ , proof0)))) :=
      chosen-span-pullback-completion-from-loop-equivalence funext extext A seg-A z zero-z fibers loop-equiv x y w f g in
    (v0 , (c0 , proof0)) =_{actual-pullback-completion-type A seg-A extext x y w f g}
      (v , ((s , (r , p)) , universal))
  :=
    eq-actual-completions-from-normalized-looped-square-path
      funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal
      (normalized-square-equality-from-constant at-constant)

#end reflect-after-marked-comparison
```
