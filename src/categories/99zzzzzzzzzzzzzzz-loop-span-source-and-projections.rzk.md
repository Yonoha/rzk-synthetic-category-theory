# Projecting the decoded source loop on both actual span legs

The simultaneous boundary cone corresponding to an actual loop-span
test is recovered from its decoded source loop, with its two
projected loops and its commutation path. This is the comparison with
the original based pullback classifier in Cnossen, Definitions
1.3.13 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section loop-span-source-projections

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def encoded-source-loop-of-actual-span-test uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let zero := zero-morphism A seg-A z zero-z t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    (c : pullback-hom-cones A seg-A (O y) (O w) a dy dw t) →
    first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers x y w f g t) c =
      source-loop-to-simultaneous-boundary-cone D V W F G (zero x) (zero y) (zero w) af ag
        (first (equiv-actual-loop-span-test-cones-to-source-loop extext A seg-A z zero-z fibers x y w f g t) c)
  :=
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let zero := zero-morphism A seg-A z zero-z t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let S := simultaneous-loop-boundary-cones D V W F G (zero x) (zero y) (zero w) af ag in
    let L := zero x = zero x in
    let encode := source-loop-to-simultaneous-boundary-cone D V W F G (zero x) (zero y) (zero w) af ag in
    let E := equiv-simultaneous-loop-boundary-cones-to-loops D V W F G (zero x) (zero y) (zero w) af ag in
    let M := equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers x y w f g t in
    \ c →
      let image := first M c in
      let l := first E image in
      inv-ap-is-emb S L (first E) (is-emb-is-equiv S L (first E) (second E)) image (encode l)
        (rev L (first E (encode l)) l
          (simultaneous-boundary-cone-source-loop-roundtrip D V W F G (zero x) (zero y) (zero w) af ag l))

#def projections-of-encoded-source-loop-of-actual-span-test
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let zero := zero-morphism A seg-A z zero-z t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let encode := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t in
    (c : pullback-hom-cones A seg-A (O y) (O w) a dy dw t) →
    let l := first (equiv-actual-loop-span-test-cones-to-source-loop extext A seg-A z zero-z fibers x y w f g t) c in
    product
      (first (encode y) (first (second c)) =
        conjugate-loop-along-path V (zero y) (F (zero x)) (rev V (F (zero x)) (zero y) af)
          (ap D V (zero x) (zero x) F l))
      (first (encode w) (first c) =
        conjugate-loop-along-path W (zero w) (G (zero x)) (rev W (G (zero x)) (zero w) ag)
          (ap D W (zero x) (zero x) G l))
  :=
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let zero := zero-morphism A seg-A z zero-z t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let S := simultaneous-loop-boundary-cones D V W F G (zero x) (zero y) (zero w) af ag in
    let encode := source-loop-to-simultaneous-boundary-cone D V W F G (zero x) (zero y) (zero w) af ag in
    let E := equiv-simultaneous-loop-boundary-cones-to-loops D V W F G (zero x) (zero y) (zero w) af ag in
    let M := equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers x y w f g t in
    \ c →
      let image := first M c in
      let coded := encode (first E image) in
      let computes := encoded-source-loop-of-actual-span-test t c in
      (ap S (zero y = zero y) image coded (\ k → first (second k)) computes ,
        ap S (zero w = zero w) image coded (\ k → first k) computes)

#end loop-span-source-projections

#section mixed-fiber-source-transport

#variables X Y Z : U
#variable F : X → Y
#variable G : X → Z
#variable y : Y
#variable z : Z

#def mixed-transport-start uses (X Y Z F G y z)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : simultaneous-pointed-fiber X Y Z F G y z
  := (x , (transport X (\ d → F d = y) x' x (rev X x x' e) a , b))

#def mixed-transport-finish uses (X Y Z F G y z)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : simultaneous-pointed-fiber X Y Z F G y z
  := (x' , (a , transport X (\ d → G d = z) x x' e b))

#def mixed-transport-source-path uses (X Y Z F G y z)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : mixed-transport-start x x' e a b = mixed-transport-finish x x' e a b
  :=
    ind-path X x
      (\ x'' e' → (a' : F x'' = y) →
        mixed-transport-start x x'' e' a' b = mixed-transport-finish x x'' e' a' b)
      (\ _ → refl) x' e a

#def projection-of-mixed-transport-source-path uses (X Y Z F G y z)
  ( x x' : X)
  ( e : x = x')
  ( a : F x' = y)
  ( b : G x = z)
  : let M := simultaneous-pointed-fiber X Y Z F G y z in
    ap M X (mixed-transport-start x x' e a b) (mixed-transport-finish x x' e a b)
      (\ m → first m) (mixed-transport-source-path x x' e a b) = e
  :=
    let M := simultaneous-pointed-fiber X Y Z F G y z in
    ind-path X x
      (\ x'' e' → (a' : F x'' = y) →
        ap M X (mixed-transport-start x x'' e' a' b) (mixed-transport-finish x x'' e' a' b)
          (\ m → first m) (mixed-transport-source-path x x'' e' a' b) = e')
      (\ _ → refl) x' e a

#end mixed-fiber-source-transport

#section marked-source-slide-reflection

#variables X Y Z : U
#variable F : X → Y
#variable G : X → Z
#variable x : X
#variable y : Y
#variable z : Z
#variable a : F x = y
#variable b : G x = z

#def encoded-source-loop-is-mixed-transport-slide uses (X Y Z F G x y z a b)
  ( e : x = x)
  : let M := simultaneous-pointed-fiber X Y Z F G y z in
    let P := simultaneous-loop-boundary-cones X Y Z F G x y z a b in
    let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let r := first K in
    let l := first (second K) in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b l in
    let finish := second-simultaneous-loop-boundary X Y Z F G x y z a b r in
    let source := mixed-transport-start X Y Z F G y z x x e a b in
    let target := mixed-transport-finish X Y Z F G y z x x e a b in
    (left : first (second start) = first (second source)) →
    (right : second (second target) = second (second finish)) →
    let f : (F x = y) → M := \ (r' : F x = y) → (x , (r' , b)) in
    let g : (G x = z) → M := \ (s' : G x = z) → (x , (a , s')) in
    let l' := ap (F x = y) M (first (second start)) (first (second source)) f left in
    let r' := ap (G x = z) M (second (second target)) (second (second finish)) g right in
    K =_{P} (r , (l , triple-concat M start source target finish l'
      (mixed-transport-source-path X Y Z F G y z x x e a b) r'))
  :=
    let M := simultaneous-pointed-fiber X Y Z F G y z in
    let P := simultaneous-loop-boundary-cones X Y Z F G x y z a b in
    let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let r := first K in
    let l := first (second K) in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b l in
    let finish := second-simultaneous-loop-boundary X Y Z F G x y z a b r in
    let source := mixed-transport-start X Y Z F G y z x x e a b in
    let target := mixed-transport-finish X Y Z F G y z x x e a b in
    let f : (F x = y) → M := \ (r' : F x = y) → (x , (r' , b)) in
    let g : (G x = z) → M := \ (s' : G x = z) → (x , (a , s')) in
    let proj := \ (m : M) → first m in
    let E := equiv-simultaneous-loop-boundary-cones-to-loops X Y Z F G x y z a b in
    let L := x = x in
    let mid := mixed-transport-source-path X Y Z F G y z x x e a b in
    \ left right →
      let l0 := first (second start) in
      let l1 := first (second source) in
      let r0 := second (second target) in
      let r1 := second (second finish) in
      let l' := ap (F x = y) M l0 l1 f left in
      let r' := ap (G x = z) M r0 r1 g right in
      let whole := triple-concat M start source target finish l' mid r' in
      let candidate : P := (r , (l , whole)) in
      let p0 := ap M X start source proj l' in
      let p1 := ap M X source target proj mid in
      let p2 := ap M X target finish proj r' in
      let u0 := concat L p0 (ap (F x = y) X l0 l1 (\ _ → x) left) refl
        (rev-ap-comp (F x = y) M X l0 l1 f proj left)
        (ap-constant-path (F x = y) X l0 l1 x left) in
      let u1 := projection-of-mixed-transport-source-path X Y Z F G y z x x e a b in
      let u2 := concat L p2 (ap (G x = z) X r0 r1 (\ _ → x) right) refl
        (rev-ap-comp (G x = z) M X r0 r1 g proj right)
        (ap-constant-path (G x = z) X r0 r1 x right) in
      let word := \ (p : L) (q : L) (tail : L) → triple-concat X x x x x p q tail in
      let projection := quintuple-concat L (first E candidate) (ap M X start finish proj whole)
        (word p0 p1 p2) (word refl p1 p2) (word refl e p2) (word refl e refl)
          (simultaneous-boundary-cone-decoder-is-source-projection X Y Z F G x y z a b candidate)
          (ap-triple-concat M X start source target finish proj l' mid r')
          (ap L L p0 refl (\ p → word p p1 p2) u0)
          (ap L L p1 e (\ p → word refl p p2) u1)
          (ap L L p2 refl (word refl e) u2) in
      let dec := concat L (first E candidate) (word refl e refl) e projection
        (left-unit-concat X x x e) in
      inv-ap-is-emb P L (first E) (is-emb-is-equiv P L (first E) (second E)) K candidate
        (concat L (first E K) e (first E candidate)
          (simultaneous-boundary-cone-source-loop-roundtrip X Y Z F G x y z a b e)
          (rev L (first E candidate) e dec))

#end marked-source-slide-reflection

#def path-to-inverse-transport-of-supplied-target
  ( X : U)
  ( A : X → U)
  ( x y : X)
  ( p : x = y)
  ( a : A x)
  ( b : A y)
  ( h : transport X A x y p a = b)
  : a = transport X A y x (rev X x y p) b
  :=
    ind-path X x
      (\ y' p' → (b' : A y') →
        (transport X A x y' p' a = b') → a = transport X A y' x (rev X x y' p') b')
      (\ b' h' → h') y p b h

#section actual-source-slide-marks

#variables X Y Z : U
#variable F : X → Y
#variable G : X → Z
#variable x : X
#variable y : Y
#variable z : Z
#variable a : F x = y
#variable b : G x = z

#def canonical-left-sliding-mark uses (X Y Z F G x y z a b)
  ( e : x = x)
  : let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b (first (second K)) in
    let source := mixed-transport-start X Y Z F G y z x x e a b in
    first (second start) = first (second source)
  :=
    let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b (first (second K)) in
    path-to-inverse-transport-of-supplied-target X (\ d → F d = y) x x e (first (second start)) a
      (first (simultaneous-source-loop-coordinate-data X Y Z F G x y z a b e))

#def canonical-right-sliding-mark uses (X Y Z F G x y z a b)
  ( e : x = x)
  : let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let finish := second-simultaneous-loop-boundary X Y Z F G x y z a b (first K) in
    let target := mixed-transport-finish X Y Z F G y z x x e a b in
    second (second target) = second (second finish)
  :=
    second (simultaneous-source-loop-coordinate-data X Y Z F G x y z a b e)

#def actual-encoded-source-slide uses (X Y Z F G x y z a b)
  ( e : x = x)
  : let M := simultaneous-pointed-fiber X Y Z F G y z in
    let P := simultaneous-loop-boundary-cones X Y Z F G x y z a b in
    let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let r := first K in
    let l := first (second K) in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b l in
    let finish := second-simultaneous-loop-boundary X Y Z F G x y z a b r in
    let source := mixed-transport-start X Y Z F G y z x x e a b in
    let target := mixed-transport-finish X Y Z F G y z x x e a b in
    let f : (F x = y) → M := \ (r' : F x = y) → (x , (r' , b)) in
    let g : (G x = z) → M := \ (s' : G x = z) → (x , (a , s')) in
    let l' := ap (F x = y) M (first (second start)) (first (second source)) f (canonical-left-sliding-mark e) in
    let r' := ap (G x = z) M (second (second target)) (second (second finish)) g (canonical-right-sliding-mark e) in
    K =_{P} (r , (l , triple-concat M start source target finish l'
      (mixed-transport-source-path X Y Z F G y z x x e a b) r'))
  :=
    encoded-source-loop-is-mixed-transport-slide X Y Z F G x y z a b e
      (canonical-left-sliding-mark e) (canonical-right-sliding-mark e)

#end actual-source-slide-marks

#section fixed-marking-path-through-mixed-slide

#variables X Y Z : U
#variable F : X → Y
#variable G : X → Z
#variable a : Y
#variable b : Z
#variable x : X
#variable u : F x = a
#variable v : G x = b

#def fixed-marking-mixed-path-equivalence uses (X Y Z F G a b x u v)
  ( y : X)
  ( u' : F y = a)
  ( v' : G y = b)
  : Equiv
      ((x , (u , v)) =_{simultaneous-pointed-fiber X Y Z F G a b} (y , (u' , v')))
      (Σ (e : x = y) ,
        product (transport X (\ j → F j = a) x y e u = u') (transport X (\ j → G j = b) x y e v = v'))
  :=
    let E := \ (j : X) → F j = a in
    let G' := \ (j : X) → G j = b in
    let P := \ (j : X) → product (E j) (G' j) in
    let T := simultaneous-pointed-fiber X Y Z F G a b in
    let path := \ (e : x = y) → transport X P x y e (u , v) = (u' , v') in
    let marks := \ (e : x = y) → product (transport X E x y e u = u') (transport X G' x y e v = v') in
    equiv-comp ((x , (u , v)) =_{T} (y , (u' , v')))
      (Σ (e : x = y) , path e) (Σ (e : x = y) , marks e)
      (extensionality-Σ X P (x , (u , v)) (y , (u' , v')))
      (total-equiv-family-of-equiv (x = y) path marks
        (\ e → equiv-transport-component-paths-of-product X E G' x y e u v u' v'))

#def actual-path-through-mixed-slide-with-fixed-markings uses (X Y Z F G a b x u v)
  ( y : X)
  ( e : x = y)
  ( u' : F y = a)
  ( v' : G y = b)
  ( l : transport X (\ j → F j = a) x y e u = u')
  ( r : transport X (\ j → G j = b) x y e v = v')
  : let P := simultaneous-pointed-fiber X Y Z F G a b in
    let c : P := (x , (u , v)) in
    let d : P := (y , (u' , v')) in
    let mid-c := mixed-transport-start X Y Z F G a b x y e u' v in
    let mid-d := mixed-transport-finish X Y Z F G a b x y e u' v in
    let E := fixed-marking-mixed-path-equivalence y u' v' in
    let R := Σ (e' : x = y) ,
      product (transport X (\ j → F j = a) x y e' u = u') (transport X (\ j → G j = b) x y e' v = v') in
    let l' := path-to-inverse-transport-of-supplied-target X (\ j → F j = a) x y e u u' l in
    first (inv-equiv (c = d) R E) (e , (l , r)) =
    triple-concat P c mid-c mid-d d
      (ap (F x = a) P u (first (second mid-c)) (\ h → (x , (h , v))) l')
      (mixed-transport-source-path X Y Z F G a b x y e u' v)
      (ap (G y = b) P (second (second mid-d)) v' (\ h → (y , (u' , h))) r)
  :=
    let P := simultaneous-pointed-fiber X Y Z F G a b in
    let c : P := (x , (u , v)) in
    let Goal := \ (y' : X) (e' : x = y') (u1 : F y' = a) (v1 : G y' = b)
        (l1 : transport X (\ j → F j = a) x y' e' u = u1)
        (r1 : transport X (\ j → G j = b) x y' e' v = v1) →
      let d : P := (y' , (u1 , v1)) in
      let mid-c := mixed-transport-start X Y Z F G a b x y' e' u1 v in
      let mid-d := mixed-transport-finish X Y Z F G a b x y' e' u1 v in
      let E := fixed-marking-mixed-path-equivalence y' u1 v1 in
      let R := Σ (e'' : x = y') ,
        product (transport X (\ j → F j = a) x y' e'' u = u1) (transport X (\ j → G j = b) x y' e'' v = v1) in
      let l2 := path-to-inverse-transport-of-supplied-target X (\ j → F j = a) x y' e' u u1 l1 in
      first (inv-equiv (c = d) R E) (e' , (l1 , r1)) =
      triple-concat P c mid-c mid-d d
        (ap (F x = a) P u (first (second mid-c)) (\ h → (x , (h , v))) l2)
        (mixed-transport-source-path X Y Z F G a b x y' e' u1 v)
        (ap (G y' = b) P (second (second mid-d)) v1 (\ h → (y' , (u1 , h))) r1) in
    let R := Σ (e' : x = x) ,
      product (transport X (\ j → F j = a) x x e' u = u) (transport X (\ j → G j = b) x x e' v = v) in
    let E := fixed-marking-mixed-path-equivalence x u v in
    let at-refl : Goal x refl u v refl refl := inv-equiv-cancel (c = c) R E refl in
    ind-path X x
      (\ y' e' → (u1 : F y' = a) → (v1 : G y' = b) →
        (l1 : transport X (\ j → F j = a) x y' e' u = u1) →
        (r1 : transport X (\ j → G j = b) x y' e' v = v1) → Goal y' e' u1 v1 l1 r1)
      (\ u1 v1 l1 r1 → ind-path (F x = a) u
        (\ u2 l2 → (v2 : G x = b) → (r2 : v = v2) → Goal x refl u2 v2 l2 r2)
        (\ v2 r2 → ind-path (G x = b) v (\ v3 r3 → Goal x refl u v3 refl r3) at-refl v2 r2)
        u1 l1 v1 r1) y e u' v' l r

#end fixed-marking-path-through-mixed-slide

#section exact-chosen-source-slide

#variables X Y Z : U
#variable F : X → Y
#variable G : X → Z
#variable x : X
#variable y : Y
#variable z : Z
#variable a : F x = y
#variable b : G x = z

#def component-path-of-actual-encoded-source-slide uses (X Y Z F G x y z a b)
  ( e : x = x)
  : let M := simultaneous-pointed-fiber X Y Z F G y z in
    let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let r := first K in
    let l := first (second K) in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b l in
    let finish := second-simultaneous-loop-boundary X Y Z F G x y z a b r in
    let source := mixed-transport-start X Y Z F G y z x x e a b in
    let target := mixed-transport-finish X Y Z F G y z x x e a b in
    let f : (F x = y) → M := \ (mark : F x = y) → (x , (mark , b)) in
    let g : (G x = z) → M := \ (mark : G x = z) → (x , (a , mark)) in
    second (second K) =
      triple-concat M start source target finish
        (ap (F x = y) M (first (second start)) (first (second source)) f
          (canonical-left-sliding-mark X Y Z F G x y z a b e))
        (mixed-transport-source-path X Y Z F G y z x x e a b)
        (ap (G x = z) M (second (second target)) (second (second finish)) g
          (canonical-right-sliding-mark X Y Z F G x y z a b e))
  :=
    let K := source-loop-to-simultaneous-boundary-cone X Y Z F G x y z a b e in
    let start := first-simultaneous-loop-boundary X Y Z F G x y z a b (first (second K)) in
    let finish := second-simultaneous-loop-boundary X Y Z F G x y z a b (first K) in
    let coords := simultaneous-source-loop-coordinate-data X Y Z F G x y z a b e in
    actual-path-through-mixed-slide-with-fixed-markings X Y Z F G y z x
      (first (second start)) b x e a (second (second finish)) (first coords) (second coords)

#end exact-chosen-source-slide
```
