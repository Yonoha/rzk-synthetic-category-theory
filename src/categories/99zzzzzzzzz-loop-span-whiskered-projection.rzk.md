# Projecting the actual loop-span square through the mixed-fiber inclusion

The source-loop decoder projects the mapped commutation path into the
original source hom type. The middle of this projection is the given
commutation path postcomposed by the actual mixed-fiber inclusion,
with the two comparison paths to that inclusion at its endpoints.
The other two paths are the projected boundary comparisons. See
Cnossen, Definitions 1.3.13 and 4.1.5 and Theorem 4.2.2, and HoTT
Book, Lemma 2.4.3 and §§2.7 and 4.7.

```rzk
#lang rzk-1

#def project-concatenated-path-through-homotopic-function
  ( H M D : U)
  ( encode : H → M)
  ( project : M → D)
  ( whisker : H → D)
  ( agrees : (h : H) → project (encode h) = whisker h)
  ( a b : H)
  ( u v : M)
  ( l : u = encode a)
  ( p : a = b)
  ( r : encode b = v)
  : ap M D u v project
      (concat M u (encode b) v (concat M u (encode a) (encode b) l (ap H M a b encode p)) r) =
    triple-concat D (project u) (project (encode a)) (project (encode b)) (project v)
      (ap M D u (encode a) project l)
      (triple-concat D (project (encode a)) (whisker a) (whisker b) (project (encode b))
        (agrees a) (ap H D a b whisker p) (rev D (project (encode b)) (whisker b) (agrees b)))
      (ap M D (encode b) v project r)
  :=
    let phi := \ (h : H) → project (encode h) in
    let rev-agrees := \ (h : H) → rev D (phi h) (whisker h) (agrees h) in
    let ab := ap H M a b encode p in
    let m0 := concat M u (encode b) v (concat M u (encode a) (encode b) l ab) r in
    let m1 := triple-concat M u (encode a) (encode b) v l ab r in
    let a' := phi a in
    let b' := phi b in
    let L := ap M D u (encode a) project l in
    let R := ap M D (encode b) v project r in
    let mid := ap H D a b whisker p in
    let mid' := ap H D a b phi p in
    let mid'' := ap M D (encode a) (encode b) project ab in
    let normalized := triple-concat D a' (whisker a) (whisker b) b' (agrees a) mid (rev-agrees b) in
    let transported := triple-concat D a' (whisker a) (whisker b) b'
      (rev D (whisker a) a' (rev-agrees a)) mid (rev-agrees b) in
    let nat := concat (a' = b') normalized transported mid'
      (triple-concat-eq-first D a' (whisker a) (whisker b) b'
        (agrees a) (rev D (whisker a) a' (rev-agrees a)) mid (rev-agrees b)
        (rev (a' = whisker a) (rev D (whisker a) a' (rev-agrees a)) (agrees a)
          (rev-rev D a' (whisker a) (agrees a))))
      (triple-concat-nat-htpy H D whisker phi rev-agrees a b p) in
    let mid-eq := concat (a' = b') mid'' mid' normalized
      (rev-ap-comp H M D a b encode project p)
      (rev (a' = b') normalized mid' nat) in
    triple-concat (project u = project v)
      (ap M D u v project m0) (ap M D u v project m1)
      (triple-concat D (project u) a' b' (project v) L mid'' R)
      (triple-concat D (project u) a' b' (project v) L normalized R)
      (ap (u = v) (project u = project v) m0 m1 (ap M D u v project)
        (associative-concat M u (encode a) (encode b) v l ab r))
      (ap-triple-concat M D u (encode a) (encode b) v project l ab r)
      (triple-concat-eq-second D (project u) a' b' (project v) L mid'' normalized R mid-eq)

#section actual-loop-span-whiskered-projection

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w : A
#variable f : hom A x y
#variable g : hom A x w

#def actual-loop-span-source-path-through-mixed-inclusion
  uses (extext A seg-A z zero-z fibers x y w f g)
  ( t : A)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let (a , (j , _)) := fibers b w (comp-is-segal A seg-A b x w i g) in
    let (dy , first-test) := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let (dw , second-test) := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let Y := hom A t (O y) in
    let Z := hom A t (O w) in
    let H := hom A t a in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let py := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t y in
    let pw := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t w in
    let Mixed := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let E := equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t in
    let left := postcomp-is-segal A seg-A (O y) a dy t in
    let right := postcomp-is-segal A seg-A (O w) a dw t in
    let pure-left := first-simultaneous-loop-boundary D V W F G zx zy zw af ag in
    let pure-right := second-simultaneous-loop-boundary D V W F G zx zy zw af ag in
    let left-path := \ (h : Y) → rev Mixed (first E (left h)) (pure-left (first py h)) (first-test t h) in
    let right-path := second-test t in
    let proj := \ (m : Mixed) → first m in
    let whisker := postcomp-is-segal A seg-A a x (comp-is-segal A seg-A a b x j i) t in
    let agrees := equiv-hom-mixed-span-fiber-first-projection extext A seg-A z zero-z fibers x y w f g t in
    (u : Y) → (v : Z) → (p : left u = right v) →
      let a0 := left u in
      let b0 := right v in
      let u0 := pure-left (first py u) in
      let v0 := pure-right (first pw v) in
      first (equiv-actual-loop-span-test-cones-to-source-loop extext A seg-A z zero-z fibers x y w f g t)
        (v , (u , p)) =
      triple-concat D zx (proj (first E a0)) (proj (first E b0)) zx
        (ap Mixed D u0 (first E a0) proj (left-path u))
        (triple-concat D (proj (first E a0)) (whisker a0) (whisker b0) (proj (first E b0))
          (agrees a0) (ap H D a0 b0 whisker p) (rev D (proj (first E b0)) (whisker b0) (agrees b0)))
        (ap Mixed D (first E b0) v0 proj (right-path v))
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let (b , (i , _)) := fibers x y f in
    let (a , (j , _)) := fibers b w (comp-is-segal A seg-A b x w i g) in
    let (dy , first-test) := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let (dw , second-test) := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g in
    let Y := hom A t (O y) in
    let Z := hom A t (O w) in
    let H := hom A t a in
    let D := hom A t x in
    let V := hom A t y in
    let W := hom A t w in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let zw := zero-morphism A seg-A z zero-z t w in
    let F := postcomp-is-segal A seg-A x y f t in
    let G := postcomp-is-segal A seg-A x w g t in
    let af := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let ag := postcompose-zero-morphism extext A seg-A z zero-z t x w g in
    let py := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t y in
    let pw := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t w in
    let Mixed := simultaneous-zero-fiber-tests A seg-A z zero-z x y w f g t in
    let E := equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x y w f g t in
    let left := postcomp-is-segal A seg-A (O y) a dy t in
    let right := postcomp-is-segal A seg-A (O w) a dw t in
    let pure-left := first-simultaneous-loop-boundary D V W F G zx zy zw af ag in
    let pure-right := second-simultaneous-loop-boundary D V W F G zx zy zw af ag in
    let left-path := \ (h : Y) → rev Mixed (first E (left h)) (pure-left (first py h)) (first-test t h) in
    let right-path := second-test t in
    let proj := \ (m : Mixed) → first m in
    let whisker := postcomp-is-segal A seg-A a x (comp-is-segal A seg-A a b x j i) t in
    let agrees := equiv-hom-mixed-span-fiber-first-projection extext A seg-A z zero-z fibers x y w f g t in
    \ u v p →
      let a0 := left u in
      let b0 := right v in
      let u0 := pure-left (first py u) in
      let v0 := pure-right (first pw v) in
      project-concatenated-path-through-homotopic-function H Mixed D (first E) proj whisker agrees
        a0 b0 u0 v0 (left-path u) p (right-path v)

#end actual-loop-span-whiskered-projection
```
