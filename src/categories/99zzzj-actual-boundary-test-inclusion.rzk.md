# Actual boundary maps in the test fibers of the fiber inclusion

The actual fiber classifier lies over postcomposition by the actual
inclusion. The homotopy fiber of its first projection is the path
type given by the chosen zero in the source. Canonical zero absorption
then identifies that path type with loops at the target zero. The
resulting test equivalence uses the actual realized boundary on its
first projection. See Cnossen, Definitions 1.3.13, 4.1.5 and 4.1.6
and Theorem 4.2.2, and HoTT Book §2.7.

```rzk
#lang rzk-1

#def equiv-family-to-first-projection-fiber
  ( A : U)
  ( P : A → U)
  ( a : A)
  : Equiv (P a) (fib (Σ (v : A) , P v) A (\ (v , _) → v) a)
  :=
    let E := fib (Σ (v : A) , P v) A (\ (v , _) → v) a in
    let encode : P a → E := \ (p : P a) → ((a , p) , refl) in
    let decode : E → P a := \ ((v , p) , q) → transport A P v a q p in
    let counit : (e : E) → encode (decode e) = e := \ ((v , p) , q) →
      ind-path-end A a (\ w r → (d : P w) →
        encode (transport A P w a r d)  =_{E} ((w , d) , r)) (\ _ → refl) v q p in
    (encode , is-equiv-has-inverse (P a) E encode (decode , ((\ _ → refl) , counit)))

#section actual-boundary-test-inclusion

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables k x z y : A
#variable zero-z : is-zero-object A z
#variable i : hom A k x
#variable f : hom A x y
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y
#variable universal : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable t : A

#def equiv-fiber-inclusion-at-test-to-first-projection
  uses (extext A seg-A k x z y zero-z i f null universal t)
  : let K := hom A t k in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let F := fib D W (postcomp-is-segal A seg-A x y f t) zy in
    Equiv (fib K D (postcomp-is-segal A seg-A k x i t) zx)
      (fib F D (\ (u , _) → u) zx)
  :=
    let K := hom A t k in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post-i := postcomp-is-segal A seg-A k x i t in
    let F := fib D W (postcomp-is-segal A seg-A x y f t) zy in
    let proj := \ ((u , _) : F) → u in
    let C := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    let agrees := first-equiv-hom-fiber-is-postcomposition extext A seg-A k x z y zero-z i f null universal t in
    let compared : Equiv-of-maps K D post-i F D proj :=
      (((first C , identity D) , agrees) , (second C , is-equiv-identity D)) in
    Equiv-of-fibers-Equiv-of-maps K D post-i F D proj compared zx

#def equiv-hom-chosen-loop-to-inclusion-test-fiber
  uses (extext A seg-A k x z y zero-z i f null universal fibers t)
  : let oy := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y) in
    Equiv (hom A t oy) (fib (hom A t k) (hom A t x) (postcomp-is-segal A seg-A k x i t)
      (zero-morphism A seg-A z zero-z t x))
  :=
    let (oy , (loop-null , loop-property)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let K := hom A t k in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let F := fib D W post zy in
    let Start := fib K D (postcomp-is-segal A seg-A k x i t) zx in
    let Proj := fib F D (\ (u , _) → u) zx in
    let Q := zy = zy in
    let Path := post zx = zy in
    let represent : Equiv (hom A t oy) Q :=
      ( represented-path-in-loop-square extext A seg-A z zero-z t y oy loop-null
      , is-equiv-represented-path-in-loop-square extext A seg-A z zero-z t y oy loop-null loop-property) in
    let encoded := equiv-comp Q Path Proj (equiv-preconcat W (post zx) zy zy absorb)
      (equiv-family-to-first-projection-fiber D (\ (u : D) → post u = zy) zx) in
    equiv-comp (hom A t oy) Q Start represent
      (equiv-comp Q Proj Start encoded (inv-equiv Start Proj equiv-fiber-inclusion-at-test-to-first-projection))

#def equiv-hom-chosen-loop-to-inclusion-test-fiber-projection
  uses (extext A seg-A k x z y zero-z i f null universal fibers t)
  ( h : hom A t (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y)))
  : let oy := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y) in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    first (first equiv-hom-chosen-loop-to-inclusion-test-fiber h) = comp-is-segal A seg-A t oy k h delta
  :=
    let (oy , (loop-null , _)) := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers y in
    let delta := first (realize-chosen-loop-boundary-in-fiber extext A seg-A k x z y zero-z i f null universal fibers) in
    let K := hom A t k in
    let D := hom A t x in
    let W := hom A t y in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zy := zero-morphism A seg-A z zero-z t y in
    let post := postcomp-is-segal A seg-A x y f t in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t x y f in
    let F := fib D W post zy in
    let Start := fib K D (postcomp-is-segal A seg-A k x i t) zx in
    let Proj := fib F D (\ (u , _) → u) zx in
    let E := equiv-fiber-inclusion-at-test-to-first-projection in
    let C := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    let q := represented-path-in-loop-square extext A seg-A z zero-z t y oy loop-null h in
    let base := pointed-fiber-boundary D W post zx zy absorb q in
    let datum : Proj := (base , refl) in
    let lifted := first (inv-equiv Start Proj E) datum in
    let actual := comp-is-segal A seg-A t oy k h delta in
    let left := ap Proj F (first E lifted) datum (\ (u : Proj) → first u) (inv-equiv-cancel' Start Proj E datum) in
    let right := represented-chosen-loop-boundary-at-test extext A seg-A k x z y zero-z i f null universal fibers t h in
    let same := concat F (first C (first lifted)) base (first C actual) left (rev F (first C actual) base right) in
    let embed := is-emb-is-equiv K F (first C) (second C) in
    first (first (embed (first lifted) actual)) same

#end actual-boundary-test-inclusion
```
