# Precomposition of the actual representable fiber classifier

Pulling back a representable fiber witness along a test arrow uses
the Segal associator, whiskering the given witness, and precomposition
absorption on its canonical target zero. The actual classifier of a
zero-corner square commutes with this operation. Its value at the
identity therefore determines the full comparison at every test
arrow. See Cnossen, Definitions 1.3.13 and 4.1.5 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def path-in-homotopy-fiber-from-source-path
  ( D W : U)
  ( F : D → W)
  ( b : W)
  ( u v : D)
  ( r : u = v)
  ( p : F u = b)
  ( q : F v = b)
  ( e : p = concat W (F u) (F v) b (ap D W u v F r) q)
  : (u , p) =_{fib D W F b} (v , q)
  :=
    ind-path D u
      (\ v' r' → (q' : F v' = b) →
        (p = concat W (F u) (F v') b (ap D W u v' F r') q') → (u , p) =_{fib D W F b} (v' , q'))
      (\ q' e' → ap (F u = b) (fib D W F b) p q' (\ l → (u , l))
        (concat (F u = b) p (concat W (F u) (F u) b refl q') q' e'
          (left-unit-concat W (F u) b q')))
      v r q e

#section precompose-representable-fiber

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables z x y : A
#variable zero-z : is-zero-object A z
#variable f : hom A x y

#def precompose-representable-fiber-data uses (extext A seg-A z x y zero-z f)
  ( s t : A)
  ( g : hom A s t)
  ( data : fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
      (zero-morphism A seg-A z zero-z t y))
  : fib (hom A s x) (hom A s y) (postcomp-is-segal A seg-A x y f s)
      (zero-morphism A seg-A z zero-z s y)
  :=
    let u := first data in
    let p := second data in
    let W := hom A s y in
    let gu := comp-is-segal A seg-A s t x g u in
    let uf := comp-is-segal A seg-A t x y u f in
    let pre := comp-is-segal A seg-A s t y g in
    let zero-ty := zero-morphism A seg-A z zero-z t y in
    let zero-sy := zero-morphism A seg-A z zero-z s y in
    ( gu
    , triple-concat W (comp-is-segal A seg-A s x y gu f) (pre uf) (pre zero-ty) zero-sy
        (associative-is-segal extext A seg-A s t x y g u f)
        (ap (hom A t y) W uf zero-ty pre p)
        (precompose-zero-morphism extext A seg-A z zero-z s t y g))

#variable k : A
#variable i : hom A k x
#variable null : comp-is-segal A seg-A k x y i f = zero-morphism A seg-A z zero-z k y
#def classify-hom-of-zero-square-precomposition uses (extext A seg-A z x y zero-z f k i null)
  ( s t : A)
  ( g : hom A s t)
  ( h : hom A t k)
  : let hg := comp-is-segal A seg-A s t k g h in
    let classify-s := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null s in
    let classify-t := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null t in
    classify-s hg = precompose-representable-fiber-data s t g (classify-t h)
  :=
    let W := hom A s y in
    let V := hom A t y in
    let UY := hom A k y in
    let D := hom A s x in
    let base-s := zero-morphism A seg-A z zero-z s y in
    let base-t := zero-morphism A seg-A z zero-z t y in
    let base-k := zero-morphism A seg-A z zero-z k y in
    let hg := comp-is-segal A seg-A s t k g h in
    let hi := comp-is-segal A seg-A t k x h i in
    let fi := comp-is-segal A seg-A k x y i f in
    let left-arrow := comp-is-segal A seg-A s k x hg i in
    let right-arrow := comp-is-segal A seg-A s t x g hi in
    let post := postcomp-is-segal A seg-A x y f s in
    let post-t := postcomp-is-segal A seg-A x y f t in
    let pre := comp-is-segal A seg-A s t y g in
    let pre-h := comp-is-segal A seg-A t k y h in
    let pre-hg := comp-is-segal A seg-A s k y hg in
    let start := post left-arrow in
    let next := post right-arrow in
    let L1 := pre-hg fi in
    let L2 := pre-hg base-k in
    let R0 := pre (post-t hi) in
    let R1 := pre (pre-h fi) in
    let R2 := pre (pre-h base-k) in
    let G0 := pre base-t in
    let a := associative-is-segal extext A seg-A s t k x g h i in
    let step := ap D W left-arrow right-arrow post a in
    let left-top := associative-is-segal extext A seg-A s k x y hg i f in
    let right-top := associative-is-segal extext A seg-A s t x y g hi f in
    let top-h := associative-is-segal extext A seg-A t k x y h i f in
    let through := ap V W (post-t hi) (pre-h fi) pre top-h in
    let assoc := \ (v : UY) → associative-is-segal extext A seg-A s t k y g h v in
    let at-fi := assoc fi in
    let at-base := assoc base-k in
    let ap-null := ap UY W fi base-k pre-hg null in
    let ap-h-null := ap UY V fi base-k pre-h null in
    let ap-nested-null := ap UY W fi base-k (\ v → pre (pre-h v)) null in
    let ap-pre-null := ap V W (pre-h fi) (pre-h base-k) pre ap-h-null in
    let absorb-hg := precompose-zero-morphism extext A seg-A z zero-z s k y hg in
    let absorb-h := precompose-zero-morphism extext A seg-A z zero-z t k y h in
    let absorb-g := precompose-zero-morphism extext A seg-A z zero-z s t y g in
    let absorb-image := ap V W (pre-h base-k) base-t pre absorb-h in
    let tail := concat W R2 G0 base-s absorb-image absorb-g in
    let left-path := triple-concat W start L1 L2 base-s left-top ap-null absorb-hg in
    let left-expanded := concat W start L1 base-s left-top
      (concat W L1 L2 base-s ap-null (concat W L2 R2 base-s at-base tail)) in
    let left-absorbed := concat-eq-right W start L1 base-s left-top
      (concat W L1 L2 base-s ap-null absorb-hg)
      (concat W L1 L2 base-s ap-null (concat W L2 R2 base-s at-base tail))
      (concat-eq-right W L1 L2 base-s ap-null absorb-hg (concat W L2 R2 base-s at-base tail)
        (precompose-zero-morphism-composite extext A seg-A z zero-z s t k y g h)) in
    let old-middle := concat W L1 L2 R2 ap-null at-base in
    let new-middle := concat W L1 R1 R2 at-fi ap-nested-null in
    let middle-agrees := nat-htpy UY W pre-hg (\ v → pre (pre-h v)) assoc fi base-k null in
    let middle-normal := concat W L1 R1 base-s at-fi (concat W R1 R2 base-s ap-pre-null tail) in
    let left-to-middle := quadruple-concat (L1 = base-s)
      (concat W L1 L2 base-s ap-null (concat W L2 R2 base-s at-base tail))
      (concat W L1 R2 base-s old-middle tail) (concat W L1 R2 base-s new-middle tail)
      (concat W L1 R1 base-s at-fi (concat W R1 R2 base-s ap-nested-null tail))
      middle-normal
      (rev-associative-concat W L1 L2 R2 base-s ap-null at-base tail)
      (concat-eq-left W L1 R2 base-s old-middle new-middle middle-agrees tail)
      (associative-concat W L1 R1 R2 base-s at-fi ap-nested-null tail)
      (concat-eq-right W L1 R1 base-s at-fi
        (concat W R1 R2 base-s ap-nested-null tail) (concat W R1 R2 base-s ap-pre-null tail)
        (concat-eq-left W R1 R2 base-s ap-nested-null ap-pre-null
          (ap-comp UY V W fi base-k pre-h pre null) tail)) in
    let tail-1 := concat W R1 R2 base-s ap-pre-null tail in
    let short := concat W start L1 R1 left-top at-fi in
    let long := triple-concat W start next R0 R1 step right-top through in
    let normal-full := quadruple-concat W start next R0 R1 base-s step right-top through tail-1 in
    let pentagon := segal-associator-pentagon extext A seg-A s t k x y g h i f in
    let left-simplified := quintuple-concat (start = base-s) left-path left-expanded
      (concat W start L1 base-s left-top middle-normal)
      (concat W start R1 base-s short tail-1) (concat W start R1 base-s long tail-1) normal-full
      left-absorbed
      (concat-eq-right W start L1 base-s left-top
        (concat W L1 L2 base-s ap-null (concat W L2 R2 base-s at-base tail))
        middle-normal left-to-middle)
      (rev-associative-concat W start L1 R1 base-s left-top at-fi tail-1)
      (concat-eq-left W start R1 base-s short long pentagon tail-1)
      (reassociate-triple-with-tail W start next R0 R1 base-s step right-top through tail-1) in
    let path-h := triple-concat V (post-t hi) (pre-h fi) (pre-h base-k) base-t top-h ap-h-null absorb-h in
    let path-h-image := ap V W (post-t hi) base-t pre path-h in
    let path-h-straight := triple-concat W R0 R1 R2 G0 through ap-pre-null absorb-image in
    let right-path := triple-concat W next R0 G0 base-s right-top path-h-image absorb-g in
    let right-thru := triple-concat W next R0 G0 base-s right-top path-h-straight absorb-g in
    let right-normal := triple-concat W next R0 R1 base-s right-top through tail-1 in
    let right-simplified := concat (next = base-s) right-path right-thru right-normal
      (concat-eq-right W next R0 base-s right-top (concat W R0 G0 base-s path-h-image absorb-g)
        (concat W R0 G0 base-s path-h-straight absorb-g)
        (concat-eq-left W R0 G0 base-s path-h-image path-h-straight
          (ap-triple-concat V W (post-t hi) (pre-h fi) (pre-h base-k) base-t pre top-h ap-h-null absorb-h)
          absorb-g))
      (concat-eq-right W next R0 base-s right-top
        (concat W R0 G0 base-s path-h-straight absorb-g)
        (concat W R0 R1 base-s through tail-1)
        (reassociate-triple-with-tail W R0 R1 R2 G0 base-s through ap-pre-null absorb-image absorb-g)) in
    let full-right := concat W start next base-s step right-path in
    let paths := concat (start = base-s) left-path normal-full full-right left-simplified
      (concat-eq-right W start next base-s step right-normal right-path
        (rev (next = base-s) right-path right-normal right-simplified)) in
    let F-s := fib D W post base-s in
    let F-t := fib (hom A t x) V post-t base-t in
    let classify-s := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null s in
    let classify-t := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null t in
    let map := precompose-representable-fiber-data s t g in
    let right-fiber := map (classify-t h) in
    triple-concat F-s (classify-s hg) (left-arrow , left-path) (right-arrow , right-path) right-fiber
      (classify-hom-of-zero-square-by-absorption extext A seg-A k x z y zero-z i f null s hg)
      (path-in-homotopy-fiber-from-source-path D W post base-s left-arrow right-arrow a left-path right-path paths)
      (ap F-t F-s (hi , path-h) (classify-t h) map
        (rev F-t (classify-t h) (hi , path-h)
          (classify-hom-of-zero-square-by-absorption extext A seg-A k x z y zero-z i f null t h)))

#def classify-hom-of-zero-square-from-identity uses (extext A seg-A z x y zero-z f k i null)
  ( t : A)
  ( h : hom A t k)
  : let classify := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null in
    classify t h = precompose-representable-fiber-data t k h (classify k (id-hom A k))
  :=
    let classify := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null in
    let F := fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
      (zero-morphism A seg-A z zero-z t y) in
    let hi := comp-is-segal A seg-A t k k h (id-hom A k) in
    let e := comp-id-is-segal A seg-A t k h in
    concat F (classify t h) (classify t hi)
      (precompose-representable-fiber-data t k h (classify k (id-hom A k)))
      (ap (hom A t k) F h hi (classify t) (rev (hom A t k) hi h e))
      (classify-hom-of-zero-square-precomposition t k h (id-hom A k))

#def is-fiber-square-from-representable-comparison-at-identity
  uses (extext A seg-A z x y zero-z f k i null)
  ( e : (t : A) → Equiv (hom A t k)
      (fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
        (zero-morphism A seg-A z zero-z t y)))
  ( determines : (t : A) → (h : hom A t k) →
      first (e t) h = precompose-representable-fiber-data t k h (first (e k) (id-hom A k)))
  ( at-identity : first (e k) (id-hom A k) =
      classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null k (id-hom A k))
  : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null
  :=
    let classify := classify-hom-of-zero-square extext A seg-A k x z y zero-z i f null in
    let F := \ (t : A) → fib (hom A t x) (hom A t y) (postcomp-is-segal A seg-A x y f t)
      (zero-morphism A seg-A z zero-z t y) in
    let start := first (e k) (id-hom A k) in
    let finish := classify k (id-hom A k) in
    let agree := \ (t : A) (h : hom A t k) →
      let pre := precompose-representable-fiber-data t k h in
      triple-concat (F t) (first (e t) h) (pre start) (pre finish) (classify t h)
        (determines t h) (ap (F k) (F t) start finish pre at-identity)
        (rev (F t) (classify t h) (pre finish) (classify-hom-of-zero-square-from-identity t h)) in
    second (iff-fiber-square-and-classifier-equiv extext A seg-A k x z y zero-z i f null)
      (\ (t : A) → is-equiv-rev-homotopy (hom A t k) (F t) (first (e t)) (classify t) (agree t) (second (e t)))

#variable universal : is-fiber-square-with-zero-object extext A seg-A k x z y zero-z i f null

#def equiv-hom-fiber-precomposition uses (extext A seg-A z x y zero-z f k i null universal)
  ( s t : A)
  ( g : hom A s t)
  ( h : hom A t k)
  : let hg := comp-is-segal A seg-A s t k g h in
    let E-s := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal s in
    let E-t := equiv-hom-fiber-is-fiber-square extext A seg-A k x z y zero-z i f null universal t in
    first E-s hg = precompose-representable-fiber-data s t g (first E-t h)
  := classify-hom-of-zero-square-precomposition s t g h

#end precompose-representable-fiber
```
