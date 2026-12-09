# Fibers of the covariant triangle comparison

The fiber of a pushout cocone map can be computed by flattening its
family of fibers. If the cocone square is a homotopy pullback, the
resulting span has the product of the two leg fibers as its apex.

```rzk
#lang rzk-1

#def transport-of-fiber-path
  ( Q T : U)
  ( k : Q → T)
  ( x y : Q)
  ( p : x = y)
  ( z : T)
  ( q : k x = z)
  : transport-for-path-constructor Q (\ w → k w = z) x y p q =
    concat T (k y) (k x) z (rev T (k x) (k y) (ap Q T x y k p)) q
  :=
    ind-path Q x
      (\ y' p' → transport-for-path-constructor Q (\ w → k w = z) x y' p' q =
        concat T (k y') (k x) z (rev T (k x) (k y') (ap Q T x y' k p')) q)
      (rev (k x = z) (concat T (k x) (k x) z refl q) q (left-unit-concat T (k x) z q))
      y p

#section pushout-fibers

#variables A L R T : U
#variable left : A → L
#variable right : A → R
#variable to-T-left : L → T
#variable to-T-right : R → T
#variable commutes : (a : A) → to-T-left (left a) = to-T-right (right a)

#def pushout-cocone-map uses (A L R T left right to-T-left to-T-right commutes)
  : homotopy-pushout A L R left right → T
  := rec-homotopy-pushout A L R left right T to-T-left to-T-right commutes

#def pushout-cocone-fiber-family uses (A L R T left right to-T-left to-T-right commutes)
  ( z : T)
  : homotopy-pushout A L R left right → U
  := \ w → pushout-cocone-map w = z

#def pushout-cocone-fiber-span-pair uses (A L R T left right to-T-left to-T-right commutes)
  ( z : T)
  ( a : fib A T (\ a → to-T-left (left a)) z)
  : product (fib L T to-T-left z) (fib R T to-T-right z)
  :=
    ( flattening-span-left A L R left right (pushout-cocone-fiber-family z) a
    , flattening-span-right A L R left right (pushout-cocone-fiber-family z) a)

#variable z : T

#def equiv-pushout-of-fibers-and-fiber-of-pushout-cocone uses
  (A L R T left right to-T-left to-T-right commutes z)
  ( funext : FunExt)
  : Equiv (flattened-pushout A L R left right (pushout-cocone-fiber-family z))
      (fib (homotopy-pushout A L R left right) T pushout-cocone-map z)
  :=
    ( flattening-comparison A L R left right (pushout-cocone-fiber-family z)
    , is-equiv-flattening-comparison A L R left right (pushout-cocone-fiber-family z) funext)

#def is-equiv-pushout-cocone-fiber-span-pair uses (A L R T left right to-T-left to-T-right commutes z)
  ( pullback-on-fibers : (l : L) →
    is-equiv (fib A L left l) (fib R T to-T-right (to-T-left l))
      (map-vertical-fibs-comm-square T R to-T-right L to-T-left A right left
        (\ a → rev T (to-T-left (left a)) (to-T-right (right a)) (commutes a)) l))
  : is-equiv (fib A T (\ a → to-T-left (left a)) z)
      (product (fib L T to-T-left z) (fib R T to-T-right z))
      (pushout-cocone-fiber-span-pair z)
  :=
    let Q : U := homotopy-pushout A L R left right in
    let K : Q → T := pushout-cocone-map in
    let Left : U := fib L T to-T-left z in
    let Right : U := fib R T to-T-right z in
    let Apex : U := fib A T (\ a → to-T-left (left a)) z in
    let Split : U := Σ (b : Left) , fib A L left (first b) in
    let split := equiv-fiber-sum-fiber-comp A L T left to-T-left z in
    let act : (l : L) → fib A L left l → fib R T to-T-right (to-T-left l) :=
      map-vertical-fibs-comm-square T R to-T-right L to-T-left A right left
        (\ a → rev T (to-T-left (left a)) (to-T-right (right a)) (commutes a)) in
    let fiber-family : T → U := fib R T to-T-right in
    let equiv-fiber-tr : (b : Left) → Equiv (fib A L left (first b)) Right :=
      \ (l , q) →
        equiv-comp (fib A L left l) (fiber-family (to-T-left l)) Right
          (act l , pullback-on-fibers l)
          (equiv-transport T fiber-family (to-T-left l) z q) in
    let e : Equiv Apex (product Left Right) :=
      equiv-comp Apex Split (product Left Right) split
        (total-equiv-family-of-equiv Left (\ b → fib A L left (first b)) (\ _ → Right) equiv-fiber-tr) in
    let agrees := \ (w : Apex) →
      ind-fib A T (\ a → to-T-left (left a))
        (\ z' a →
          let (b , h) := first (equiv-fiber-sum-fiber-comp A L T left to-T-left z') a in
          pushout-cocone-fiber-span-pair z' a =
          (b , transport T fiber-family (to-T-left (first b)) z' (second b) (act (first b) h)))
        (\ a →
          let x : Q := pushout-left A L R left right (left a) in
          let y : Q := pushout-right A L R left right (right a) in
          let p := pushout-glue A L R left right a in
          let refl-T : to-T-left (left a) = to-T-left (left a) := refl in
          let path-type : U := to-T-right (right a) = to-T-left (left a) in
          let beta-path := compute-rec-homotopy-pushout-pushout-glue A L R left right T
            to-T-left to-T-right commutes a in
          ap path-type (product (fib L T to-T-left (to-T-left (left a)))
              (fib R T to-T-right (to-T-left (left a))))
            (transport-for-path-constructor Q (\ v → K v = to-T-left (left a)) x y p refl-T)
            (rev T (K x) (K y) (commutes a))
            (\ q → ((left a , refl-T) , (right a , q)))
            (concat path-type
              (transport-for-path-constructor Q (\ v → K v = to-T-left (left a)) x y p refl-T)
              (rev T (K x) (K y) (ap Q T x y K p))
              (rev T (K x) (K y) (commutes a))
              (transport-of-fiber-path Q T K x y p (to-T-left (left a)) refl-T)
              (ap (K x = K y) path-type (ap Q T x y K p) (commutes a) (rev T (K x) (K y)) beta-path)))
        z w in
    is-equiv-homotopy Apex (product Left Right) (pushout-cocone-fiber-span-pair z) (first e) agrees (second e)

#end pushout-fibers
```

## Changing the apex of a span

```rzk
#def is-equiv-dependent-precomposition
  ( funext : FunExt)
  ( A B : U)
  ( f : A → B)
  ( eq-f : is-equiv A B f)
  ( C : B → U)
  : is-equiv ((b : B) → C b) ((a : A) → C (f a)) (\ h a → h (f a))
  :=
    let fibers-contr := is-contr-map-is-equiv A B f eq-f in
    let center : (b : B) → fib A B f b := \ b → first (fibers-contr b) in
    let evaluate : ((a : A) → C (f a)) → (b : B) → fib A B f b → C b :=
      \ h b (a , p) → transport B C (f a) b p (h a) in
    let extend : ((a : A) → C (f a)) → (b : B) → C b :=
      \ h b → evaluate h b (center b) in
    let retract : (h : (b : B) → C b) → extend (\ a → h (f a)) = h := \ h →
      eq-htpy funext B C (extend (\ a → h (f a))) h
        (\ b →
          let (a , p) := center b in
          apd B C (f a) b h p) in
    let section : (h : (a : A) → C (f a)) → (\ (a : A) → extend h (f a)) = h := \ h →
      eq-htpy funext A (\ a → C (f a)) (\ a → extend h (f a)) h
        (\ a → ap (fib A B f (f a)) (C (f a)) (center (f a)) (a , refl) (evaluate h (f a))
          (second (fibers-contr (f a)) (a , refl))) in
    ((extend , retract) , (extend , section))

#section pushout-change-of-apex

#variables A B L R : U
#variable e : A → B
#variable left : B → L
#variable right : B → R

#def pushout-map-from-apex-map uses (A B L R e left right)
  : homotopy-pushout A L R (\ a → left (e a)) (\ a → right (e a)) → homotopy-pushout B L R left right
  :=
    rec-homotopy-pushout A L R (\ a → left (e a)) (\ a → right (e a)) (homotopy-pushout B L R left right)
      (pushout-left B L R left right) (pushout-right B L R left right)
      (\ a → pushout-glue B L R left right (e a))

#def is-equiv-pushout-map-from-apex-equiv uses (A B L R e left right)
  ( funext : FunExt)
  ( eq-e : is-equiv A B e)
  : is-equiv (homotopy-pushout A L R (\ a → left (e a)) (\ a → right (e a)))
      (homotopy-pushout B L R left right) pushout-map-from-apex-map
  :=
    let left-A : A → L := \ a → left (e a) in
    let right-A : A → R := \ a → right (e a) in
    let Q : U := homotopy-pushout A L R left-A right-A in
    let Q' : U := homotopy-pushout B L R left right in
    let l : L → Q := pushout-left A L R left-A right-A in
    let r : R → Q := pushout-right A L R left-A right-A in
    let l' : L → Q' := pushout-left B L R left right in
    let r' : R → Q' := pushout-right B L R left right in
    let k : Q → Q' := pushout-map-from-apex-map in
    is-equiv-from-precomposition-tests Q Q' k (\ S →
      let AssocA : U := homotopy-pushout-cocones A L R left-A right-A S in
      let AssocB : U := homotopy-pushout-cocones B L R left right S in
      let restrict-A := equiv-restrict-to-pushout-cocone funext A L R left-A right-A S in
      let restrict-B := equiv-restrict-to-pushout-cocone funext B L R left right S in
      let reindex : AssocB → AssocA := \ (g , (f , h)) → (g , (f , \ a → h (e a))) in
      let eq-reindex : is-equiv AssocB AssocA reindex :=
        is-equiv-total-is-equiv-fiberwise (R → S)
          (\ g → Σ (f : L → S) , (b : B) → f (left b) = g (right b))
          (\ g → Σ (f : L → S) , (a : A) → f (left-A a) = g (right-A a))
          (\ g (f , h) → (f , \ a → h (e a)))
          (\ g → is-equiv-total-is-equiv-fiberwise (L → S)
            (\ f → (b : B) → f (left b) = g (right b))
            (\ f → (a : A) → f (left-A a) = g (right-A a))
            (\ f h a → h (e a))
            (\ f → is-equiv-dependent-precomposition funext A B e eq-e (\ b → f (left b) = g (right b)))) in
      let homotopy-restrictions : (h : Q' → S) →
        first restrict-A (\ x → h (k x)) = reindex (first restrict-B h) :=
        \ h →
          let Points : A → U := \ a → h (l' (left-A a)) = h (r' (right-A a)) in
          let path-A : (a : A) → Points a := \ a →
            ap Q S (l (left-A a)) (r (right-A a)) (\ x → h (k x)) (pushout-glue A L R left-A right-A a) in
          let path-B : (a : A) → Points a := \ a →
            ap Q' S (l' (left-A a)) (r' (right-A a)) h (pushout-glue B L R left right (e a)) in
          let same : (a : A) → path-A a = path-B a := \ a →
            let x : Q := l (left-A a) in
            let y : Q := r (right-A a) in
            let p := pushout-glue A L R left-A right-A a in
            let q := pushout-glue B L R left right (e a) in
            let beta-path := compute-rec-homotopy-pushout-pushout-glue A L R left-A right-A Q'
              l' r' (\ a' → pushout-glue B L R left right (e a')) a in
            concat (Points a) (path-A a) (ap Q' S (k x) (k y) h (ap Q Q' x y k p)) (path-B a)
              (ap-comp Q Q' S x y k h p)
              (ap-eq Q' S (k x) (k y) h (ap Q Q' x y k p) q beta-path) in
          ap ((a : A) → Points a) AssocA path-A path-B
            (\ path → (\ y → h (r' y) , (\ x → h (l' x) , path)))
            (eq-htpy funext A Points path-A path-B same) in
      is-equiv-right-factor (Q' → S) (Q → S) AssocA (\ h x → h (k x)) (first restrict-A) (second restrict-A)
        (is-equiv-homotopy (Q' → S) AssocA (\ h → first restrict-A (\ x → h (k x)))
          (\ h → reindex (first restrict-B h)) homotopy-restrictions
          (is-equiv-comp (Q' → S) AssocB AssocA (first restrict-B) (second restrict-B) reindex eq-reindex)))

#end pushout-change-of-apex

#def homotopy-join
  ( L R : U)
  : U
  := homotopy-pushout (product L R) L R (\ w → first w) (\ w → second w)

#def equiv-fiber-of-pullback-cocone-map-and-join
  ( funext : FunExt)
  ( A L R T : U)
  ( left : A → L)
  ( right : A → R)
  ( to-T-left : L → T)
  ( to-T-right : R → T)
  ( commutes : (a : A) → to-T-left (left a) = to-T-right (right a))
  ( pullback-on-fibers : (l : L) →
    is-equiv (fib A L left l) (fib R T to-T-right (to-T-left l))
      (map-vertical-fibs-comm-square T R to-T-right L to-T-left A right left
        (\ a → rev T (to-T-left (left a)) (to-T-right (right a)) (commutes a)) l))
  ( z : T)
  : Equiv (fib (homotopy-pushout A L R left right) T
        (pushout-cocone-map A L R T left right to-T-left to-T-right commutes) z)
      (homotopy-join (fib L T to-T-left z) (fib R T to-T-right z))
  :=
    let Q : U := homotopy-pushout A L R left right in
    let k : Q → T := pushout-cocone-map A L R T left right to-T-left to-T-right commutes in
    let C : Q → U := pushout-cocone-fiber-family A L R T left right to-T-left to-T-right commutes z in
    let Apex : U := fib A T (\ a → to-T-left (left a)) z in
    let Left : U := fib L T to-T-left z in
    let Right : U := fib R T to-T-right z in
    let Flat : U := flattened-pushout A L R left right C in
    let pair : Apex → product Left Right :=
      pushout-cocone-fiber-span-pair A L R T left right to-T-left to-T-right commutes z in
    let pair-equiv :=
      is-equiv-pushout-cocone-fiber-span-pair A L R T left right to-T-left to-T-right commutes z pullback-on-fibers in
    let join-map : Flat → homotopy-join Left Right :=
      pushout-map-from-apex-map Apex (product Left Right) Left Right pair (\ w → first w) (\ w → second w) in
    equiv-comp (fib Q T k z) Flat (homotopy-join Left Right)
      (inv-equiv Flat (fib Q T k z)
        (equiv-pushout-of-fibers-and-fiber-of-pushout-cocone A L R T left right to-T-left to-T-right commutes z funext))
      (join-map , is-equiv-pushout-map-from-apex-equiv Apex (product Left Right) Left Right pair
        (\ w → first w) (\ w → second w) funext pair-equiv)
```

## Application to covariant families over a triangle

The comparison of §65 is an equivalence of types if and only if
each of these fiber joins is contractible. In that case it also
induces an equivalence when tested by maps into any Segal type.

```rzk
#section covariant-triangle-fiber-joins

#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable alpha : Δ² → B

#def covariant-triangle-fiber-join uses (extext B P cov-P alpha)
  ( z : triangle-dependent-shape-total B P alpha)
  : U
  :=
    let T : U := triangle-dependent-shape-total B P alpha in
    homotopy-join
      (fib (constant-triangle-total B P alpha) T (comparison-from-constant-triangle extext B P cov-P alpha) z)
      (fib (horn-dependent-shape-total B P alpha) T (horn-to-triangle-dependent-shape-total B P alpha) z)

#def equiv-fiber-of-covariant-triangle-comparison-and-join uses (extext B P cov-P alpha)
  ( funext : FunExt)
  ( z : triangle-dependent-shape-total B P alpha)
  : Equiv
      (fib (covariant-triangle-pushout extext B P cov-P alpha) (triangle-dependent-shape-total B P alpha)
        (compare-covariant-triangle-pushout extext B P cov-P alpha) z)
      (covariant-triangle-fiber-join z)
  :=
    equiv-fiber-of-pullback-cocone-map-and-join funext
      (constant-horn-total B P alpha) (constant-triangle-total B P alpha)
      (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
      (constant-horn-to-triangle B P alpha) (comparison-from-constant-horn extext B P cov-P alpha)
      (comparison-from-constant-triangle extext B P cov-P alpha) (horn-to-triangle-dependent-shape-total B P alpha)
      (constant-triangle-comparison-commutes extext B P cov-P alpha)
      (is-equiv-covariant-triangle-map-on-horn-inclusion-fibers extext B P cov-P alpha)
      z

#def iff-equiv-covariant-triangle-comparison-and-contractible-fiber-joins uses (extext B P cov-P alpha)
  ( funext : FunExt)
  : iff
      (is-equiv (covariant-triangle-pushout extext B P cov-P alpha) (triangle-dependent-shape-total B P alpha)
        (compare-covariant-triangle-pushout extext B P cov-P alpha))
      ((z : triangle-dependent-shape-total B P alpha) → is-contr (covariant-triangle-fiber-join z))
  :=
    let Q : U := covariant-triangle-pushout extext B P cov-P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let k : Q → T := compare-covariant-triangle-pushout extext B P cov-P alpha in
    let equiv-at := equiv-fiber-of-covariant-triangle-comparison-and-join funext in
    ( \ eq-k z → is-contr-equiv-is-contr (fib Q T k z) (covariant-triangle-fiber-join z) (equiv-at z)
        (is-contr-map-is-equiv Q T k eq-k z)
    , \ contr-join → is-equiv-is-contr-map Q T k (\ z →
        is-contr-equiv-is-contr' (fib Q T k z) (covariant-triangle-fiber-join z) (equiv-at z) (contr-join z)))

#def is-equiv-restrict-maps-to-covariant-horn-from-contractible-fiber-joins uses (extext B P cov-P alpha)
  ( funext : FunExt)
  ( S : U)
  ( seg-S : is-segal S)
  ( contr-join : (z : triangle-dependent-shape-total B P alpha) → is-contr (covariant-triangle-fiber-join z))
  : is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha
  :=
    let Q : U := covariant-triangle-pushout extext B P cov-P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let k : Q → T := compare-covariant-triangle-pushout extext B P cov-P alpha in
    second (iff-horn-restriction-and-covariant-pushout-comparison funext extext B P cov-P alpha S seg-S)
      (is-equiv-dependent-precomposition funext Q T k
        (second (iff-equiv-covariant-triangle-comparison-and-contractible-fiber-joins funext) contr-join)
        (\ _ → S))

#end covariant-triangle-fiber-joins
```

## Testing the fiber joins against a Segal type

It also suffices to know, for the particular target \(S\), that maps
from each join to \(S\) are constant with a contractible choice of
constant value. This criterion concerns the mapping property of the
comparison and can be used without proving that it is an equivalence
of ordinary types.

```rzk
#def is-equiv-dependent-precomposition-from-constant-maps-on-fibers
  ( funext : FunExt)
  ( X Y : U)
  ( f : X → Y)
  ( D : Y → U)
  ( fibers-null : (y : Y) → is-equiv (D y) (fib X Y f y → D y) (\ d _ → d))
  : is-equiv ((y : Y) → D y) ((x : X) → D (f x)) (\ h x → h (f x))
  :=
    let Fibers : Y → U := fib X Y f in
    let Tot : U := total-type Y Fibers in
    let Output : Tot → U := \ w → D (first w) in
    let Sections : U := (y : Y) → Fibers y → D y in
    let extend : ((y : Y) → D y) → (w : Tot) → Output w := \ h w → h (first w) in
    let curry := equiv-dependent-curry Y Fibers (\ y _ → D y) in
    let eq-extend :=
      is-equiv-right-factor ((y : Y) → D y) ((w : Tot) → Output w) Sections extend (first curry) (second curry)
        (is-equiv-function-is-equiv-family funext Y D (\ y → Fibers y → D y)
          (\ _ d _ → d) fibers-null) in
    let graph := equiv-sum-of-fibers-domain X Y f in
    is-equiv-comp ((y : Y) → D y) ((w : Tot) → Output w) ((x : X) → D (f x)) extend eq-extend
      (\ h x → h (first graph x))
      (is-equiv-dependent-precomposition funext X Tot (first graph) (second graph) Output)

#def is-equiv-precomposition-from-constant-maps-on-fibers
  ( funext : FunExt)
  ( X Y S : U)
  ( f : X → Y)
  ( fibers-null : (y : Y) → is-equiv S (fib X Y f y → S) (\ s _ → s))
  : is-equiv (Y → S) (X → S) (\ h x → h (f x))
  :=
    is-equiv-dependent-precomposition-from-constant-maps-on-fibers funext X Y f (\ _ → S) fibers-null

#def is-equiv-restrict-maps-to-covariant-horn-from-constant-maps-on-fiber-joins
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( alpha : Δ² → B)
  ( S : U)
  ( seg-S : is-segal S)
  ( joins-null : (z : triangle-dependent-shape-total B P alpha) →
    is-equiv S (covariant-triangle-fiber-join extext B P cov-P alpha z → S) (\ s _ → s))
  : is-equiv-restrict-maps-to-horn-dependent-shape-total B S P alpha
  :=
    let Q : U := covariant-triangle-pushout extext B P cov-P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let k : Q → T := compare-covariant-triangle-pushout extext B P cov-P alpha in
    second (iff-horn-restriction-and-covariant-pushout-comparison funext extext B P cov-P alpha S seg-S)
      (is-equiv-precomposition-from-constant-maps-on-fibers funext Q T S k
        (\ z →
          let F : U := fib Q T k z in
          let J : U := covariant-triangle-fiber-join extext B P cov-P alpha z in
          let e := equiv-fiber-of-covariant-triangle-comparison-and-join extext B P cov-P alpha funext z in
          is-equiv-comp S (J → S) (F → S) (\ s _ → s) (joins-null z)
            (\ h x → h (first e x))
            (is-equiv-dependent-precomposition funext F J (first e) (second e) (\ _ → S))))
```
