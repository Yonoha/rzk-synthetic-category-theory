# Paths in realised shapes

The identity type between two realised points of a shape is
equivalent to the realisation of the tope of witnesses that the
two points agree. The proof uses only the induction rule for the
shape realisation and identity elimination. In particular, the
realised inner horn includes into the realised triangle by an
embedding.

```rzk
#lang rzk-1

#def realised-cube-point-equality
  ( I : CUBE)
  ( p q : I)
  : U
  := realised-shape I (\ r → r ≡ p ∧ r ≡ q)

#def is-prop-realised-cube-point-equality
  ( I : CUBE)
  ( p q : I)
  : is-prop (realised-cube-point-equality I p q)
  :=
    let E : U := realised-cube-point-equality I p q in
    let phi : I → TOPE := \ r → r ≡ p ∧ r ≡ q in
    let point : phi → E := realised-shape-point I phi in
    is-prop-all-elements-equal E
      (ind-realised-shape I phi (\ x → (y : E) → x = y)
        (\ r → ind-realised-shape I phi (\ y → point r = y) (\ _ → refl)))

#def realised-shape-path-code
  ( I : CUBE)
  ( phi : I → TOPE)
  ( p : phi)
  : realised-shape I phi → U
  :=
    rec-realised-shape I phi U (\ q → realised-cube-point-equality I p q)

#def encode-realised-shape-path
  ( I : CUBE)
  ( phi : I → TOPE)
  ( p : phi)
  ( y : realised-shape I phi)
  ( path : realised-shape-point I phi p = y)
  : realised-shape-path-code I phi p y
  :=
    let X : U := realised-shape I phi in
    let C : X → U := realised-shape-path-code I phi p in
    ind-path X (realised-shape-point I phi p) (\ z _ → C z)
      (realised-shape-point I (\ r → r ≡ p ∧ r ≡ p) p) y path

#def decode-realised-shape-path
  ( I : CUBE)
  ( phi : I → TOPE)
  ( p : phi)
  ( y : realised-shape I phi)
  : realised-shape-path-code I phi p y → (realised-shape-point I phi p = y)
  :=
    let X : U := realised-shape I phi in
    let C : X → U := realised-shape-path-code I phi p in
    let point : phi → X := realised-shape-point I phi in
    ind-realised-shape I phi (\ z → C z → (point p = z))
      (\ q → rec-realised-shape I (\ r → r ≡ p ∧ r ≡ q) (point p = point q) (\ _ → refl))
      y

#def equiv-realised-shape-path-code
  ( I : CUBE)
  ( phi : I → TOPE)
  ( p : phi)
  ( y : realised-shape I phi)
  : Equiv (realised-shape-point I phi p = y) (realised-shape-path-code I phi p y)
  :=
    let X : U := realised-shape I phi in
    let point : phi → X := realised-shape-point I phi in
    let C : X → U := realised-shape-path-code I phi p in
    let encode := encode-realised-shape-path I phi p in
    let decode := decode-realised-shape-path I phi p in
    let retract : (z : X) → (path : point p = z) → decode z (encode z path) = path :=
      ind-path X (point p) (\ z path → decode z (encode z path) = path) refl in
    let section : (z : X) → (c : C z) → encode z (decode z c) = c :=
      ind-realised-shape I phi (\ z → (c : C z) → encode z (decode z c) = c)
        (\ q c → first (is-prop-realised-cube-point-equality I p q
          (encode (point q) (decode (point q) c)) c)) in
    (encode y , ((decode y , retract y) , (decode y , section y)))

#def equiv-realised-inner-horn-path-codes
  ( p : Λ²₁)
  ( y : realised-inner-horn)
  : Equiv (realised-shape-path-code (2 × 2) Λ²₁ p y)
      (realised-shape-path-code (2 × 2) Δ² p (realised-inner-horn-inclusion y))
  :=
    ind-realised-shape (2 × 2) Λ²₁ (\ z →
      Equiv (realised-shape-path-code (2 × 2) Λ²₁ p z)
        (realised-shape-path-code (2 × 2) Δ² p (realised-inner-horn-inclusion z)))
      (\ q → equiv-identity (realised-cube-point-equality (2 × 2) p q)) y

#def is-emb-realised-inner-horn-inclusion
  : is-emb realised-inner-horn realised-triangle realised-inner-horn-inclusion
  :=
    let I : CUBE := 2 × 2 in
    let X : U := realised-inner-horn in
    let Y : U := realised-triangle in
    let incl : X → Y := realised-inner-horn-inclusion in
    let point : Λ²₁ → X := realised-shape-point I Λ²₁ in
    ind-realised-shape I Λ²₁ (\ x → (y : X) → is-equiv (x = y) (incl x = incl y) (ap X Y x y incl))
      (\ p y →
        let x : X := point p in
        let encode-h := equiv-realised-shape-path-code I Λ²₁ p y in
        let compare := equiv-realised-inner-horn-path-codes p y in
        let encode-t := equiv-realised-shape-path-code I Δ² p (incl y) in
        let path-map : (x = y) → (incl x = incl y) := ap X Y x y incl in
        let tested : (x = y) → realised-shape-path-code I Δ² p (incl y) := \ path →
          first compare (first encode-h path) in
        let agree : (path : x = y) → first encode-t (path-map path) = tested path :=
          ind-path X x
            (\ z path →
              encode-realised-shape-path I Δ² p (incl z) (ap X Y x z incl path) =
              first (equiv-realised-inner-horn-path-codes p z) (encode-realised-shape-path I Λ²₁ p z path))
            refl y in
        let C : U := realised-shape-path-code I Δ² p (incl y) in
        is-equiv-right-factor (x = y) (incl x = incl y) C path-map (first encode-t) (second encode-t)
          (is-equiv-homotopy (x = y) C (\ path → first encode-t (path-map path)) tested agree
            (is-equiv-comp (x = y) (realised-shape-path-code I Λ²₁ p y) C (first encode-h) (second encode-h)
              (first compare) (second compare))))

#def is-prop-fiber-of-shape-total-horn-inclusion
  ( B : U)
  ( P : B → U)
  ( alpha : Δ² → B)
  ( z : triangle-dependent-shape-total B P alpha)
  : is-prop (fib (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
      (horn-to-triangle-dependent-shape-total B P alpha) z)
  :=
    let F : U := fib (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
      (horn-to-triangle-dependent-shape-total B P alpha) z in
    let p : realised-triangle := project-triangle-dependent-shape-total B P alpha z in
    let G : U := fib realised-inner-horn realised-triangle realised-inner-horn-inclusion p in
    let e : Equiv F G := equiv-fiber-of-shape-total-horn-inclusion B P alpha z in
    is-prop-is-retract-of-is-prop F G (first e , first (second e))
      (is-prop-fib-is-emb realised-inner-horn realised-triangle realised-inner-horn-inclusion
        is-emb-realised-inner-horn-inclusion p)
```

## The two leg fibers at a shape point

The horn leg has a fiber equivalent to the realised membership
tope of the point. The fiber of the constant-coefficient leg is the
ordinary fiber of the chosen covariant transport from the initial
vertex. These computations describe the two inputs to the join in
[§67](67-fibers-of-covariant-triangle-comparison.rzk.md).

```rzk
#def realised-inner-horn-membership
  ( p : Δ²)
  : U
  := realised-shape (2 × 2) (\ q → Λ²₁ q ∧ q ≡ p)

#def equiv-realised-inner-horn-membership-and-fiber
  ( p : Δ²)
  : Equiv
      (fib realised-inner-horn realised-triangle realised-inner-horn-inclusion (realised-shape-point (2 × 2) Δ² p))
      (realised-inner-horn-membership p)
  :=
    let I : CUBE := 2 × 2 in
    let X : U := realised-inner-horn in
    let Y : U := realised-triangle in
    let M : U := realised-inner-horn-membership p in
    let w : Y := realised-shape-point I Δ² p in
    let F : U := fib X Y realised-inner-horn-inclusion w in
    let member : I → TOPE := \ q → Λ²₁ q ∧ q ≡ p in
    let point-m : member → M := realised-shape-point I member in
    let to-membership : F → M := \ (x , path) →
      ind-realised-shape I Λ²₁ (\ y → (realised-inner-horn-inclusion y = w) → M)
        (\ q e →
          rec-realised-shape I (\ r → r ≡ q ∧ r ≡ p) M (\ _ → point-m q)
            (encode-realised-shape-path I Δ² q w e))
        x path in
    let to-fiber : M → F :=
      rec-realised-shape I member F (\ q → (realised-shape-point I Λ²₁ q , refl)) in
    let prop-M : is-prop M := is-prop-all-elements-equal M
      (ind-realised-shape I member (\ x → (y : M) → x = y)
        (\ q → ind-realised-shape I member (\ y → point-m q = y) (\ _ → refl))) in
    equiv-iff-is-prop-is-prop F M
      (is-prop-fib-is-emb X Y realised-inner-horn-inclusion is-emb-realised-inner-horn-inclusion w)
      prop-M (to-membership , to-fiber)

#def equiv-horn-leg-fiber-and-realised-membership-at-a-point
  ( B : U)
  ( P : B → U)
  ( alpha : Δ² → B)
  ( p : Δ²)
  ( x : P (alpha p))
  : Equiv (fib (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
        (horn-to-triangle-dependent-shape-total B P alpha) (shape-total-point (2 × 2) Δ² (\ q → P (alpha q)) p x))
      (realised-inner-horn-membership p)
  :=
    let E : U := triangle-dependent-shape-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let z : E := shape-total-point (2 × 2) Δ² (\ q → P (alpha q)) p x in
    let G : U := fib realised-inner-horn realised-triangle realised-inner-horn-inclusion
      (realised-shape-point (2 × 2) Δ² p) in
    equiv-comp (fib H E (horn-to-triangle-dependent-shape-total B P alpha) z) G (realised-inner-horn-membership p)
      (equiv-fiber-of-shape-total-horn-inclusion B P alpha z)
      (equiv-realised-inner-horn-membership-and-fiber p)

#def equiv-constant-leg-fiber-and-transport-fiber-at-a-point
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( alpha : Δ² → B)
  ( p : Δ²)
  ( x : P (alpha p))
  : Equiv
      (fib (constant-triangle-total B P alpha) (triangle-dependent-shape-total B P alpha)
        (comparison-from-constant-triangle extext B P cov-P alpha) (shape-total-point (2 × 2) Δ² (\ q → P (alpha q)) p x))
      (fib (initial-covariant-triangle-fiber B P alpha) (P (alpha p))
        (\ u → chosen-section-of-covariant-triangle extext B P cov-P alpha u p) x)
  :=
    let I : CUBE := 2 × 2 in
    let X : U := realised-triangle in
    let point : Δ² → X := realised-shape-point I Δ² in
    let F0 : U := initial-covariant-triangle-fiber B P alpha in
    let C0 : X → U := \ _ → F0 in
    let C : X → U := realised-shape-family I Δ² (\ q → P (alpha q)) in
    let f : (y : X) → C0 y → C y :=
      ind-realised-shape I Δ² (\ y → C0 y → C y)
        (\ q u → chosen-section-of-covariant-triangle extext B P cov-P alpha u q) in
    let E0 : U := constant-triangle-total B P alpha in
    let E : U := triangle-dependent-shape-total B P alpha in
    let D0 : U := total-type X C0 in
    let D : U := total-type X C in
    let compare : E0 → E := comparison-from-constant-triangle extext B P cov-P alpha in
    let compare-sums : D0 → D := total-map X C0 C f in
    let split0 := equiv-dependent-shape-total-and-sum-over-realised-shape I Δ² C0 in
    let split := equiv-dependent-shape-total-and-sum-over-realised-shape I Δ² C in
    let commutes : (a : E0) → compare-sums (first split0 a) = first split (compare a) :=
      ind-dependent-shape-total I Δ² (\ _ → F0) (\ a → compare-sums (first split0 a) = first split (compare a))
        (\ _ _ → refl) in
    let square : Equiv-of-maps E0 E compare D0 D compare-sums :=
      (((first split0 , first split) , commutes) , (second split0 , second split)) in
    let z : E := shape-total-point I Δ² (\ q → P (alpha q)) p x in
    let leg-fiber : U := fib E0 E compare z in
    let sum-fiber : U := fib D0 D compare-sums (point p , x) in
    let transport-fiber : U := fib F0 (P (alpha p))
      (\ u → chosen-section-of-covariant-triangle extext B P cov-P alpha u p) x in
    equiv-comp leg-fiber sum-fiber transport-fiber
      (Equiv-of-fibers-Equiv-of-maps E0 E compare D0 D compare-sums square z)
      (inv-equiv transport-fiber sum-fiber (equiv-fib-total-map-fib-fiberwise X C0 C f (point p , x)))
```

### Contractibility over the horn

Over any point already in the horn, the horn leg fiber has a
canonical point and is a proposition. Its contractibility implies
the contractibility of the join and hence of the comparison fiber.

```rzk
#def is-contr-homotopy-join-is-contr-right
  ( L R : U)
  ( (center , contract) : is-contr R)
  : is-contr (homotopy-join L R)
  :=
    let Join : U := homotopy-join L R in
    let A : U := product L R in
    let left : A → L := \ w → first w in
    let right : A → R := \ w → second w in
    let l : L → Join := pushout-left A L R left right in
    let r : R → Join := pushout-right A L R left right in
    let glue := pushout-glue A L R left right in
    let base : Join := r center in
    let left-path : (x : L) → base = l x := \ x → rev Join (l x) base (glue (x , center)) in
    let right-path : (y : R) → base = r y := \ y → ap R Join center y r (contract y) in
    let coherent : (x : L) → (y : R) → (p : center = y) →
      concat Join base (l x) (r y) (left-path x) (glue (x , y)) = ap R Join center y r p :=
      \ x → ind-path R center
        (\ y p → concat Join base (l x) (r y) (left-path x) (glue (x , y)) = ap R Join center y r p)
        (left-inverse-concat Join (l x) base (glue (x , center))) in
    let C : Join → U := \ w → base = w in
    let path-case : (a : A) → transport-for-path-constructor Join C (l (left a)) (r (right a))
        (glue a) (left-path (left a)) = right-path (right a) :=
      \ (x , y) →
        let p := glue (x , y) in
        let Path : U := base = r y in
        let concat-glue : Path := concat Join base (l x) (r y) (left-path x) p in
        let compute-transport : transport-for-path-constructor Join C (l x) (r y) p (left-path x) = concat-glue :=
          ind-path Join (l x)
            (\ v q → transport-for-path-constructor Join C (l x) v q (left-path x) =
              concat Join base (l x) v (left-path x) q) refl (r y) p in
        concat Path (transport-for-path-constructor Join C (l x) (r y) p (left-path x))
          concat-glue (right-path y) compute-transport (coherent x y (contract y)) in
    ( base , ind-homotopy-pushout A L R left right C left-path right-path path-case)

#def is-contr-covariant-triangle-comparison-fiber-over-horn
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( alpha : Δ² → B)
  ( h : horn-dependent-shape-total B P alpha)
  : is-contr (fib (covariant-triangle-pushout extext B P cov-P alpha)
      (triangle-dependent-shape-total B P alpha) (compare-covariant-triangle-pushout extext B P cov-P alpha)
      (horn-to-triangle-dependent-shape-total B P alpha h))
  :=
    let Q : U := covariant-triangle-pushout extext B P cov-P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let incl : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    let z : T := incl h in
    let Left : U := fib (constant-triangle-total B P alpha) T
      (comparison-from-constant-triangle extext B P cov-P alpha) z in
    let Right : U := fib H T incl z in
    let contr-right : is-contr Right :=
      is-contr-is-inhabited-is-prop Right (is-prop-fiber-of-shape-total-horn-inclusion B P alpha z) (h , refl) in
    is-contr-equiv-is-contr'
      (fib Q T (compare-covariant-triangle-pushout extext B P cov-P alpha) z) (homotopy-join Left Right)
      (equiv-fiber-of-covariant-triangle-comparison-and-join extext B P cov-P alpha funext z)
      (is-contr-homotopy-join-is-contr-right Left Right contr-right)
```
