# Pullbacks of realised shape totals

A realised dependent shape total is equivalent to a dependent sum over the
realised shape. The equivalence preserves the shape coordinate. This gives a
presentation in which restriction from a triangle to its inner horn is
ordinary base change.

```rzk
#lang rzk-1

#data realised-shape (I : CUBE) (phi : I → TOPE) :=
  realised-shape-point (p : phi)

#def equiv-maps-from-realised-shape
  ( funext : FunExt)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( S : U)
  : Equiv (realised-shape I phi → S) ((p : phi) → S)
  :=
    let X : U := realised-shape I phi in
    let F : U := (p : phi) → S in
    let evaluate : (X → S) → F := \ g p → g (realised-shape-point I phi p) in
    let assemble : F → X → S := rec-realised-shape I phi S in
    ( evaluate
    , ( (assemble , \ g → eq-htpy funext X (\ _ → S) (assemble (evaluate g)) g
          (ind-realised-shape I phi (\ x → assemble (evaluate g) x = g x) (\ _ → refl)))
      , (assemble , \ _ → refl)))

#def realised-shape-family
  ( I : CUBE)
  ( phi : I → TOPE)
  ( F : phi → U)
  : realised-shape I phi → U
  := rec-realised-shape I phi U F

#def equiv-dependent-shape-total-and-sum-over-realised-shape
  ( I : CUBE)
  ( phi : I → TOPE)
  ( F : realised-shape I phi → U)
  : Equiv (dependent-shape-total I phi (\ p → F (realised-shape-point I phi p)))
      (total-type (realised-shape I phi) F)
  :=
    let X : U := realised-shape I phi in
    let point : phi → X := realised-shape-point I phi in
    let E : U := dependent-shape-total I phi (\ p → F (point p)) in
    let D : U := total-type X F in
    let split : E → D := rec-dependent-shape-total I phi (\ p → F (point p)) D
      (\ p x → (point p , x)) in
    let combine-over : (p : X) → F p → E := ind-realised-shape I phi
      (\ p → F p → E) (shape-total-point I phi (\ p → F (point p))) in
    let combine : D → E := \ (p , x) → combine-over p x in
    let retract : (z : E) → combine (split z) = z :=
      ind-dependent-shape-total I phi (\ p → F (point p)) (\ z → combine (split z) = z)
        (\ _ _ → refl) in
    let section-over : (p : X) → (x : F p) → split (combine-over p x) = (p , x) :=
      ind-realised-shape I phi (\ p → (x : F p) → split (combine-over p x) = (p , x))
        (\ _ _ → refl) in
    (split , ((combine , retract) , (combine , \ (p , x) → section-over p x)))

#def realised-triangle : U := realised-shape (2 × 2) Δ²

#def realised-inner-horn : U := realised-shape (2 × 2) Λ²₁

#def realised-inner-horn-inclusion : realised-inner-horn → realised-triangle :=
  rec-realised-shape (2 × 2) Λ²₁ realised-triangle (realised-shape-point (2 × 2) Δ²)

#def equiv-of-horn-inclusion-on-shape-totals-and-dependent-sums
  ( B : U)
  ( P : B → U)
  ( alpha : Δ² → B)
  : Equiv-of-maps
      (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
      (horn-to-triangle-dependent-shape-total B P alpha)
      (total-type realised-inner-horn
        (\ p → realised-shape-family (2 × 2) Δ² (\ q → P (alpha q)) (realised-inner-horn-inclusion p)))
      (total-type realised-triangle (realised-shape-family (2 × 2) Δ² (\ p → P (alpha p))))
      (pullback-comparison-map realised-inner-horn realised-triangle realised-inner-horn-inclusion
        (realised-shape-family (2 × 2) Δ² (\ p → P (alpha p))))
  :=
    let F : realised-triangle → U := realised-shape-family (2 × 2) Δ² (\ p → P (alpha p)) in
    let horn-equiv := equiv-dependent-shape-total-and-sum-over-realised-shape (2 × 2) Λ²₁
      (\ p → F (realised-inner-horn-inclusion p)) in
    let triangle-equiv := equiv-dependent-shape-total-and-sum-over-realised-shape (2 × 2) Δ² F in
    let include := horn-to-triangle-dependent-shape-total B P alpha in
    let pullback-map :=
      pullback-comparison-map realised-inner-horn realised-triangle realised-inner-horn-inclusion F in
    let commutes := ind-dependent-shape-total (2 × 2) Λ²₁ (\ p → P (alpha p))
      (\ z → pullback-map (first horn-equiv z) = first triangle-equiv (include z))
      (\ _ _ → refl) in
    (((first horn-equiv , first triangle-equiv) , commutes) , (second horn-equiv , second triangle-equiv))
```

## Fibers of the horn inclusion

The equivalence above identifies a horizontal homotopy fiber with the
corresponding homotopy fiber of the inclusion of realised shapes. Its
base point is the shape coordinate of the original base point.

```rzk
#def project-triangle-dependent-shape-total
  ( B : U)
  ( P : B → U)
  ( alpha : Δ² → B)
  ( z : triangle-dependent-shape-total B P alpha)
  : realised-triangle
  := first (second (first (first (equiv-of-horn-inclusion-on-shape-totals-and-dependent-sums B P alpha))) z)

#def equiv-fiber-of-shape-total-horn-inclusion
  ( B : U)
  ( P : B → U)
  ( alpha : Δ² → B)
  ( z : triangle-dependent-shape-total B P alpha)
  : Equiv (fib (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
        (horn-to-triangle-dependent-shape-total B P alpha) z)
      (fib realised-inner-horn realised-triangle realised-inner-horn-inclusion
        (project-triangle-dependent-shape-total B P alpha z))
  :=
    let F : realised-triangle → U := realised-shape-family (2 × 2) Δ² (\ p → P (alpha p)) in
    let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let incl : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    let H' : U := total-type realised-inner-horn (\ p → F (realised-inner-horn-inclusion p)) in
    let T' : U := total-type realised-triangle F in
    let incl' : H' → T' :=
      pullback-comparison-map realised-inner-horn realised-triangle realised-inner-horn-inclusion F in
    let square := equiv-of-horn-inclusion-on-shape-totals-and-dependent-sums B P alpha in
    let split-z : T' := second (first (first square)) z in
    equiv-comp (fib H T incl z) (fib H' T' incl' split-z)
      (fib realised-inner-horn realised-triangle realised-inner-horn-inclusion
        (project-triangle-dependent-shape-total B P alpha z))
      (Equiv-of-fibers-Equiv-of-maps H T incl H' T' incl' square z)
      (equiv-pullback-comparison-fiber realised-inner-horn realised-triangle realised-inner-horn-inclusion F split-z)
```

## The covariant comparison is a pullback

The fiber equivalences at the two rows of the comparison square of
[§63](63-covariant-triangle-gluing.rzk.md) are compatible with its map
on horizontal fibers. On the canonical point of a fiber, both maps
project to the same shape point with the reflexivity path. Fiber
induction gives compatibility on arbitrary paths. Hence the map on
horizontal fibers is an equivalence, and so is the gap map.

```rzk
#section pullback-of-covariant-triangle-comparison

#variable extext : ExtExt
#variable B : U
#variable P : B → U
#variable cov-P : is-covariant B P
#variable alpha : Δ² → B

#def covariant-triangle-square-commutes uses (extext B P cov-P alpha)
  ( z : constant-horn-total B P alpha)
  : horn-to-triangle-dependent-shape-total B P alpha (comparison-from-constant-horn extext B P cov-P alpha z)
    = comparison-from-constant-triangle extext B P cov-P alpha (constant-horn-to-triangle B P alpha z)
  :=
    rev (triangle-dependent-shape-total B P alpha)
      (comparison-from-constant-triangle extext B P cov-P alpha (constant-horn-to-triangle B P alpha z))
      (horn-to-triangle-dependent-shape-total B P alpha (comparison-from-constant-horn extext B P cov-P alpha z))
      (constant-triangle-comparison-commutes extext B P cov-P alpha z)

#def covariant-triangle-map-on-horn-inclusion-fibers uses (extext B P cov-P alpha)
  ( z : constant-triangle-total B P alpha)
  : fib (constant-horn-total B P alpha) (constant-triangle-total B P alpha)
      (constant-horn-to-triangle B P alpha) z →
    fib (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
      (horn-to-triangle-dependent-shape-total B P alpha) (comparison-from-constant-triangle extext B P cov-P alpha z)
  :=
    map-vertical-fibs-comm-square
      (triangle-dependent-shape-total B P alpha)
      (horn-dependent-shape-total B P alpha) (horn-to-triangle-dependent-shape-total B P alpha)
      (constant-triangle-total B P alpha) (comparison-from-constant-triangle extext B P cov-P alpha)
      (constant-horn-total B P alpha) (comparison-from-constant-horn extext B P cov-P alpha)
      (constant-horn-to-triangle B P alpha) covariant-triangle-square-commutes z

#def is-equiv-covariant-triangle-map-on-horn-inclusion-fibers uses (extext B P cov-P alpha)
  ( z : constant-triangle-total B P alpha)
  : is-equiv
      (fib (constant-horn-total B P alpha) (constant-triangle-total B P alpha)
        (constant-horn-to-triangle B P alpha) z)
      (fib (horn-dependent-shape-total B P alpha) (triangle-dependent-shape-total B P alpha)
        (horn-to-triangle-dependent-shape-total B P alpha) (comparison-from-constant-triangle extext B P cov-P alpha z))
      (covariant-triangle-map-on-horn-inclusion-fibers z)
  :=
    let F0 : U := initial-covariant-triangle-fiber B P alpha in
    let P0 : B → U := \ _ → F0 in
    let H0 : U := constant-horn-total B P alpha in
    let T0 : U := constant-triangle-total B P alpha in
    let incl0 : H0 → T0 := constant-horn-to-triangle B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let incl : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    let compare : T0 → T := comparison-from-constant-triangle extext B P cov-P alpha in
    let proj0 : T0 → realised-triangle := project-triangle-dependent-shape-total B P0 alpha in
    let proj : T → realised-triangle := project-triangle-dependent-shape-total B P alpha in
    let base-fiber : realised-triangle → U :=
      fib realised-inner-horn realised-triangle realised-inner-horn-inclusion in
    let agreement : (w : T0) → proj0 w = proj (compare w) :=
      ind-dependent-shape-total (2 × 2) Δ² (\ _ → F0)
        (\ w → proj0 w = proj (compare w)) (\ _ _ → refl) in
    let F : T0 → U := \ w → fib H0 T0 incl0 w in
    let G : T0 → U := \ w → fib H T incl (compare w) in
    let project0 : (w : T0) → F w → base-fiber (proj (compare w)) := \ w h →
      transport realised-triangle base-fiber (proj0 w) (proj (compare w)) (agreement w)
        (first (equiv-fiber-of-shape-total-horn-inclusion B P0 alpha w) h) in
    let project : (w : T0) → G w → base-fiber (proj (compare w)) := \ w →
      first (equiv-fiber-of-shape-total-horn-inclusion B P alpha (compare w)) in
    let homotopy-projections : (w : T0) → (h : F w) →
      project w (covariant-triangle-map-on-horn-inclusion-fibers w h) = project0 w h :=
        ind-fib H0 T0 incl0
          (\ w h → project w (covariant-triangle-map-on-horn-inclusion-fibers w h) = project0 w h)
          (ind-dependent-shape-total (2 × 2) Λ²₁ (\ _ → F0)
            (\ h → project (incl0 h) (covariant-triangle-map-on-horn-inclusion-fibers (incl0 h) (h , refl))
              = project0 (incl0 h) (h , refl)) (\ _ _ → refl)) in
    let projected-fiber : U := base-fiber (proj (compare z)) in
    let original-fiber : U := base-fiber (proj0 z) in
    let equiv-project0 : is-equiv (F z) projected-fiber (project0 z) :=
      is-equiv-comp (F z) original-fiber projected-fiber
        (first (equiv-fiber-of-shape-total-horn-inclusion B P0 alpha z))
        (second (equiv-fiber-of-shape-total-horn-inclusion B P0 alpha z))
        (transport realised-triangle base-fiber (proj0 z) (proj (compare z)) (agreement z))
        (is-equiv-transport realised-triangle base-fiber (proj0 z) (proj (compare z)) (agreement z)) in
    let induced := covariant-triangle-map-on-horn-inclusion-fibers z in
    is-equiv-right-factor (F z) (G z) projected-fiber induced (project z)
      (second (equiv-fiber-of-shape-total-horn-inclusion B P alpha (compare z)))
      (is-equiv-homotopy (F z) projected-fiber (\ h → project z (induced h)) (project0 z)
        (homotopy-projections z) equiv-project0)

#def is-pullback-covariant-triangle-comparison uses (extext B P cov-P alpha)
  : is-equiv
      (constant-horn-total B P alpha)
      (relative-product (triangle-dependent-shape-total B P alpha)
        (horn-dependent-shape-total B P alpha) (horn-to-triangle-dependent-shape-total B P alpha)
        (constant-triangle-total B P alpha) (comparison-from-constant-triangle extext B P cov-P alpha))
      (gap-map-comm-square
        (triangle-dependent-shape-total B P alpha)
        (horn-dependent-shape-total B P alpha) (horn-to-triangle-dependent-shape-total B P alpha)
        (constant-triangle-total B P alpha) (comparison-from-constant-triangle extext B P cov-P alpha)
        (constant-horn-total B P alpha) (comparison-from-constant-horn extext B P cov-P alpha)
        (constant-horn-to-triangle B P alpha) covariant-triangle-square-commutes)
  :=
    let H0 : U := constant-horn-total B P alpha in
    let T0 : U := constant-triangle-total B P alpha in
    let H : U := horn-dependent-shape-total B P alpha in
    let T : U := triangle-dependent-shape-total B P alpha in
    let incl0 : H0 → T0 := constant-horn-to-triangle B P alpha in
    let incl : H → T := horn-to-triangle-dependent-shape-total B P alpha in
    let compare-H : H0 → H := comparison-from-constant-horn extext B P cov-P alpha in
    let compare-T : T0 → T := comparison-from-constant-triangle extext B P cov-P alpha in
    let Pullback : U := relative-product T H incl T0 compare-T in
    let gap : H0 → Pullback :=
      gap-map-comm-square T H incl T0 compare-T H0 compare-H incl0 covariant-triangle-square-commutes in
    is-equiv-is-contr-map H0 Pullback gap (\ ((h , z) , q) →
      let F : U := fib H0 T0 incl0 z in
      let G : U := fib H T incl (compare-T z) in
      let f : F → G := covariant-triangle-map-on-horn-inclusion-fibers z in
      is-contr-equiv-is-contr' (fib H0 Pullback gap ((h , z) , q)) (fib F G f (h , q))
        (equiv-fib-vertical-fibs-tot-fib-comm-square T H incl T0 compare-T
          H0 compare-H incl0 covariant-triangle-square-commutes h z q)
        (is-contr-map-is-equiv F G f (is-equiv-covariant-triangle-map-on-horn-inclusion-fibers z) (h , q)))

#end pullback-of-covariant-triangle-comparison
```
