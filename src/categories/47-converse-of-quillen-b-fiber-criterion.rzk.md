# Quillen B: fiber comparisons imply equivalences on transitions

Consider given discrete reflections of the relative slices and
an induced map on the discrete reflections of the two categories.
A comparison to its homotopy fiber commutes with the slice unit
when it extends the usual map induced by the arrow of the comma
object. If these comparisons are equivalences, the transports
in the family of homotopy fibers induce equivalences on the
chosen reflected slices. The same argument gives the inverse
transport for relative coslices.

This proves the converse direction of the fiber criterion
independently of the small classifier used to construct the
forward direction.

```rzk
#lang rzk-1

#def is-discrete-homotopy-fiber-of-discrete-types
  ( extext : ExtExt)
  ( C D : U)
  ( disc-C : is-discrete C)
  ( disc-D : is-discrete D)
  ( p : C → D)
  ( d : D)
  : is-discrete (fib C D p d)
  :=
    is-discrete-total-type C (\ c → p c = d) disc-C
      (\ c → is-discrete-id-path-is-discrete extext D disc-D (p c) d)

#def slice-arrow-to-fiber-of-completed-map
  ( A B C D : U)
  ( disc-D : is-discrete D)
  ( u : A → B)
  ( eta-A : A → C)
  ( eta-B : B → D)
  ( p : C → D)
  ( natural : (a : A) → p (eta-A a) = eta-B (u a))
  ( b : B)
  : comma-over A B u b → fib C D p (eta-B b)
  :=
    \ (a , h) →
      ( eta-A a
      , concat D (p (eta-A a)) (eta-B (u a)) (eta-B b) (natural a)
        (discrete-base-path-of-image B D disc-D eta-B (u a) b h))

#def equiv-on-reflected-slice-from-fiber-comparisons
  ( extext : ExtExt)
  ( A B C D : U)
  ( seg-B : is-segal B)
  ( disc-C : is-discrete C)
  ( disc-D : is-discrete D)
  ( u : A → B)
  ( eta-A : A → C)
  ( eta-B : B → D)
  ( p : C → D)
  ( natural : (a : A) → p (eta-A a) = eta-B (u a))
  ( completion : B → U)
  ( rho : (b : B) → comma-over A B u b → completion b)
  ( comparison : (b : B) → Equiv (completion b) (fib C D p (eta-B b)))
  ( comparison-unit : (b : B) → (x : comma-over A B u b) →
    first (comparison b) (rho b x) = slice-arrow-to-fiber-of-completed-map A B C D disc-D u eta-A eta-B p natural b x)
  ( b d : B)
  ( ubd : hom B b d)
  : Σ (equiv : Equiv (completion b) (completion d)) ,
      (x : comma-over A B u b) →
        first equiv (rho b x) = rho d (push-comma-over A B seg-B u b d ubd x)
  :=
    let Q : D → U := fib C D p in
    let r := slice-arrow-to-fiber-of-completed-map A B C D disc-D u eta-A eta-B p natural in
    let (move , beta) := reflected-slice-transition A B D seg-B disc-D u eta-B Q
      (is-discrete-homotopy-fiber-of-discrete-types extext C D disc-C disc-D p) r b d ubd in
    let last := inv-equiv (completion d) (Q (eta-B d)) (comparison d) in
    let transition := equiv-triple-comp (completion b) (Q (eta-B b)) (Q (eta-B d)) (completion d)
      (comparison b) move last in
    ( transition
    , \ x →
      let y := push-comma-over A B seg-B u b d ubd x in
      let source' : Q (eta-B b) := first (comparison b) (rho b x) in
      let target' : Q (eta-B d) := first (comparison d) (rho d y) in
      let step : first move source' = target' :=
        concat (Q (eta-B d)) (first move source') (first move (r b x)) target'
          (ap (Q (eta-B b)) (Q (eta-B d)) source' (r b x) (first move) (comparison-unit b x))
          (concat (Q (eta-B d)) (first move (r b x)) (r d y) target'
            (beta x) (rev (Q (eta-B d)) target' (r d y) (comparison-unit d y))) in
      concat (completion d) (first transition (rho b x)) (first last target') (rho d y)
        (ap (Q (eta-B d)) (completion d) (first move source') target' (first last) step)
        (inv-equiv-cancel (completion d) (Q (eta-B d)) (comparison d) (rho d y)))

#def coslice-arrow-to-fiber-of-completed-map
  ( A B C D : U)
  ( disc-D : is-discrete D)
  ( u : A → B)
  ( eta-A : A → C)
  ( eta-B : B → D)
  ( p : C → D)
  ( natural : (a : A) → p (eta-A a) = eta-B (u a))
  ( b : B)
  : comma-under A B u b → fib C D p (eta-B b)
  :=
    \ (a , h) →
      ( eta-A a
      , concat D (p (eta-A a)) (eta-B (u a)) (eta-B b) (natural a)
        (rev D (eta-B b) (eta-B (u a)) (discrete-base-path-of-image B D disc-D eta-B b (u a) h)))

#def equiv-on-reflected-coslice-from-fiber-comparisons
  ( extext : ExtExt)
  ( A B C D : U)
  ( seg-B : is-segal B)
  ( disc-C : is-discrete C)
  ( disc-D : is-discrete D)
  ( u : A → B)
  ( eta-A : A → C)
  ( eta-B : B → D)
  ( p : C → D)
  ( natural : (a : A) → p (eta-A a) = eta-B (u a))
  ( completion : B → U)
  ( rho : (b : B) → comma-under A B u b → completion b)
  ( comparison : (b : B) → Equiv (completion b) (fib C D p (eta-B b)))
  ( comparison-unit : (b : B) → (x : comma-under A B u b) →
    first (comparison b) (rho b x) = coslice-arrow-to-fiber-of-completed-map A B C D disc-D u eta-A eta-B p natural b x)
  ( b d : B)
  ( ubd : hom B b d)
  : Σ (equiv : Equiv (completion d) (completion b)) ,
      (x : comma-under A B u d) →
        first equiv (rho d x) = rho b (pull-comma-under A B seg-B u b d ubd x)
  :=
    let Q : D → U := fib C D p in
    let r := coslice-arrow-to-fiber-of-completed-map A B C D disc-D u eta-A eta-B p natural in
    let (move , beta) := reflected-coslice-transition A B D seg-B disc-D u eta-B Q
      (is-discrete-homotopy-fiber-of-discrete-types extext C D disc-C disc-D p) r b d ubd in
    let last := inv-equiv (completion b) (Q (eta-B b)) (comparison b) in
    let transition := equiv-triple-comp (completion d) (Q (eta-B d)) (Q (eta-B b)) (completion b)
      (comparison d) move last in
    ( transition
    , \ x →
      let y := pull-comma-under A B seg-B u b d ubd x in
      let source' : Q (eta-B d) := first (comparison d) (rho d x) in
      let target' : Q (eta-B b) := first (comparison b) (rho b y) in
      let step : first move source' = target' :=
        concat (Q (eta-B b)) (first move source') (first move (r d x)) target'
          (ap (Q (eta-B d)) (Q (eta-B b)) source' (r d x) (first move) (comparison-unit d x))
          (concat (Q (eta-B b)) (first move (r d x)) (r b y) target'
            (beta x) (rev (Q (eta-B b)) target' (r b y) (comparison-unit b y))) in
      concat (completion b) (first transition (rho d x)) (first last target') (rho b y)
        (ap (Q (eta-B b)) (completion b) (first move source') target' (first last) step)
        (inv-equiv-cancel (completion b) (Q (eta-B b)) (comparison b) (rho b y)))

```
