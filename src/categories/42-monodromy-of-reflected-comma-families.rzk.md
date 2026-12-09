# Reflected comma monodromy and small classifiers

A dependent arrow in a discrete family over a path becomes a path
from the transported source to the target. Applying this to
relative comma transitions and their reflection maps shows that,
whenever the reflected family is realized on the reflected base,
the transition on reflected slices is the transport equivalence.
For coslices it is its inverse.

A family classified by a small discrete type descends along a
discrete reflection of the base. This construction uses the
ordinary mapping universal property into the classifier. Here
the classifier and the fiber reflection maps are data, as distinct
from an ambient universe of all animae.

```rzk
#lang rzk-1

#def dependent-arrow-computes-transport-in-discrete-family
  ( B : U)
  ( Q : B → U)
  ( disc-Q : (b : B) → is-discrete (Q b))
  ( b c : B)
  ( p : b = c)
  ( u : hom B b c)
  ( e : hom-eq B b c p = u)
  ( x : Q b)
  ( y : Q c)
  ( h : dhom B b c u Q x y)
  : transport B Q b c p x = y
  :=
    let k : hom (Q c) (transport B Q b c p x) y :=
      normalize-dependent-arrow-over-path B Q b c p x y
        (transport-rev (hom B b c) (\ v → dhom B b c v Q x y)
          (hom-eq B b c p) u e h) in
    section-is-equiv (transport B Q b c p x = y) (hom (Q c) (transport B Q b c p x) y)
      (hom-eq (Q c) (transport B Q b c p x) y) (disc-Q c (transport B Q b c p x) y) k

#def discrete-base-path-of-image
  ( B C : U)
  ( disc-C : is-discrete C)
  ( eta : B → C)
  ( b c : B)
  ( v : hom B b c)
  : eta b = eta c
  :=
    section-is-equiv (eta b = eta c) (hom C (eta b) (eta c))
      (hom-eq C (eta b) (eta c)) (disc-C (eta b) (eta c)) (\ t → eta (v t))

#def discrete-base-path-of-image-arrow
  ( B C : U)
  ( disc-C : is-discrete C)
  ( eta : B → C)
  ( b c : B)
  ( v : hom B b c)
  : hom-eq C (eta b) (eta c) (discrete-base-path-of-image B C disc-C eta b c v)
    =_{hom C (eta b) (eta c)} (\ t → eta (v t))
  := second (second (disc-C (eta b) (eta c))) (\ t → eta (v t))

#def reflected-slice-transition
  ( A B C : U)
  ( seg-B : is-segal B)
  ( disc-C : is-discrete C)
  ( u : A → B)
  ( eta : B → C)
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( b c : B)
  ( v : hom B b c)
  : Σ (f : Equiv (Q (eta b)) (Q (eta c))) ,
      (x : comma-over A B u b) →
        first f (rho b x) = rho c (push-comma-over A B seg-B u b c v x)
  :=
    let p : eta b = eta c := discrete-base-path-of-image B C disc-C eta b c v in
    let e := discrete-base-path-of-image-arrow B C disc-C eta b c v in
    ( equiv-transport C Q (eta b) (eta c) p
    , \ x → dependent-arrow-computes-transport-in-discrete-family C Q disc-Q (eta b) (eta c) p
        (\ t → eta (v t)) e (rho b x) (rho c (push-comma-over A B seg-B u b c v x))
        (\ t → rho (v t) (push-comma-over-arrow A B seg-B u b c v x t)))

#def reflected-coslice-transition
  ( A B C : U)
  ( seg-B : is-segal B)
  ( disc-C : is-discrete C)
  ( u : A → B)
  ( eta : B → C)
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  ( b c : B)
  ( v : hom B b c)
  : Σ (f : Equiv (Q (eta c)) (Q (eta b))) ,
      (x : comma-under A B u c) →
        first f (rho c x) = rho b (pull-comma-under A B seg-B u b c v x)
  :=
    let p : eta b = eta c := discrete-base-path-of-image B C disc-C eta b c v in
    let e := discrete-base-path-of-image-arrow B C disc-C eta b c v in
    let comp := equiv-transport C Q (eta b) (eta c) p in
    let inverse := inv-equiv (Q (eta b)) (Q (eta c)) comp in
    ( inverse
    , \ x →
      let y : Q (eta b) := rho b (pull-comma-under A B seg-B u b c v x) in
      let arrow :=
        dependent-arrow-computes-transport-in-discrete-family C Q disc-Q (eta b) (eta c) p
          (\ t → eta (v t)) e y (rho c x)
          (\ t → rho (v t) (pull-comma-under-arrow A B seg-B u b c v x t)) in
      concat (Q (eta b)) (first inverse (rho c x)) (first inverse (first comp y)) y
        (ap (Q (eta c)) (Q (eta b)) (rho c x) (first comp y) (first inverse)
          (rev (Q (eta c)) (first comp y) (rho c x) arrow))
        (inv-equiv-cancel (Q (eta b)) (Q (eta c)) comp y))

#def extend-small-discrete-classifier
  ( funext : FunExt)
  ( B C K : U)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  ( disc-K : is-discrete K)
  ( P : B → U)
  ( Q : K → U)
  ( q : B → K)
  ( rho : (b : B) → P b → Q (q b))
  ( reflect-P : (b : B) → is-discrete-reflection (P b) (Q (q b)) (rho b))
  : Σ (qbar : C → K) , Σ (r : (b : B) → P b → Q (qbar (eta b))) ,
      (b : B) → is-discrete-reflection (P b) (Q (qbar (eta b))) (r b)
  :=
    let precomp : (C → K) → (B → K) := \ k b → k (eta b) in
    let universal := second reflect-B K disc-K in
    let qbar := section-is-equiv (C → K) (B → K) precomp universal q in
    let beta : precomp qbar = q := second (second universal) q in
    let path : (b : B) → q b = qbar (eta b) := \ b →
      rev K (qbar (eta b)) (q b) (ap (B → K) K (precomp qbar) q (\ h → h b) beta) in
    ( qbar
    , ( \ b z → transport K Q (q b) (qbar (eta b)) (path b) (rho b z)
      , \ b → is-discrete-reflection-postcompose-transport funext (P b) K Q (q b) (qbar (eta b))
        (path b) (rho b) (reflect-P b)))
```
