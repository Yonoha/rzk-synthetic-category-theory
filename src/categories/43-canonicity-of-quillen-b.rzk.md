# Canonicity of the Quillen B comparison

The total type of the reflected family is one model of the
reflection of $A$. The equivalence to any other chosen reflection
is reconstructed by extension of maps and is compatible with
the two maps to the reflected base. The induced fiber equivalence
therefore does not depend on choosing the total type as that model.

In the total-type model an arrow $u(a)\to b$ gives a path from the
chosen reflected point of $a$ into the fiber at the image of $b$.
The map it induces agrees with first reflecting the relative slice
and then including it as the strict fiber. This identifies the
comparison with the arrow-based map in the statement of theorem B.

```rzk
#lang rzk-1

#def eq-functions-by-discrete-reflection
  ( funext : FunExt)
  ( A B C : U)
  ( eta : A → B)
  ( reflection : is-discrete-reflection A B eta)
  ( disc-C : is-discrete C)
  ( f g : B → C)
  ( h : (a : A) → f (eta a) = g (eta a))
  : f = g
  :=
    let r : (B → C) → (A → C) := \ k a → k (eta a) in
    section-is-equiv (f = g) (r f = r g) (ap (B → C) (A → C) f g r)
      (is-emb-is-equiv (B → C) (A → C) r (second reflection C disc-C) f g)
      (eq-htpy funext A (\ _ → C) (r f) (r g) h)

#def equiv-between-discrete-reflections
  ( funext : FunExt)
  ( A B C : U)
  ( eta : A → B)
  ( nu : A → C)
  ( reflect-B : is-discrete-reflection A B eta)
  ( reflect-C : is-discrete-reflection A C nu)
  : Σ (e : Equiv B C) , (a : A) → first e (eta a) = nu a
  :=
    let restrict-B : (B → C) → (A → C) := \ f a → f (eta a) in
    let restrict-C : (C → B) → (A → B) := \ f a → f (nu a) in
    let extend-B := second reflect-B C (first reflect-C) in
    let extend-C := second reflect-C B (first reflect-B) in
    let f := section-is-equiv (B → C) (A → C) restrict-B extend-B nu in
    let g := section-is-equiv (C → B) (A → B) restrict-C extend-C eta in
    let f-at : (a : A) → f (eta a) = nu a := \ a →
      ap (A → C) C (restrict-B f) nu (\ phi → phi a) (second (second extend-B) nu) in
    let g-at : (a : A) → g (nu a) = eta a := \ a →
      ap (A → B) B (restrict-C g) eta (\ phi → phi a) (second (second extend-C) eta) in
    let left : (b : B) → g (f b) = b := \ b →
      ap (B → B) B (\ x → g (f x)) (identity B) (\ phi → phi b)
        (eq-functions-by-discrete-reflection funext A B B eta reflect-B (first reflect-B)
          (\ x → g (f x)) (identity B) (\ a →
            concat B (g (f (eta a))) (g (nu a)) (eta a)
              (ap C B (f (eta a)) (nu a) g (f-at a)) (g-at a))) in
    let right : (c : C) → f (g c) = c := \ c →
      ap (C → C) C (\ x → f (g x)) (identity C) (\ phi → phi c)
        (eq-functions-by-discrete-reflection funext A C C nu reflect-C (first reflect-C)
          (\ x → f (g x)) (identity C) (\ a →
            concat C (f (g (nu a))) (f (eta a)) (nu a)
              (ap B C (g (nu a)) (eta a) f (g-at a)) (f-at a))) in
    ((f , ((g , left) , (g , right))) , f-at)

#def fiber-comparison-for-chosen-reflections
  ( funext : FunExt)
  ( A C D : U)
  ( Q : C → U)
  ( model : A → total-type C Q)
  ( other-model : A → D)
  ( reflect-model : is-discrete-reflection A (total-type C Q) model)
  ( reflect-other : is-discrete-reflection A D other-model)
  ( p : D → C)
  ( disc-C : is-discrete C)
  ( commute : (a : A) → p (other-model a) = first (model a))
  : (c : C) → Equiv (Q c) (fib D C p c)
  :=
    let E : U := total-type C Q in
    let pi : E → C := projection-total-type C Q in
    let (e , at-unit) := equiv-between-discrete-reflections funext A E D model other-model reflect-model reflect-other in
    let comparison-path : (z : E) → p (first e z) = pi z :=
      \ z → ap (E → C) C (\ x → p (first e x)) pi (\ H → H z)
        (eq-functions-by-discrete-reflection funext A E C model reflect-model disc-C
          (\ x → p (first e x)) pi
          (\ a → concat C (p (first e (model a))) (p (other-model a)) (pi (model a))
            (ap D C (first e (model a)) (other-model a) p (at-unit a)) (commute a))) in
    let square : map-of-maps E C pi D C p := ((first e , identity C) , comparison-path) in
    \ c → equiv-comp (Q c) (fib E C pi c) (fib D C p c)
      (equiv-fiber-of-first-projection C Q c)
      ( map-of-fibers-map-of-maps E C pi D C p square c
      , is-equiv-map-of-fibers-is-equiv-map-of-maps E C pi D C p square
          (second e) (is-equiv-identity C) c)

#def quillen-B-arrow-based-comparison
  ( A B C : U)
  ( disc-C : is-discrete C)
  ( u : A → B)
  ( eta : B → C)
  ( Q : C → U)
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( b : B)
  : comma-over A B u b → fib (total-type C Q) C (projection-total-type C Q) (eta b)
  :=
    \ (a , h) → (quillen-B-reflection-unit A B C u eta Q rho a ,
      discrete-base-path-of-image B C disc-C eta (u a) b h)

#def quillen-B-comparison-agrees-with-arrow-based-comparison
  ( A B C : U)
  ( disc-C : is-discrete C)
  ( u : A → B)
  ( eta : B → C)
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( b : B)
  ( k : comma-over A B u b)
  : first (reflected-comma-to-homotopy-fiber B C eta Q b) (rho b k)
    = quillen-B-arrow-based-comparison A B C disc-C u eta Q rho b k
  :=
    let E : U := total-type C Q in
    let F : U := fib E C (projection-total-type C Q) (eta b) in
    let (a , h) := k in
    let p := discrete-base-path-of-image B C disc-C eta (u a) b h in
    let initial : Q (eta (u a)) := rho (u a) (a , id-hom B (u a)) in
    let target : Q (eta b) := rho b (a , h) in
    let path : transport C Q (eta (u a)) (eta b) p initial = target :=
      dependent-arrow-computes-transport-in-discrete-family C Q disc-Q (eta (u a)) (eta b) p
        (\ t → eta (h t)) (discrete-base-path-of-image-arrow B C disc-C eta (u a) b h)
        initial target
        (\ t → rho (h t) (a , \ s → recOR (s ≤ t ↦ h s , t ≤ s ↦ h t))) in
    let e := reflected-comma-to-homotopy-fiber B C eta Q b in
    let z : F := quillen-B-arrow-based-comparison A B C disc-C u eta Q rho b k in
    let first-step : first e target = first e (first (inv-equiv (Q (eta b)) F e) z) :=
      ap (Q (eta b)) F target (transport C Q (eta (u a)) (eta b) p initial) (first e)
        (rev (Q (eta b)) (transport C Q (eta (u a)) (eta b) p initial) target path) in
    concat F (first e target) (first e (first (inv-equiv (Q (eta b)) F e) z)) z
      first-step (inv-equiv-cancel' (Q (eta b)) F e z)
```
