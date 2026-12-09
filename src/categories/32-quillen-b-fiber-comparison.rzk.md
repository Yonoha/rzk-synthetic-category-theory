# Quillen's theorem B for a coherently reflected comma family

Given $u:A\to B$, the total type of the relative slices over $B$
also fibers over $A$, with fiber the coslice of $u(a)$. Inserting
identity arrows induces an equivalence on maps to any discrete
target, since the coslice has an initial object. In the dual
presentation we use relative coslices over $B$ and final objects of
slices over $A$.

Suppose that the reflections of the relative slices are supplied
coherently by a discrete family $Q$ on the discrete reflection
$B^{\mathrm{gp}}$ of $B$. This means a dependent family of reflection
maps, so it specifies maps along the entire shapes in the base.
The total type of $Q$ is then a discrete reflection of $A$. Its
projection agrees with $u$ on the two reflection units. The
comparison from the reflected slice at $b$ to the homotopy fiber of
this projection at the image of $b$ is an equivalence.

This is the fiber comparison of
[Cisinski–Cnossen–Walde, Theorem 13.4.5](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/descent-and-quillen-s-theorem-b/index.html)
when the coherent reflected family is given. In their proof it is
obtained from the transition equivalences using descent for animae.

```rzk
#lang rzk-1

#def equiv-fiber-of-first-projection
  ( A : U)
  ( P : A → U)
  ( a : A)
  : Equiv (P a) (fib (total-type A P) A (projection-total-type A P) a)
  :=
    let E : U := total-type A P in
    let F : U := fib E A (projection-total-type A P) a in
    let embed-fiber : P a → F := \ p → ((a , p) , refl) in
    let out : F → P a := \ ((x , p) , q) → transport A P x a q p in
    (embed-fiber , ((out , \ _ → refl) , (out , \ ((x , p) , q) →
      ind-path A x (\ y r → ((y , transport A P x y r p) , refl)
        =_{fib E A (projection-total-type A P) y} ((x , p) , r)) refl a q)))

#def over-comma-resolution
  ( A B : U)
  ( u : A → B)
  : A → total-type B (comma-over A B u)
  := \ a → (u a , (a , id-hom B (u a)))

#def is-equiv-precompose-over-comma-resolution
  ( funext : FunExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( S : U)
  ( disc-S : is-discrete S)
  : is-equiv (total-type B (comma-over A B u) → S) (A → S)
      (\ k a → k (over-comma-resolution A B u a))
  :=
    let E : U := total-type B (comma-over A B u) in
    let P : A → U := \ a → coslice B (u a) in
    let T : U := total-type A P in
    let swap : T → E := \ (a , (b , h)) → (b , (a , h)) in
    let back : E → T := \ (b , (a , h)) → (a , (b , h)) in
    let split : (E → S) → (T → S) := \ f t → f (swap t) in
    let D : U := (a : A) → P a → S in
    let evaluate : D → (A → S) := \ f a → f a (u a , id-hom B (u a)) in
    let choice-evaluation : (a : A) → Equiv (P a → S) S :=
      \ a →
        let i : P a := (u a , id-hom B (u a)) in
        let c : Equiv S (P a → S) :=
          (constant (P a) S ,
            is-weakly-contractible-has-initial-object funext (P a) i
              (is-initial-id-hom-is-segal B seg-B (u a)) S disc-S) in
        let inv : Equiv (P a → S) S := inv-equiv S (P a → S) c in
        (\ f → f i , is-equiv-homotopy (P a → S) S (\ f → f i) (first inv)
          (\ f → ap (P a → S) S f (constant (P a) S (first inv f)) (\ h → h i)
            (rev (P a → S) (constant (P a) S (first inv f)) f (inv-equiv-cancel' S (P a → S) c f)))
          (second inv)) in
    is-equiv-triple-comp (E → S) (T → S) D (A → S)
      split (is-equiv-precompose-with-equivalence funext T E S (swap , ((back , \ _ → refl) , (back , \ _ → refl))))
      (first (equiv-dependent-curry A P (\ _ _ → S))) (second (equiv-dependent-curry A P (\ _ _ → S)))
      evaluate (second (equiv-function-equiv-family funext A (\ a → P a → S) (\ _ → S) choice-evaluation))

#def quillen-B-reflection-unit
  ( A B C : U)
  ( u : A → B)
  ( eta : B → C)
  ( Q : C → U)
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  : A → total-type C Q
  := \ a → (eta (u a) , rho (u a) (a , id-hom B (u a)))

#def quillen-B-total-reflection
  ( funext : FunExt)
  ( A B C : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-over A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-over A B u b) (Q (eta b)) (rho b))
  : is-discrete-reflection A (total-type C Q) (quillen-B-reflection-unit A B C u eta Q rho)
  :=
    let P : B → U := comma-over A B u in
    let T : U := total-type B P in
    let E : U := total-type C Q in
    let r : T → E := \ (b , x) → (eta b , rho b x) in
    let reflection : is-discrete-reflection T E r :=
      is-discrete-reflection-total-type funext B C eta reflect-B P Q rho reflect-slice disc-Q in
    ( first reflection
    , \ S disc-S → is-equiv-comp (E → S) (T → S) (A → S)
      (\ k t → k (r t)) (second reflection S disc-S)
      (\ k a → k (over-comma-resolution A B u a))
      (is-equiv-precompose-over-comma-resolution funext A B seg-B u S disc-S))

#def under-comma-resolution
  ( A B : U)
  ( u : A → B)
  : A → total-type B (comma-under A B u)
  := \ a → (u a , (a , id-hom B (u a)))

#def is-equiv-precompose-under-comma-resolution
  ( funext : FunExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( S : U)
  ( disc-S : is-discrete S)
  : is-equiv (total-type B (comma-under A B u) → S) (A → S)
      (\ k a → k (under-comma-resolution A B u a))
  :=
    let E : U := total-type B (comma-under A B u) in
    let P : A → U := \ a → slice B (u a) in
    let T : U := total-type A P in
    let swap : T → E := \ (a , (b , h)) → (b , (a , h)) in
    let back : E → T := \ (b , (a , h)) → (a , (b , h)) in
    let split : (E → S) → (T → S) := \ f t → f (swap t) in
    let D : U := (a : A) → P a → S in
    let evaluate : D → (A → S) := \ f a → f a (u a , id-hom B (u a)) in
    let choice-evaluation : (a : A) → Equiv (P a → S) S :=
      \ a →
        let i : P a := (u a , id-hom B (u a)) in
        let c : Equiv S (P a → S) :=
          (constant (P a) S ,
            is-weakly-contractible-has-final-object funext (P a) i
              (is-final-id-hom-is-segal B seg-B (u a)) S disc-S) in
        let inv : Equiv (P a → S) S := inv-equiv S (P a → S) c in
        (\ f → f i , is-equiv-homotopy (P a → S) S (\ f → f i) (first inv)
          (\ f → ap (P a → S) S f (constant (P a) S (first inv f)) (\ h → h i)
            (rev (P a → S) (constant (P a) S (first inv f)) f (inv-equiv-cancel' S (P a → S) c f)))
          (second inv)) in
    is-equiv-triple-comp (E → S) (T → S) D (A → S)
      split (is-equiv-precompose-with-equivalence funext T E S (swap , ((back , \ _ → refl) , (back , \ _ → refl))))
      (first (equiv-dependent-curry A P (\ _ _ → S))) (second (equiv-dependent-curry A P (\ _ _ → S)))
      evaluate (second (equiv-function-equiv-family funext A (\ a → P a → S) (\ _ → S) choice-evaluation))

#def dual-quillen-B-reflection-unit
  ( A B C : U)
  ( u : A → B)
  ( eta : B → C)
  ( Q : C → U)
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  : A → total-type C Q
  := \ a → (eta (u a) , rho (u a) (a , id-hom B (u a)))

#def dual-quillen-B-total-reflection
  ( funext : FunExt)
  ( A B C : U)
  ( seg-B : is-segal B)
  ( u : A → B)
  ( eta : B → C)
  ( reflect-B : is-discrete-reflection B C eta)
  ( Q : C → U)
  ( disc-Q : (c : C) → is-discrete (Q c))
  ( rho : (b : B) → comma-under A B u b → Q (eta b))
  ( reflect-slice : (b : B) → is-discrete-reflection (comma-under A B u b) (Q (eta b)) (rho b))
  : is-discrete-reflection A (total-type C Q) (dual-quillen-B-reflection-unit A B C u eta Q rho)
  :=
    let P : B → U := comma-under A B u in
    let T : U := total-type B P in
    let E : U := total-type C Q in
    let r : T → E := \ (b , x) → (eta b , rho b x) in
    let reflection : is-discrete-reflection T E r :=
      is-discrete-reflection-total-type funext B C eta reflect-B P Q rho reflect-slice disc-Q in
    ( first reflection
    , \ S disc-S → is-equiv-comp (E → S) (T → S) (A → S)
      (\ k t → k (r t)) (second reflection S disc-S)
      (\ k a → k (under-comma-resolution A B u a))
      (is-equiv-precompose-under-comma-resolution funext A B seg-B u S disc-S))

#def reflected-comma-to-homotopy-fiber
  ( B C : U)
  ( eta : B → C)
  ( Q : C → U)
  ( b : B)
  : Equiv (Q (eta b))
      (fib (total-type C Q) C (projection-total-type C Q) (eta b))
  := equiv-fiber-of-first-projection C Q (eta b)
```
