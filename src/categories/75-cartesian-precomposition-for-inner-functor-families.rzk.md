# Cartesian precomposition in inner functor families

Dependent arrows in an inner family form discrete types: they are
fibers of the projection on hom types. Over a fixed base triangle,
factorization through a fixed right edge is a fiber of dependent
composition, so its type is also discrete. The terminal
precomposition factorization then gives a contraction. Thus, when
the fiberwise functor family is inner, its chosen precomposition
edges are cartesian.

```rzk
#lang rzk-1

#def is-discrete-dependent-hom-in-inner-family
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( y : P b)
  : is-discrete (dhom B a b u P x y)
  :=
    let H : U := hom B a b in
    let D : H → U := \ v → dhom B a b v P x y in
    let E : U := hom (total-type B P) (a , x) (b , y) in
    let T : U := total-type H D in
    let p : E → H := \ k t → first (k t) in
    let q : T → H := projection-total-type H D in
    let split : Equiv E T := axiom-choice-dhom B a b P x y in
    let square : Equiv-of-maps E H p T H q :=
      (((first split , identity H) , \ _ → refl) , (second split , is-equiv-identity H)) in
    let F : U := fib E H p u in
    let G : U := fib T H q u in
    let e : Equiv F G := Equiv-of-fibers-Equiv-of-maps E H p T H q square u in
    let compare : Equiv (D u) F := equiv-comp (D u) G F
      (equiv-homotopy-fiber-strict-fiber H D u) (inv-equiv F G e) in
    equiv-preserve-discreteness extext (D u) F compare
      (is-discrete-homotopy-fiber-of-discrete-types extext E H
        (is-discrete-hom-is-segal (total-type B P) (is-segal-total-type-is-inner B P inner-P) (a , x) (b , y))
        (is-discrete-hom-is-segal B (is-segal-base-is-inner B P inner-P) a b) p u)

#def is-discrete-factorizations-through-fixed-edge-in-inner-family
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b c : B)
  ( u : hom B a b)
  ( v : hom B b c)
  ( w : hom B a c)
  ( base : hom2 B a b c u v w)
  ( x : P a)
  ( y : P b)
  ( z : P c)
  ( g : dhom B b c v P y z)
  ( h : dhom B a c w P x z)
  : is-discrete (Σ (f : dhom B a b u P x y) , dhom2 B a b c u v w base P x y z f g h)
  :=
    let A : U := dhom B a b u P x y in
    let D : U := dhom B a c w P x z in
    let triangles : A → D → U := \ f k → dhom2 B a b c u v w base P x y z f g k in
    let composed : (f : A) → is-contr (Σ (k : D) , triangles f k) := \ f →
      is-contr-dependent-composites-over-triangle B P inner-P a b c u v w base x y z f g in
    let m : A → D := \ f → first (first (composed f)) in
    let lift-path : (f : A) → (k : D) → (m f = k) → triangles f k :=
      \ f k p → transport D (triangles f) (m f) k p (second (first (composed f))) in
    let F : U := fib A D m h in
    let T : U := Σ (f : A) , triangles f h in
    let e : Equiv F T :=
      total-equiv-family-of-equiv A (\ f → m f = h) (\ f → triangles f h)
        (\ f → (lift-path f h , are-equiv-from-paths-is-contr-total D (m f) (triangles f) (lift-path f) (composed f) h)) in
    equiv-preserve-discreteness extext T F (inv-equiv F T e)
      (is-discrete-homotopy-fiber-of-discrete-types extext A D
        (is-discrete-dependent-hom-in-inner-family extext B P inner-P a b u x y)
        (is-discrete-dependent-hom-in-inner-family extext B P inner-P a c w x z) m h)

#def is-contr-discrete-type-with-final-object
  ( A : U)
  ( discrete-A : is-discrete A)
  ( z : A)
  ( terminal-z : is-final A z)
  : is-contr A
  :=
    (z , \ a → rev A a z
      (path-from-arrow-in-discrete A discrete-A a z (first (terminal-z a))))

#def has-cartesian-lifts-from-factorizations-over-raw-triangles
  ( B : U)
  ( Q : B → U)
  ( pull : (b c : B) → hom B b c → Q c → Q b)
  ( lift-edge : (b c : B) → (v : hom B b c) → (z : Q c) → dhom B b c v Q (pull b c v z) z)
  ( factor :
    (base : Δ² → B) →
    let a : B := precomposition-base-0 B base in
    let b : B := precomposition-base-1 B base in
    let c : B := precomposition-base-2 B base in
    let u : hom B a b := precomposition-base-left B base in
    let v : hom B b c := precomposition-base-right B base in
    let w : hom B a c := precomposition-base-diagonal B base in
    (x : Q a) → (z : Q c) → (h : dhom B a c w Q x z) →
    is-contr (Σ (f : dhom B a b u Q x (pull b c v z)) ,
      dhom2 B a b c u v w base Q x (pull b c v z) z f (lift-edge b c v z) h))
  : has-cartesian-lifts B Q
  :=
    \ b c v z → (pull b c v z , (lift-edge b c v z , \ a u w base x h → factor base x z h))

#section cartesian-precomposition-in-inner-family

#variable funext : FunExt
#variable extext : ExtExt
#variables B S : U
#variable P : B → U
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P

#def precomposition-target-family uses (B S P) : B → U := \ b → P b → S

#def is-contr-precomposition-factorizations-in-inner-family
  uses (funext extext B S P inner-P rezk-P lifts)
  ( seg-S : is-segal S)
  ( inner-Q : is-inner-family B precomposition-target-family)
  ( base : Δ² → B)
  ( h : functor-sections-on-diagonal B P base S)
  : is-contr (precomposition-factorizations funext extext B S P inner-P rezk-P lifts base h)
  :=
    let Q : B → U := precomposition-target-family in
    let a : B := precomposition-base-0 B base in
    let b : B := precomposition-base-1 B base in
    let c : B := precomposition-base-2 B base in
    let u : hom B a b := precomposition-base-left B base in
    let v : hom B b c := precomposition-base-right B base in
    let w : hom B a c := precomposition-base-diagonal B base in
    let y : Q b := \ x → h 1₂ (cocartesian-transport-in-family B P lifts b c v x) in
    let chosen := precomposition-boundary-edge funext extext B S P inner-P rezk-P lifts base h in
    let F : U := precomposition-factorizations funext extext B S P inner-P rezk-P lifts base h in
    let (center , terminal-center) := terminal-precomposition-factorization
      funext extext B S P inner-P rezk-P lifts base h seg-S in
    is-contr-discrete-type-with-final-object F
      (is-discrete-factorizations-through-fixed-edge-in-inner-family extext B Q inner-Q
        a b c u v w base (h 0₂) y (h 1₂) chosen (\ t → h t))
      center terminal-center

#def has-cartesian-lifts-fiberwise-functor-family-if-inner
  uses (funext extext B S P inner-P rezk-P lifts)
  ( seg-S : is-segal S)
  ( inner-Q : is-inner-family B precomposition-target-family)
  : has-cartesian-lifts B precomposition-target-family
  :=
    has-cartesian-lifts-from-factorizations-over-raw-triangles B precomposition-target-family
      (\ b c v g x → g (cocartesian-transport-in-family B P lifts b c v x))
      (lift-precomposition-by-cocartesian-transport funext extext B P inner-P rezk-P lifts S)
      (\ base _ _ h → is-contr-precomposition-factorizations-in-inner-family seg-S inner-Q base (\ t → h t))

#def has-cartesian-lifts-fiberwise-functor-family-from-exponentiability
  uses (funext extext B S P inner-P rezk-P lifts)
  ( seg-S : is-segal S)
  ( exponentiable-P : is-segal-exponentiable-family B P)
  : has-cartesian-lifts B precomposition-target-family
  :=
    let Q : B → U := precomposition-target-family in
    let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let inner-Q : is-inner-family B Q :=
      ( (seg-B , is-segal-total-type-from-relative-inner-horn-filling B Q seg-B (exponentiable-P S seg-S))
      , \ b → is-segal-function-type funext (P b) (\ _ → S) (\ _ → seg-S)) in
    has-cartesian-lifts-fiberwise-functor-family-if-inner seg-S inner-Q

#end cartesian-precomposition-in-inner-family
```
