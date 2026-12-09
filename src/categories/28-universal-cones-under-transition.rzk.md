# Fiber cones under cartesian and cocartesian transport

The chosen lifts of a base arrow define transition maps on objects,
diagrams, and cones. Evaluating the same family of lifts on every
point of a cone gives a square, whose two triangles share its diagonal.

If the transported cone is limiting, then the original cone has
contractible factorization spaces over that base arrow. The first
tetrahedron passes from the transported diagram to the original
diagram, using its cartesian lift. The second passes from the
transported vertex to the original vertex, using the cartesian lift
of the vertex. The cocartesian proof uses the transported colimit.

```rzk
#lang rzk-1

#section cartesian-transition

#variables I B : U
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable lifts : has-cartesian-lifts B P
#variables a b : B
#variable u : hom B a b

#def cartesian-transition uses (B P lifts a b u)
  : P b → P a
  := \ y → first (lifts a b u y)

#def cartesian-transition-arrow uses (B P lifts a b u)
  ( y : P b)
  : dhom B a b u P (cartesian-transition y) y
  := first (second (lifts a b u y))

#variable D : I → P b
#variable z : P b
#variable lambda : family-cone I (P b) D z

#def cartesian-transition-diagram uses (B P lifts a b u D)
  : I → P a
  := \ i → cartesian-transition (D i)

#def cartesian-transition-cone uses (B P lifts a b u D z lambda)
  : family-cone I (P a) cartesian-transition-diagram (cartesian-transition z)
  := \ s i → cartesian-transition (lambda s i)

#def is-contr-cartesian-cone-factorization-over-arrow
  uses (B P funext extext inner-P lifts a b u D z lambda)
  ( preserved : is-final (cone I (P a) cartesian-transition-diagram)
    (cartesian-transition z , cartesian-transition-cone))
  ( x : P a)
  ( h : dhom (I → B) (constant I B a) (constant I B b) (\ t i → u t)
    (dependent-diagram-family I B P) (constant I (P a) x) D)
  : is-contr
      (Σ (m : dhom B a b u P x z) ,
        dhom2 (I → B) (constant I B a) (constant I B b) (constant I B b)
          (\ t i → u t) (id-hom (I → B) (constant I B b)) (\ t i → u t) (\ (t , s) i → u t)
          (dependent-diagram-family I B P) (constant I (P a) x) (constant I (P b) z) D
          (\ t i → m t) lambda h)
  :=
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    let inner-Q : is-inner-family X Q := is-inner-dependent-diagram-family funext I B P inner-P in
    let A : X := constant I B a in
    let V : X := constant I B b in
    let U-arrow : hom X A V := \ t i → u t in
    let pulled-z : P a := cartesian-transition z in
    let pulled-D : Q A := cartesian-transition-diagram in
    let pulled-cone : family-cone I (P a) pulled-D pulled-z := cartesian-transition-cone in
    let cross : dhom X A V U-arrow Q (constant I (P a) pulled-z) D :=
      \ t i → cartesian-transition-arrow (lambda t i) t in
    let diagram-lift : dhom X A V U-arrow Q pulled-D D := \ t i → cartesian-transition-arrow (D i) t in
    let vertex-lift : dhom B a b u P pulled-z z := cartesian-transition-arrow z in
    let H : U := hom (P a) x pulled-z in
    let F : U := family-cone I (P a) pulled-D x in
    let const-H : H → hom (I → P a) (constant I (P a) x) (constant I (P a) pulled-z) :=
      constant-nat-trans I (P a) x pulled-z in
    let relate : H → F → U := \ l r →
      hom2 (I → P a) (constant I (P a) x) (constant I (P a) pulled-z) pulled-D (const-H l) pulled-cone r in
    let from-H : (l : H) → is-contr (Σ (r : F) , relate l r) :=
      \ l → is-segal-function-type funext I (\ _ → P a) (\ _ → second inner-P a)
        (constant I (P a) x) (constant I (P a) pulled-z) pulled-D (const-H l) pulled-cone in
    let from-F : (r : F) → is-contr (Σ (l : H) , relate l r) := \ r →
      is-contr-equiv-is-contr
        (hom (cone I (P a) pulled-D) (x , r) (pulled-z , pulled-cone))
        (Σ (l : H) , relate l r)
        (equiv-hom-cone-to-triangles funext I (P a) (second inner-P a) pulled-D x pulled-z r pulled-cone)
        (preserved (x , r)) in
    let lift-is-cartesian : is-cartesian-arrow X A V U-arrow Q pulled-D D diagram-lift :=
      second (second (has-cartesian-lifts-dependent-diagram-family funext I B P lifts A V U-arrow D)) in
    let diagonal-factors :=
      is-contr-source-pasting-from-right X Q (\ ((t , s) , r) i → u r) extext inner-Q
        (constant I (P a) x) (constant I (P a) pulled-z) pulled-D D
        h pulled-cone cross diagram-lift (\ (t , s) i → cartesian-transition-arrow (lambda t i) s)
        H F (\ l t i → l t) (\ r → r) relate (\ _ _ k → k) from-H from-F
        (lift-is-cartesian A (id-hom X A) U-arrow (\ (t , s) i → u s) (constant I (P a) x) h) in
    let M : U := dhom B a b u P x z in
    let bridge : H → M → U := \ l r →
      dhom2 B a a b (id-hom B a) u u (\ (t , s) → u s) P x pulled-z z l vertex-lift r in
    is-contr-source-pasting-from-left X Q (\ ((t , s) , r) i → u s) extext inner-Q
      (constant I (P a) x) (constant I (P a) pulled-z) (constant I (P b) z) D
      h (\ t i → vertex-lift t) cross lambda (\ (t , s) i → cartesian-transition-arrow (lambda s i) t)
      H M (\ l t i → l t) (\ r t i → r t) bridge (\ _ _ k ts i → k ts)
      (\ l → is-contr-dependent-composites-over-triangle B P inner-P a a b (id-hom B a) u u
        (\ (t , s) → u s) x pulled-z z l vertex-lift)
      (\ r → second (second (lifts a b u z)) a (id-hom B a) u (\ (t , s) → u s) x r)
      diagonal-factors

#end cartesian-transition

#section cocartesian-transition

#variables I B : U
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable lifts : has-cocartesian-lifts B P
#variables a b : B
#variable u : hom B a b

#def cocartesian-transition uses (B P lifts a b u)
  : P a → P b
  := \ y → first (lifts a b u y)

#def cocartesian-transition-arrow uses (B P lifts a b u)
  ( y : P a)
  : dhom B a b u P y (cocartesian-transition y)
  := first (second (lifts a b u y))

#variable D : I → P a
#variable z : P a
#variable lambda : family-cocone I (P a) D z

#def cocartesian-transition-diagram uses (B P lifts a b u D)
  : I → P b
  := \ i → cocartesian-transition (D i)

#def cocartesian-transition-cocone uses (B P lifts a b u D z lambda)
  : family-cocone I (P b) cocartesian-transition-diagram (cocartesian-transition z)
  := \ s i → cocartesian-transition (lambda s i)

#def is-contr-cocartesian-cocone-factorization-over-arrow
  uses (B P funext extext inner-P lifts a b u D z lambda)
  ( preserved : is-initial (cocone I (P b) cocartesian-transition-diagram)
    (cocartesian-transition z , cocartesian-transition-cocone))
  ( x : P b)
  ( h : dhom (I → B) (constant I B a) (constant I B b) (\ t i → u t)
    (dependent-diagram-family I B P) D (constant I (P b) x))
  : is-contr
      (Σ (m : dhom B a b u P z x) ,
        dhom2 (I → B) (constant I B a) (constant I B a) (constant I B b)
          (id-hom (I → B) (constant I B a)) (\ t i → u t) (\ t i → u t) (\ (t , s) i → u s)
          (dependent-diagram-family I B P) D (constant I (P a) z) (constant I (P b) x)
          lambda (\ t i → m t) h)
  :=
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    let inner-Q : is-inner-family X Q := is-inner-dependent-diagram-family funext I B P inner-P in
    let A : X := constant I B a in
    let V : X := constant I B b in
    let U-arrow : hom X A V := \ t i → u t in
    let pushed-z : P b := cocartesian-transition z in
    let pushed-D : Q V := cocartesian-transition-diagram in
    let pushed-cocone : family-cocone I (P b) pushed-D pushed-z := cocartesian-transition-cocone in
    let cross : dhom X A V U-arrow Q D (constant I (P b) pushed-z) :=
      \ t i → cocartesian-transition-arrow (lambda t i) t in
    let diagram-lift : dhom X A V U-arrow Q D pushed-D := \ t i → cocartesian-transition-arrow (D i) t in
    let vertex-lift : dhom B a b u P z pushed-z := cocartesian-transition-arrow z in
    let H : U := hom (P b) pushed-z x in
    let F : U := family-cocone I (P b) pushed-D x in
    let const-H : H → hom (I → P b) (constant I (P b) pushed-z) (constant I (P b) x) :=
      constant-nat-trans I (P b) pushed-z x in
    let relate : F → H → U := \ l r →
      hom2 (I → P b) pushed-D (constant I (P b) pushed-z) (constant I (P b) x) pushed-cocone (const-H r) l in
    let from-H : (r : H) → is-contr (Σ (l : F) , relate l r) :=
      \ r → is-segal-function-type funext I (\ _ → P b) (\ _ → second inner-P b)
        pushed-D (constant I (P b) pushed-z) (constant I (P b) x) pushed-cocone (const-H r) in
    let from-F : (l : F) → is-contr (Σ (r : H) , relate l r) := \ l →
      is-contr-equiv-is-contr
        (hom (cocone I (P b) pushed-D) (pushed-z , pushed-cocone) (x , l))
        (Σ (r : H) , relate l r)
        (equiv-hom-cocone-to-triangles funext I (P b) (second inner-P b) pushed-D pushed-z x pushed-cocone l)
        (preserved (x , l)) in
    let lift-is-cocartesian : is-cocartesian-arrow X A V U-arrow Q D pushed-D diagram-lift :=
      second (second (has-cocartesian-lifts-dependent-diagram-family funext I B P lifts A V U-arrow D)) in
    let diagonal-factors :=
      is-contr-target-pasting-from-left X Q (\ ((t , s) , r) i → u t) extext inner-Q
        D pushed-D (constant I (P b) pushed-z) (constant I (P b) x)
        diagram-lift cross h pushed-cocone (\ (t , s) i → cocartesian-transition-arrow (lambda s i) t)
        F H (\ l → l) (\ r t i → r t) relate (\ _ _ k → k) from-F from-H
        (lift-is-cocartesian V (id-hom X V) U-arrow (\ (t , s) i → u t) (constant I (P b) x) h) in
    let M : U := dhom B a b u P z x in
    let bridge : M → H → U := \ l r →
      dhom2 B a b b u (id-hom B b) u (\ (t , s) → u t) P z pushed-z x vertex-lift r l in
    is-contr-target-pasting-from-right X Q (\ ((t , s) , r) i → u s) extext inner-Q
      D (constant I (P a) z) (constant I (P b) pushed-z) (constant I (P b) x)
      lambda cross h (\ t i → vertex-lift t) (\ (t , s) i → cocartesian-transition-arrow (lambda t i) s)
      M H (\ l t i → l t) (\ r t i → r t) bridge (\ _ _ k ts i → k ts)
      (\ l → second (second (lifts a b u z)) b (id-hom B b) u (\ (t , s) → u t) x l)
      (\ r → is-contr-dependent-composites-over-triangle B P inner-P a b b u (id-hom B b) u
        (\ (t , s) → u t) z pushed-z x vertex-lift r)
      diagonal-factors

#end cocartesian-transition
```
