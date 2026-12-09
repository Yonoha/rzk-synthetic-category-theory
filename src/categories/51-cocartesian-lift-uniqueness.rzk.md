# Uniqueness of cocartesian lifts

Two cocartesian lifts of the same arrow from the same source have a
canonical vertical comparison. To show that one comparison reverses
the other, paste their factorization triangles and use uniqueness of
factorization through the original lift. Rezk completeness of the
target fiber turns the vertical isomorphism into a path of targets.
The factorization triangle identifies the two edges after transport
along that path. This gives contractible choices of cocartesian lifts.

```rzk
#lang rzk-1

#def is-prop-is-cocartesian-arrow
  ( funext : FunExt)
  ( B : U)
  ( P : B → U)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( y : P b)
  ( f : dhom B a b u P x y)
  : is-prop (is-cocartesian-arrow B a b u P x y f)
  :=
    is-prop-fiberwise-prop6 funext B
      (hom B b) (\ c _ → hom B a c)
      (\ c v w → hom2 B a b c u v w)
      (\ c _ _ _ → P c)
      (\ c _ w _ z → dhom B a c w P x z)
      (\ c v w sigma z h → is-contr
        (Σ (g : dhom B b c v P y z) , dhom2 B a b c u v w sigma P x y z f g h))
      (\ c v w sigma z h → is-prop-is-contr-itself (weakfunext-funext funext)
        (Σ (g : dhom B b c v P y z) , dhom2 B a b c u v w sigma P x y z f g h))

#def retraction-of-cocartesian-comparison
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( y z : P b)
  ( seg-F : is-segal (P b))
  ( f : dhom B a b u P x y)
  ( g : dhom B a b u P x z)
  ( f-cocart : is-cocartesian-arrow B a b u P x y f)
  ( h : hom (P b) y z)
  ( k : hom (P b) z y)
  ( F : dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y z f h g)
  ( G : dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x z y g k f)
  : has-retraction-arrow (P b) seg-F y z h k
  :=
    let j : hom (P b) y y := comp-is-segal (P b) seg-F y z y h k in
    let T : hom2 (P b) y z y h k j := witness-comp-is-segal (P b) seg-F y z y h k in
    let base : Δ³ → B := \ ((t , _) , _) → u t in
    let horn : (p : Λ³₂) → P (base p) :=
      \ ((t , s) , r) → recOR (r ≡ 0₂ ↦ F (t , s), t ≡ s ↦ G (t , r), t ≡ 1₂ ↦ T (s , r)) in
    let full : (p : Δ³) → P (base p)[Λ³₂ p ↦ horn p] :=
      first (is-contr-fill-dependent-second-inner-horn extext B P inner-P base horn) in
    let Factors : U :=
      Σ (m : hom (P b) y y) , dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y y f m f in
    ap Factors (hom (P b) y y) (j , \ (t , s) → full ((t , s) , s))
      (id-hom (P b) y , \ (t , _) → f t) (\ pair → first pair)
      (all-elements-equal-is-contr Factors (f-cocart b (id-hom B b) u (\ (t , _) → u t) y f)
        (j , \ (t , s) → full ((t , s) , s)) (id-hom (P b) y , \ (t , _) → f t))

#def path-of-lift-edges-over-target-path
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( y z : P b)
  ( p : y = z)
  ( f : dhom B a b u P x y)
  ( g : dhom B a b u P x z)
  ( T : dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y z f (hom-eq (P b) y z p) g)
  : transport (P b) (\ v → dhom B a b u P x v) y z p f = g
  :=
    ind-path (P b) y
      (\ z' p' → (g' : dhom B a b u P x z') →
        dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y z' f (hom-eq (P b) y z' p') g' →
        transport (P b) (\ v → dhom B a b u P x v) y z' p' f = g')
      (\ g' T' →
        let D : U := dhom B a b u P x y in
        let F : U := Σ (h : D) ,
          dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y y f (id-hom (P b) y) h in
        ap F D (f , \ (t , _) → f t) (g' , T') (\ pair → first pair)
          (all-elements-equal-is-contr F
            (is-contr-dependent-composites-over-triangle B P inner-P a b b u (id-hom B b) u
              (\ (t , _) → u t) x y y f (id-hom (P b) y))
            (f , \ (t , _) → f t) (g' , T')))
      z p g T

#def eq-cocartesian-lifts
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( rezk-F : is-rezk (P b))
  ( l m : cocartesian-lift B a b u P x)
  : l = m
  :=
    let (y , (f , f-cocart)) := l in
    let (z , (g , g-cocart)) := m in
    let (h , F) := first (f-cocart b (id-hom B b) u (\ (t , _) → u t) z g) in
    let (k , G) := first (g-cocart b (id-hom B b) u (\ (t , _) → u t) y f) in
    let seg-F : is-segal (P b) := first rezk-F in
    let h-iso : Iso (P b) seg-F y z :=
      (h , ((k , retraction-of-cocartesian-comparison extext B P inner-P a b u x y z seg-F f g f-cocart h k F G) ,
        (k , retraction-of-cocartesian-comparison extext B P inner-P a b u x z y seg-F g f g-cocart k h G F))) in
    let p : y = z := eq-iso-is-rezk (P b) rezk-F y z h-iso in
    let e : hom-eq (P b) y z p = h := compute-first-iso-eq-eq-iso-is-rezk (P b) rezk-F y z h-iso in
    let edge-type : P b → U := \ w → dhom B a b u P x w in
    let mark : (w : P b) → edge-type w → U := \ w j → is-cocartesian-arrow B a b u P x w j in
    let over-target : P b → U := \ w → Σ (j : edge-type w) , mark w j in
    let transported : over-target z := transport (P b) over-target y z p (f , f-cocart) in
    let first-transport :
      first transported = transport (P b) edge-type y z p f :=
      ind-path (P b) y
        (\ z' p' → first (transport (P b) over-target y z' p' (f , f-cocart)) =
          transport (P b) edge-type y z' p' f) refl z p in
    let transport-path : first transported = g :=
      concat (edge-type z) (first transported) (transport (P b) edge-type y z p f) g first-transport
        (path-of-lift-edges-over-target-path B P inner-P a b u x y z p f g
          (transport-rev (hom (P b) y z)
            (\ j → dhom2 B a b b u (id-hom B b) u (\ (t , _) → u t) P x y z f j g)
            (hom-eq (P b) y z p) h e F)) in
    let next : transported = (g , g-cocart) :=
      eq-pair (edge-type z) (mark z) transported (g , g-cocart)
        (transport-path ,
          first (is-prop-is-cocartesian-arrow funext B P a b u x z g
            (transport (edge-type z) (mark z) (first transported) g transport-path (second transported)) g-cocart)) in
    eq-pair (P b) over-target l m (p , next)

#def is-contr-cocartesian-lift
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  ( a b : B)
  ( u : hom B a b)
  ( x : P a)
  ( rezk-F : is-rezk (P b))
  ( l : cocartesian-lift B a b u P x)
  : is-contr (cocartesian-lift B a b u P x)
  := (l , eq-cocartesian-lifts funext extext B P inner-P a b u x rezk-F l)
```
