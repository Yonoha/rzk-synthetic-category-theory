# Limits and colimits in total types

For a chosen limiting base cone, lift its arrow in the diagram family
cartesianly. Take a limit of the resulting diagram in the vertex fiber.
The total cone is the composite over the base cone itself, with its
projection fixed judgmentally by the chosen dependent triangle.
Assume that the cartesian transitions into other fibers preserve
the chosen fiber limits. Then that cone is limiting in the total type.

The dual uses a chosen colimiting base cocone and cocartesian
transport, and produces a colimiting cocone in the total type.
The factorization spaces are checked over each specified triangle in
the base. The contractibility of base cone or cocone morphisms then
gives contractibility of total cone or cocone morphisms.

The transition-preservation assumptions below are for a fixed diagram
shape, and the constructions apply to individual diagrams.
[Cisinski–Cnossen–Walde, Proposition 13.2.5 and Remark 13.2.8](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/limits-and-colimits-of-categories/index.html)
work with limits in cocartesian unstraightenings, subject to preservation
by the classifying functor, and give the product-shaped Fubini comparison
under that hypothesis. Here the construction instead uses cartesian
transport for limits and cocartesian transport for colimits, with
preservation of the chosen fiber cone or cocone. The lifting conditions
are those of [Buchholtz–Weinberger](https://arxiv.org/abs/2105.01724).

```rzk
#lang rzk-1

#section cartesian-total-limit

#variables I B : U
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable lifts : has-cartesian-lifts B P
#variable F : I → total-type B P

#def cartesian-diagram-base uses (I B P F) : I → B := \ i → first (F i)

#variable base-limit : limit I B cartesian-diagram-base

#def cartesian-base-vertex uses (I B P F base-limit) : B := first (first base-limit)

#def cartesian-base-cone uses (I B P F base-limit)
  : family-cone I B cartesian-diagram-base cartesian-base-vertex
  := second (first base-limit)

#def cartesian-diagram-fiber
  uses (I B P funext lifts F base-limit)
  : I → P cartesian-base-vertex
  := cartesian-pulled-diagram I B P funext lifts F cartesian-base-vertex cartesian-base-cone

#variable fiber-limit : limit I (P cartesian-base-vertex) cartesian-diagram-fiber

#def cartesian-lifted-limit-data
  uses (I B P funext inner-P lifts F base-limit fiber-limit)
  : Σ (k : dhom (I → B) (constant I B cartesian-base-vertex) cartesian-diagram-base
        cartesian-base-cone (dependent-diagram-family I B P)
        (constant I (P cartesian-base-vertex) (first (first fiber-limit))) (\ i → second (F i))) ,
      dhom2 (I → B) (constant I B cartesian-base-vertex) (constant I B cartesian-base-vertex) cartesian-diagram-base
        (id-hom (I → B) (constant I B cartesian-base-vertex)) cartesian-base-cone cartesian-base-cone
        (\ (t , s) i → cartesian-base-cone s i) (dependent-diagram-family I B P)
        (constant I (P cartesian-base-vertex) (first (first fiber-limit))) cartesian-diagram-fiber (\ i → second (F i))
        (second (first fiber-limit))
        (\ t i → second (cartesian-lifted-cone I B P funext lifts F cartesian-base-vertex cartesian-base-cone t i)) k
  :=
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    let b : B := cartesian-base-vertex in
    let V : X := constant I B b in
    let G : X := cartesian-diagram-base in
    let D : Q V := cartesian-diagram-fiber in
    let lambda : family-cone I B G b := cartesian-base-cone in
    let vertex : Q V := constant I (P b) (first (first fiber-limit)) in
    first (is-contr-dependent-composites-over-triangle X Q
      (is-inner-dependent-diagram-family funext I B P inner-P)
      V V G (id-hom X V) lambda lambda (\ (t , s) i → lambda s i)
      vertex D (\ i → second (F i))
      (second (first fiber-limit))
      (\ t i → second (cartesian-lifted-cone I B P funext lifts F b lambda t i)))

#def cartesian-total-cone uses (I B P funext inner-P lifts F base-limit fiber-limit)
  : cone I (total-type B P) F
  :=
    ( (cartesian-base-vertex , first (first fiber-limit))
    , \ t i → (cartesian-base-cone t i , first cartesian-lifted-limit-data t i))

#def cartesian-total-cone-projects-to-base
  uses (I B P funext inner-P lifts F base-limit fiber-limit)
  : (first (first cartesian-total-cone) , \ t i → first (second cartesian-total-cone t i))
    =_{cone I B cartesian-diagram-base} first base-limit
  := refl

#variable preserves-limit :
  (a : B) → (u : hom B a cartesian-base-vertex) →
    is-final (cone I (P a)
      (cartesian-transition-diagram I B P lifts a cartesian-base-vertex u cartesian-diagram-fiber))
      ( cartesian-transition B P lifts a cartesian-base-vertex u (first (first fiber-limit))
      , cartesian-transition-cone I B P lifts a cartesian-base-vertex u cartesian-diagram-fiber
          (first (first fiber-limit)) (second (first fiber-limit)))

#def cartesian-total-limit
  uses (I B P funext extext inner-P lifts F base-limit fiber-limit preserves-limit)
  : limit I (total-type B P) F
  :=
    let E : U := total-type B P in
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let seg-E : is-segal E := is-segal-total-type-is-inner B P inner-P in
    let inner-Q : is-inner-family X Q := is-inner-dependent-diagram-family funext I B P inner-P in
    let G : X := cartesian-diagram-base in
    let b : B := cartesian-base-vertex in
    let V : X := constant I B b in
    let D : Q V := cartesian-diagram-fiber in
    let lambda : family-cone I B G b := cartesian-base-cone in
    let y : P b := first (first fiber-limit) in
    let kappa : family-cone I (P b) D y := second (first fiber-limit) in
    let delta : dhom X V G lambda Q D (\ i → second (F i)) :=
      \ t i → second (cartesian-lifted-cone I B P funext lifts F b lambda t i) in
    let delta-cartesian : is-cartesian-arrow X V G lambda Q D (\ i → second (F i)) delta :=
      second (second (has-cartesian-lifts-dependent-diagram-family funext I B P lifts V G lambda (\ i → second (F i)))) in
    let apex : E := (b , y) in
    let total : cone I E F := cartesian-total-cone in
    ( total
    , \ ((a , x) , alpha) →
      let A : X := constant I B a in
      let alpha-base : family-cone I B G a := \ t i → first (alpha t i) in
      let alpha-fiber : dhom X A G alpha-base Q
        (constant I (P a) x) (\ i → second (F i)) := \ t i → second (alpha t i) in
      let base-triangles : U := Σ (u : hom B a b) ,
        hom2 X A V G (\ t i → u t) lambda alpha-base in
      let factors : base-triangles → U := \ (u , sigma) →
        Σ (m : dhom B a b u P x y) ,
          dhom2 X A V G (\ t i → u t) lambda alpha-base sigma Q
            (constant I (P a) x) (constant I (P b) y) (\ i → second (F i))
            (\ t i → m t) (first cartesian-lifted-limit-data) alpha-fiber in
      let total-triangles : U := Σ (h : hom E (a , x) apex) ,
        hom2 (I → E) (constant I E (a , x)) (constant I E apex) F
          (\ t i → h t) (second total) alpha in
      let split : total-triangles → (Σ (s : base-triangles) , factors s) :=
        \ (h , T) → ((\ t → first (h t) , \ ts i → first (T ts i)) ,
          (\ t → second (h t) , \ ts i → second (T ts i))) in
      let join : (Σ (s : base-triangles) , factors s) → total-triangles :=
        \ ((u , sigma) , (m , T)) → (\ t → (u t , m t) , \ ts i → (sigma ts i , T ts i)) in
      let over-arrow : (s : base-triangles) → is-contr (factors s) := \ (u , sigma) →
        let H : U := dhom X A V (\ t i → u t) Q (constant I (P a) x) D in
        let M : U := dhom B a b u P x y in
        let bridge : M → H → U := \ l r →
          dhom2 X A V V
            (\ t i → u t) (id-hom X V) (\ t i → u t) (\ (t , s) i → u t)
            Q (constant I (P a) x) (constant I (P b) y) D (\ t i → l t) kappa r in
        is-contr-source-pasting-from-right X Q (\ ((t , s) , r) → sigma (t , r)) extext inner-Q
          (constant I (P a) x) (constant I (P b) y) D (\ i → second (F i))
          alpha-fiber kappa (first cartesian-lifted-limit-data) delta (second cartesian-lifted-limit-data)
          M H (\ l t i → l t) (\ r → r) bridge (\ _ _ T → T)
          (\ l → is-contr-dependent-composites-over-triangle X Q inner-Q A V V
            (\ t i → u t) (id-hom X V) (\ t i → u t) (\ (t , s) i → u t)
            (constant I (P a) x) (constant I (P b) y) D (\ t i → l t) kappa)
          (\ r → is-contr-cartesian-cone-factorization-over-arrow I B P funext extext inner-P lifts a b u
            D y kappa (preserves-limit a u) x r)
          (delta-cartesian A (\ t i → u t) alpha-base sigma (constant I (P a) x) alpha-fiber) in
      let contr-base : is-contr base-triangles :=
        is-contr-equiv-is-contr
          (hom (cone I B G) (a , alpha-base) (b , lambda)) base-triangles
          (equiv-hom-cone-to-triangles funext I B seg-B G a b alpha-base lambda)
          (second base-limit (a , alpha-base)) in
      is-contr-equiv-is-contr'
        (hom (cone I E F) ((a , x) , alpha) total)
        (Σ (s : base-triangles) , factors s)
        (equiv-comp (hom (cone I E F) ((a , x) , alpha) total)
          total-triangles (Σ (s : base-triangles) , factors s)
          (equiv-hom-cone-to-triangles funext I E seg-E F (a , x) apex alpha (second total))
          (split , ((join , \ _ → refl) , (join , \ _ → refl))))
        (is-contr-sum-of-contractible-fibers base-triangles factors contr-base over-arrow))

#def cartesian-total-limit-projection-is-final
  uses (I B P funext extext inner-P lifts F base-limit fiber-limit preserves-limit)
  : is-final (cone I B cartesian-diagram-base)
      ( first (first (first cartesian-total-limit))
      , \ t i → first (second (first cartesian-total-limit) t i))
  := second base-limit

#end cartesian-total-limit

#section cocartesian-total-colimit

#variables I B : U
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable lifts : has-cocartesian-lifts B P
#variable F : I → total-type B P

#def cocartesian-diagram-base uses (I B P F) : I → B := \ i → first (F i)

#variable base-colimit : colimit I B cocartesian-diagram-base

#def cocartesian-base-vertex uses (I B P F base-colimit) : B := first (first base-colimit)

#def cocartesian-base-cocone uses (I B P F base-colimit)
  : family-cocone I B cocartesian-diagram-base cocartesian-base-vertex
  := second (first base-colimit)

#def cocartesian-diagram-fiber
  uses (I B P funext lifts F base-colimit)
  : I → P cocartesian-base-vertex
  := cocartesian-pushed-diagram I B P funext lifts F cocartesian-base-vertex cocartesian-base-cocone

#variable fiber-colimit : colimit I (P cocartesian-base-vertex) cocartesian-diagram-fiber

#def cocartesian-lifted-colimit-data
  uses (I B P funext inner-P lifts F base-colimit fiber-colimit)
  : Σ (k : dhom (I → B) cocartesian-diagram-base (constant I B cocartesian-base-vertex)
        cocartesian-base-cocone (dependent-diagram-family I B P)
        (\ i → second (F i)) (constant I (P cocartesian-base-vertex) (first (first fiber-colimit)))) ,
      dhom2 (I → B) cocartesian-diagram-base (constant I B cocartesian-base-vertex) (constant I B cocartesian-base-vertex)
        cocartesian-base-cocone (id-hom (I → B) (constant I B cocartesian-base-vertex)) cocartesian-base-cocone
        (\ (t , s) i → cocartesian-base-cocone t i) (dependent-diagram-family I B P)
        (\ i → second (F i)) cocartesian-diagram-fiber (constant I (P cocartesian-base-vertex) (first (first fiber-colimit)))
        (\ t i → second (cocartesian-lifted-cocone I B P funext lifts F cocartesian-base-vertex cocartesian-base-cocone t i))
        (second (first fiber-colimit)) k
  :=
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    let b : B := cocartesian-base-vertex in
    let V : X := constant I B b in
    let G : X := cocartesian-diagram-base in
    let D : Q V := cocartesian-diagram-fiber in
    let lambda : family-cocone I B G b := cocartesian-base-cocone in
    let vertex : Q V := constant I (P b) (first (first fiber-colimit)) in
    first (is-contr-dependent-composites-over-triangle X Q
      (is-inner-dependent-diagram-family funext I B P inner-P)
      G V V lambda (id-hom X V) lambda (\ (t , s) i → lambda t i)
      (\ i → second (F i)) D vertex
      (\ t i → second (cocartesian-lifted-cocone I B P funext lifts F b lambda t i))
      (second (first fiber-colimit)))

#def cocartesian-total-cocone uses (I B P funext inner-P lifts F base-colimit fiber-colimit)
  : cocone I (total-type B P) F
  :=
    ( (cocartesian-base-vertex , first (first fiber-colimit))
    , \ t i → (cocartesian-base-cocone t i , first cocartesian-lifted-colimit-data t i))

#def cocartesian-total-cocone-projects-to-base
  uses (I B P funext inner-P lifts F base-colimit fiber-colimit)
  : (first (first cocartesian-total-cocone) , \ t i → first (second cocartesian-total-cocone t i))
    =_{cocone I B cocartesian-diagram-base} first base-colimit
  := refl

#variable preserves-colimit :
  (a : B) → (u : hom B cocartesian-base-vertex a) →
    is-initial (cocone I (P a)
      (cocartesian-transition-diagram I B P lifts cocartesian-base-vertex a u cocartesian-diagram-fiber))
      ( cocartesian-transition B P lifts cocartesian-base-vertex a u (first (first fiber-colimit))
      , cocartesian-transition-cocone I B P lifts cocartesian-base-vertex a u cocartesian-diagram-fiber
          (first (first fiber-colimit)) (second (first fiber-colimit)))

#def cocartesian-total-colimit
  uses (I B P funext extext inner-P lifts F base-colimit fiber-colimit preserves-colimit)
  : colimit I (total-type B P) F
  :=
    let E : U := total-type B P in
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let seg-E : is-segal E := is-segal-total-type-is-inner B P inner-P in
    let inner-Q : is-inner-family X Q := is-inner-dependent-diagram-family funext I B P inner-P in
    let G : X := cocartesian-diagram-base in
    let b : B := cocartesian-base-vertex in
    let V : X := constant I B b in
    let D : Q V := cocartesian-diagram-fiber in
    let lambda : family-cocone I B G b := cocartesian-base-cocone in
    let y : P b := first (first fiber-colimit) in
    let kappa : family-cocone I (P b) D y := second (first fiber-colimit) in
    let delta : dhom X G V lambda Q (\ i → second (F i)) D :=
      \ t i → second (cocartesian-lifted-cocone I B P funext lifts F b lambda t i) in
    let delta-cocartesian : is-cocartesian-arrow X G V lambda Q (\ i → second (F i)) D delta :=
      second (second (has-cocartesian-lifts-dependent-diagram-family funext I B P lifts G V lambda (\ i → second (F i)))) in
    let apex : E := (b , y) in
    let total : cocone I E F := cocartesian-total-cocone in
    ( total
    , \ ((a , x) , alpha) →
      let A : X := constant I B a in
      let alpha-base : family-cocone I B G a := \ t i → first (alpha t i) in
      let alpha-fiber : dhom X G A alpha-base Q
        (\ i → second (F i)) (constant I (P a) x) := \ t i → second (alpha t i) in
      let base-triangles : U := Σ (u : hom B b a) ,
        hom2 X G V A lambda (\ t i → u t) alpha-base in
      let factors : base-triangles → U := \ (u , sigma) →
        Σ (m : dhom B b a u P y x) ,
          dhom2 X G V A lambda (\ t i → u t) alpha-base sigma Q
            (\ i → second (F i)) (constant I (P b) y) (constant I (P a) x)
            (first cocartesian-lifted-colimit-data) (\ t i → m t) alpha-fiber in
      let total-triangles : U := Σ (h : hom E apex (a , x)) ,
        hom2 (I → E) F (constant I E apex) (constant I E (a , x))
          (second total) (\ t i → h t) alpha in
      let split : total-triangles → (Σ (s : base-triangles) , factors s) :=
        \ (h , T) → ((\ t → first (h t) , \ ts i → first (T ts i)) ,
          (\ t → second (h t) , \ ts i → second (T ts i))) in
      let join : (Σ (s : base-triangles) , factors s) → total-triangles :=
        \ ((u , sigma) , (m , T)) → (\ t → (u t , m t) , \ ts i → (sigma ts i , T ts i)) in
      let over-arrow : (s : base-triangles) → is-contr (factors s) := \ (u , sigma) →
        let H : U := dhom X V A (\ t i → u t) Q D (constant I (P a) x) in
        let M : U := dhom B b a u P y x in
        let bridge : H → M → U := \ l r →
          dhom2 X V V A
            (id-hom X V) (\ t i → u t) (\ t i → u t) (\ (t , s) i → u s)
            Q D (constant I (P b) y) (constant I (P a) x) kappa (\ t i → r t) l in
        is-contr-target-pasting-from-left X Q (\ ((t , s) , r) → sigma (t , r)) extext inner-Q
          (\ i → second (F i)) D (constant I (P b) y) (constant I (P a) x)
          delta (first cocartesian-lifted-colimit-data) alpha-fiber kappa (second cocartesian-lifted-colimit-data)
          H M (\ l → l) (\ r t i → r t) bridge (\ _ _ T → T)
          (\ l → is-contr-cocartesian-cocone-factorization-over-arrow I B P funext extext inner-P lifts b a u
            D y kappa (preserves-colimit a u) x l)
          (\ r → is-contr-dependent-composites-over-triangle X Q inner-Q V V A
            (id-hom X V) (\ t i → u t) (\ t i → u t) (\ (t , s) i → u s)
            D (constant I (P b) y) (constant I (P a) x) kappa (\ t i → r t))
          (delta-cocartesian A (\ t i → u t) alpha-base sigma (constant I (P a) x) alpha-fiber) in
      let contr-base : is-contr base-triangles :=
        is-contr-equiv-is-contr
          (hom (cocone I B G) (b , lambda) (a , alpha-base)) base-triangles
          (equiv-hom-cocone-to-triangles funext I B seg-B G b a lambda alpha-base)
          (second base-colimit (a , alpha-base)) in
      is-contr-equiv-is-contr'
        (hom (cocone I E F) total ((a , x) , alpha))
        (Σ (s : base-triangles) , factors s)
        (equiv-comp (hom (cocone I E F) total ((a , x) , alpha))
          total-triangles (Σ (s : base-triangles) , factors s)
          (equiv-hom-cocone-to-triangles funext I E seg-E F apex (a , x) (second total) alpha)
          (split , ((join , \ _ → refl) , (join , \ _ → refl))))
        (is-contr-sum-of-contractible-fibers base-triangles factors contr-base over-arrow))

#def cocartesian-total-colimit-projection-is-initial
  uses (I B P funext extext inner-P lifts F base-colimit fiber-colimit preserves-colimit)
  : is-initial (cocone I B cocartesian-diagram-base)
      ( first (first (first cocartesian-total-colimit))
      , \ t i → first (second (first cocartesian-total-colimit) t i))
  := second base-colimit

#end cocartesian-total-colimit

```
