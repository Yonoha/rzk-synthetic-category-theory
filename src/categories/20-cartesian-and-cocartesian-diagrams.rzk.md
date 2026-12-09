# Cartesian and cocartesian lifts of diagrams

For an indexing type $I$ and family $P:B\to\mathcal U$, a fiber of the
family over $I\to B$ is the type of dependent diagrams over the given
base diagram. A choice of lifts in $P$ gives choices in this family
by evaluation at each index. The dependent triangles witnessing
factorization assemble from a dependent product of contractible
types. This proves the lifting property in the diagram family.

```rzk
#lang rzk-1

#def dependent-diagram-family
  ( I B : U)
  ( P : B → U)
  : (I → B) → U
  := \ d → (i : I) → P (d i)

#def has-cartesian-lifts-dependent-diagram-family
  ( funext : FunExt)
  ( I B : U)
  ( P : B → U)
  ( cartesian-P : has-cartesian-lifts B P)
  : has-cartesian-lifts (I → B) (dependent-diagram-family I B P)
  :=
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    \ b c v z →
      let lifts : (i : I) → Σ (y : P (b i)) ,
        Σ (g : dhom B (b i) (c i) (\ t → v t i) P y (z i)) ,
          is-cartesian-arrow B (b i) (c i) (\ t → v t i) P y (z i) g :=
        \ i → cartesian-P (b i) (c i) (\ t → v t i) (z i) in
      let y : Q b := \ i → first (lifts i) in
      let g : dhom X b c v Q y z := \ t i → first (second (lifts i)) t in
      ( y
      , ( g
        , \ a u w sigma x h →
          let global : U := Σ (f : dhom X a b u Q x y) , dhom2 X a b c u v w sigma Q x y z f g h in
          let factors : I → U := \ i →
            Σ (f : dhom B (a i) (b i) (\ t → u t i) P (x i) (y i)) ,
              dhom2 B (a i) (b i) (c i) (\ t → u t i) (\ t → v t i) (\ t → w t i) (\ ts → sigma ts i)
                P (x i) (y i) (z i) f (\ t → g t i) (\ t → h t i) in
          let split : global → (i : I) → factors i :=
            \ (f , T) i → (\ t → f t i , \ ts → T ts i) in
          let assemble : ((i : I) → factors i) → global :=
            \ k → (\ t i → first (k i) t , \ ts i → second (k i) ts) in
          is-contr-equiv-is-contr' global ((i : I) → factors i)
            (split , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))
            (weakfunext-funext funext I factors
              (\ i → second (second (lifts i)) (a i) (\ t → u t i) (\ t → w t i)
                (\ ts → sigma ts i) (x i) (\ t → h t i)))))

#def has-cocartesian-lifts-dependent-diagram-family
  ( funext : FunExt)
  ( I B : U)
  ( P : B → U)
  ( cocartesian-P : has-cocartesian-lifts B P)
  : has-cocartesian-lifts (I → B) (dependent-diagram-family I B P)
  :=
    let X : U := I → B in
    let Q : X → U := dependent-diagram-family I B P in
    \ a b u x →
      let lifts : (i : I) → cocartesian-lift B (a i) (b i) (\ t → u t i) P (x i) :=
        \ i → cocartesian-P (a i) (b i) (\ t → u t i) (x i) in
      let y : Q b := \ i → first (lifts i) in
      let f : dhom X a b u Q x y := \ t i → first (second (lifts i)) t in
      ( y
      , ( f
        , \ c v w sigma z h →
          let global : U := Σ (g : dhom X b c v Q y z) , dhom2 X a b c u v w sigma Q x y z f g h in
          let factors : I → U := \ i →
            Σ (g : dhom B (b i) (c i) (\ t → v t i) P (y i) (z i)) ,
              dhom2 B (a i) (b i) (c i) (\ t → u t i) (\ t → v t i) (\ t → w t i) (\ ts → sigma ts i)
                P (x i) (y i) (z i) (\ t → f t i) g (\ t → h t i) in
          let split : global → (i : I) → factors i :=
            \ (g , T) i → (\ t → g t i , \ ts → T ts i) in
          let assemble : ((i : I) → factors i) → global :=
            \ k → (\ t i → first (k i) t , \ ts i → second (k i) ts) in
          is-contr-equiv-is-contr' global ((i : I) → factors i)
            (split , ((assemble , \ _ → refl) , (assemble , \ _ → refl)))
            (weakfunext-funext funext I factors
              (\ i → second (second (lifts i)) (c i) (\ t → v t i) (\ t → w t i)
                (\ ts → sigma ts i) (z i) (\ t → h t i)))))
```

## Lifting base cones and cocones

A base cone on a diagram in the total type supplies a map from a
constant base diagram. A cartesian lift along that map produces the
diagram in the fiber of its vertex. A cone in that fiber composes
with the lifted diagram map to give a cone in the total type.
The dual construction uses a cocartesian lift along a base cocone.
The last two equations verify the projections of these cones.

```rzk
#section base-cone-diagram-lifts

#variables I B : U
#variable P : B → U
#variable funext : FunExt
#variable inner-P : is-inner-family B P
#variable cartesian-P : has-cartesian-lifts B P
#variable cocartesian-P : has-cocartesian-lifts B P
#variable F : I → total-type B P
#variable b : B

#def diagram-projection-to-base uses (P F)
  : I → B
  := \ i → first (F i)

#def cartesian-pulled-diagram uses (funext cartesian-P F)
  ( lambda : family-cone I B diagram-projection-to-base b)
  : I → P b
  :=
    first (has-cartesian-lifts-dependent-diagram-family funext I B P cartesian-P
      (constant I B b) diagram-projection-to-base lambda (\ i → second (F i)))

#def cartesian-lifted-cone uses (funext cartesian-P F)
  ( lambda : family-cone I B diagram-projection-to-base b)
  : hom (I → total-type B P) (\ i → (b , cartesian-pulled-diagram lambda i)) F
  :=
    \ t i →
      ( lambda t i
      , first (second (has-cartesian-lifts-dependent-diagram-family funext I B P cartesian-P
        (constant I B b) diagram-projection-to-base lambda (\ j → second (F j)))) t i)

#def cocartesian-pushed-diagram uses (funext cocartesian-P F)
  ( lambda : family-cocone I B diagram-projection-to-base b)
  : I → P b
  :=
    first (has-cocartesian-lifts-dependent-diagram-family funext I B P cocartesian-P
      diagram-projection-to-base (constant I B b) lambda (\ i → second (F i)))

#def cocartesian-lifted-cocone uses (funext cocartesian-P F)
  ( lambda : family-cocone I B diagram-projection-to-base b)
  : hom (I → total-type B P) F (\ i → (b , cocartesian-pushed-diagram lambda i))
  :=
    \ t i →
      ( lambda t i
      , first (second (has-cocartesian-lifts-dependent-diagram-family funext I B P cocartesian-P
        diagram-projection-to-base (constant I B b) lambda (\ j → second (F j)))) t i)

#def total-cone-from-cartesian-fiber-cone uses (funext inner-P cartesian-P F)
  ( lambda : family-cone I B diagram-projection-to-base b)
  ( x : P b)
  ( k : family-cone I (P b) (cartesian-pulled-diagram lambda) x)
  : family-cone I (total-type B P) F (b , x)
  :=
    vertical-comp-nat-trans I (\ _ → total-type B P) (\ _ → is-segal-total-type-is-inner B P inner-P)
      (constant I (total-type B P) (b , x)) (\ i → (b , cartesian-pulled-diagram lambda i)) F
      (\ t i → (b , k t i)) (cartesian-lifted-cone lambda)

#def total-cocone-from-cocartesian-fiber-cocone uses (funext inner-P cocartesian-P F)
  ( lambda : family-cocone I B diagram-projection-to-base b)
  ( x : P b)
  ( k : family-cocone I (P b) (cocartesian-pushed-diagram lambda) x)
  : family-cocone I (total-type B P) F (b , x)
  :=
    vertical-comp-nat-trans I (\ _ → total-type B P) (\ _ → is-segal-total-type-is-inner B P inner-P)
      F (\ i → (b , cocartesian-pushed-diagram lambda i)) (constant I (total-type B P) (b , x))
      (cocartesian-lifted-cocone lambda) (\ t i → (b , k t i))

#def projection-of-cartesian-fiber-cone uses (funext inner-P cartesian-P F)
  ( lambda : family-cone I B diagram-projection-to-base b)
  ( x : P b)
  ( k : family-cone I (P b) (cartesian-pulled-diagram lambda) x)
  : (\ t i → first (total-cone-from-cartesian-fiber-cone lambda x k t i))
    =_{family-cone I B diagram-projection-to-base b} lambda
  :=
    let E : U := total-type B P in
    let seg-E : is-segal E := is-segal-total-type-is-inner B P inner-P in
    let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let pi : E → B := projection-total-type B P in
    eq-natural-transformations-from-components funext I B (constant I B b) diagram-projection-to-base
      (\ t i → pi (total-cone-from-cartesian-fiber-cone lambda x k t i)) lambda
      (\ i →
        let h : hom B b (first (F i)) := \ t → lambda t i in
        let r : hom B b (first (F i)) := \ t → first (total-cone-from-cartesian-fiber-cone lambda x k t i) in
        let composite : hom B b (first (F i)) := comp-is-segal B seg-B b b (first (F i)) (id-hom B b) h in
        concat (hom B b (first (F i))) r composite h
          (rev (hom B b (first (F i))) composite r
            (functors-pres-comp E B seg-E seg-B pi (b , x) (b , cartesian-pulled-diagram lambda i) (F i)
              (\ t → (b , k t i)) (\ t → cartesian-lifted-cone lambda t i)))
          (id-comp-is-segal B seg-B b (first (F i)) h))

#def projection-of-cocartesian-fiber-cocone uses (funext inner-P cocartesian-P F)
  ( lambda : family-cocone I B diagram-projection-to-base b)
  ( x : P b)
  ( k : family-cocone I (P b) (cocartesian-pushed-diagram lambda) x)
  : (\ t i → first (total-cocone-from-cocartesian-fiber-cocone lambda x k t i))
    =_{family-cocone I B diagram-projection-to-base b} lambda
  :=
    let E : U := total-type B P in
    let seg-E : is-segal E := is-segal-total-type-is-inner B P inner-P in
    let seg-B : is-segal B := is-segal-base-is-inner B P inner-P in
    let pi : E → B := projection-total-type B P in
    eq-natural-transformations-from-components funext I B diagram-projection-to-base (constant I B b)
      (\ t i → pi (total-cocone-from-cocartesian-fiber-cocone lambda x k t i)) lambda
      (\ i →
        let h : hom B (first (F i)) b := \ t → lambda t i in
        let r : hom B (first (F i)) b := \ t → first (total-cocone-from-cocartesian-fiber-cocone lambda x k t i) in
        let composite : hom B (first (F i)) b := comp-is-segal B seg-B (first (F i)) b b h (id-hom B b) in
        concat (hom B (first (F i)) b) r composite h
          (rev (hom B (first (F i)) b) composite r
            (functors-pres-comp E B seg-E seg-B pi (F i) (b , cocartesian-pushed-diagram lambda i) (b , x)
              (\ t → cocartesian-lifted-cocone lambda t i) (\ t → (b , k t i))))
          (comp-id-is-segal B seg-B (first (F i)) b h))

#end base-cone-diagram-lifts
```

## Innerness of the diagram family

The total type of the dependent diagram family is the type of diagrams
in the original total type. Compositions in it amount to a dependent
product of the componentwise compositions. The base diagram type and
each dependent diagram type are also Segal.

```rzk
#def is-inner-dependent-diagram-family
  ( funext : FunExt)
  ( I B : U)
  ( P : B → U)
  ( inner-P : is-inner-family B P)
  : is-inner-family (I → B) (dependent-diagram-family I B P)
  :=
    let E : U := total-type B P in
    let D : U := total-type (I → B) (dependent-diagram-family I B P) in
    let evaluate : (i : I) → D → E := \ i (b , s) → (b i , s i) in
    let collect : (I → E) → D := \ v → (\ i → first (v i) , \ i → second (v i)) in
    let seg-E : is-segal E := is-segal-total-type-is-inner B P inner-P in
    ( ( is-segal-function-type funext I (\ _ → B) (\ _ → is-segal-base-is-inner B P inner-P)
      , \ x y z f g →
        let comp-D : U := Σ (h : hom D x z) , hom2 D x y z f g h in
        let comp-E : I → U := \ i →
          Σ (h : hom E (evaluate i x) (evaluate i z)) ,
            hom2 E (evaluate i x) (evaluate i y) (evaluate i z)
              (\ t → evaluate i (f t)) (\ t → evaluate i (g t)) h in
        let split : comp-D → (i : I) → comp-E i :=
          \ (h , T) i → (\ t → evaluate i (h t) , \ ts → evaluate i (T ts)) in
        let join : ((i : I) → comp-E i) → comp-D :=
          \ f → (\ t → collect (\ i → first (f i) t) , \ ts → collect (\ i → second (f i) ts)) in
        is-contr-equiv-is-contr' comp-D ((i : I) → comp-E i)
          (split , ((join , \ _ → refl) , (join , \ _ → refl)))
          (weakfunext-funext funext I comp-E
            (\ i → seg-E (evaluate i x) (evaluate i y) (evaluate i z)
              (\ t → evaluate i (f t)) (\ t → evaluate i (g t)))))
    , \ b → is-segal-function-type funext I (\ i → P (b i)) (\ i → second inner-P (b i)))
```
