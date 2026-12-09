# Pointwise limits and colimits of sections

Let $P:B\to\mathcal U$ be a family of Segal types and put
$\Gamma(P)=\prod_{b:B}P(b)$. A diagram $F:I\to\Gamma(P)$
evaluates to $F_b:I\to P(b)$ at each $b$. Given a dependent choice of
limiting or colimiting cones for the evaluated diagrams, those cones
assemble to the corresponding universal cone in $\Gamma(P)$.
The representing equivalence also evaluates to the one in the fiber.

The choice is a term of a dependent function type over $B$, which can
be evaluated throughout a simplex of the base. This is the coherence
input in this formulation. In the categorical limit-of-categories
setting, the preservation conditions on transition functors provide a
way to assemble pointwise universal cones. Compare
[Cisinski–Cnossen–Walde, Proposition 13.2.10](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/limits-and-colimits-of-categories/index.html).

```rzk
#lang rzk-1

#def equiv-section-cone-to-fiber-cones
  ( I B : U)
  ( P : B → U)
  ( F : I → (b : B) → P b)
  ( c : (b : B) → P b)
  : Equiv (family-cone I ((b : B) → P b) F c)
      ((b : B) → family-cone I (P b) (\ i → F i b) (c b))
  :=
    ( \ cone' b t i → cone' t i b
    , ((\ legs t i b → legs b t i , \ _ → refl)
      , (\ legs t i b → legs b t i , \ _ → refl)))

#def equiv-section-cocone-to-fiber-cocones
  ( I B : U)
  ( P : B → U)
  ( F : I → (b : B) → P b)
  ( c : (b : B) → P b)
  : Equiv (family-cocone I ((b : B) → P b) F c)
      ((b : B) → family-cocone I (P b) (\ i → F i b) (c b))
  :=
    ( \ cocone' b t i → cocone' t i b
    , ((\ legs t i b → legs b t i , \ _ → refl)
      , (\ legs t i b → legs b t i , \ _ → refl)))

#section pointwise-section-limits

#variables I B : U
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-P : (b : B) → is-segal (P b)
#variable F : I → (b : B) → P b
#variable limits : (b : B) → limit I (P b) (\ i → F i b)
#variable colimits : (b : B) → colimit I (P b) (\ i → F i b)

#def section-limit-representation uses (funext seg-P limits)
  : representing-element-family-cone I ((b : B) → P b) F
  :=
    let S : U := (b : B) → P b in
    let vertex : S := \ b → first (first (limits b)) in
    ( vertex
    , \ c →
      let homs : U := (b : B) → hom (P b) (c b) (vertex b) in
      let cones : U := (b : B) → family-cone I (P b) (\ i → F i b) (c b) in
      equiv-triple-comp (hom S c vertex) homs cones (family-cone I S F c)
        (equiv-components-nat-trans B P c vertex)
        (equiv-function-equiv-family funext B (\ b → hom (P b) (c b) (vertex b))
          (\ b → family-cone I (P b) (\ i → F i b) (c b))
          (\ b → second (representing-element-family-cone-limit funext I (P b) (seg-P b)
            (\ i → F i b) (limits b)) (c b)))
        (inv-equiv (family-cone I S F c) cones (equiv-section-cone-to-fiber-cones I B P F c)))

#def section-colimit-representation uses (funext seg-P colimits)
  : representing-element-family-cocone I ((b : B) → P b) F
  :=
    let S : U := (b : B) → P b in
    let vertex : S := \ b → first (first (colimits b)) in
    ( vertex
    , \ c →
      let homs : U := (b : B) → hom (P b) (vertex b) (c b) in
      let cocones : U := (b : B) → family-cocone I (P b) (\ i → F i b) (c b) in
      equiv-triple-comp (hom S vertex c) homs cocones (family-cocone I S F c)
        (equiv-components-nat-trans B P vertex c)
        (equiv-function-equiv-family funext B (\ b → hom (P b) (vertex b) (c b))
          (\ b → family-cocone I (P b) (\ i → F i b) (c b))
          (\ b → second (representing-element-family-cocone-colimit funext I (P b) (seg-P b)
            (\ i → F i b) (colimits b)) (c b)))
        (inv-equiv (family-cocone I S F c) cocones (equiv-section-cocone-to-fiber-cocones I B P F c)))

#def section-limit-from-evaluation uses (funext extext seg-P limits)
  : limit I ((b : B) → P b) F
  := limit-representing-element-family-cone extext I ((b : B) → P b)
    (is-segal-function-type funext B P seg-P) F section-limit-representation

#def section-colimit-from-evaluation uses (funext extext seg-P colimits)
  : colimit I ((b : B) → P b) F
  := colimit-representing-element-family-cocone extext I ((b : B) → P b)
    (is-segal-function-type funext B P seg-P) F section-colimit-representation

#def section-limit-evaluation-of-universal-map uses (funext seg-P limits)
  ( c : (b : B) → P b)
  ( h : hom ((b : B) → P b) c (first section-limit-representation))
  ( b : B)
  : (\ t i → first (second section-limit-representation c) h t i b)
    =_{family-cone I (P b) (\ i → F i b) (c b)}
      first (second (representing-element-family-cone-limit funext I (P b) (seg-P b) (\ i → F i b)
        (limits b)) (c b)) (\ t → h t b)
  := refl

#def section-colimit-evaluation-of-universal-map uses (funext seg-P colimits)
  ( c : (b : B) → P b)
  ( h : hom ((b : B) → P b) (first section-colimit-representation) c)
  ( b : B)
  : (\ t i → first (second section-colimit-representation c) h t i b)
    =_{family-cocone I (P b) (\ i → F i b) (c b)}
      first (second (representing-element-family-cocone-colimit funext I (P b) (seg-P b) (\ i → F i b)
        (colimits b)) (c b)) (\ t → h t b)
  := refl

#def section-limit-evaluation-of-cone uses (funext extext seg-P limits)
  ( b : B)
  : (\ t i → second (first section-limit-from-evaluation) t i b)
    =_{family-cone I (P b) (\ i → F i b) (first (first (limits b)))} second (first (limits b))
  :=
    contra-evid-yon (P b) (seg-P b) (first (first (limits b))) (family-cone I (P b) (\ i → F i b))
      (is-contravariant-family-cone-is-segal funext I (P b) (seg-P b) (\ i → F i b))
      (second (first (limits b)))

#def section-colimit-evaluation-of-cocone uses (funext extext seg-P colimits)
  ( b : B)
  : (\ t i → second (first section-colimit-from-evaluation) t i b)
    =_{family-cocone I (P b) (\ i → F i b) (first (first (colimits b)))} second (first (colimits b))
  :=
    evid-yon (P b) (seg-P b) (first (first (colimits b))) (family-cocone I (P b) (\ i → F i b))
      (is-covariant-family-cone-is-segal funext I (P b) (seg-P b) (\ i → F i b))
      (second (first (colimits b)))

#def section-limit-evaluation-preserves-limit uses (funext extext seg-P limits)
  ( b : B)
  : is-final (cone I (P b) (\ i → F i b))
      ((first (first section-limit-from-evaluation)) b , \ t i → second (first section-limit-from-evaluation) t i b)
  :=
    let G : I → P b := \ i → F i b in
    let a : P b := first (first (limits b)) in
    let c : family-cone I (P b) G a := \ t i → second (first section-limit-from-evaluation) t i b in
    let c' : family-cone I (P b) G a := second (first (limits b)) in
    transport-rev (cone I (P b) G) (is-final (cone I (P b) G)) (a , c) (a , c')
      (ap (family-cone I (P b) G a) (cone I (P b) G) c c' (\ k → (a , k)) (section-limit-evaluation-of-cone b))
      (second (limits b))

#def section-colimit-evaluation-preserves-colimit uses (funext extext seg-P colimits)
  ( b : B)
  : is-initial (cocone I (P b) (\ i → F i b))
      ((first (first section-colimit-from-evaluation)) b , \ t i → second (first section-colimit-from-evaluation) t i b)
  :=
    let G : I → P b := \ i → F i b in
    let a : P b := first (first (colimits b)) in
    let c : family-cocone I (P b) G a := \ t i → second (first section-colimit-from-evaluation) t i b in
    let c' : family-cocone I (P b) G a := second (first (colimits b)) in
    transport-rev (cocone I (P b) G) (is-initial (cocone I (P b) G)) (a , c) (a , c')
      (ap (family-cocone I (P b) G a) (cocone I (P b) G) c c' (\ k → (a , k)) (section-colimit-evaluation-of-cocone b))
      (second (colimits b))

#end pointwise-section-limits
```
