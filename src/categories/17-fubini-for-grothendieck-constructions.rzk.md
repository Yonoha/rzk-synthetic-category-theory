# Fubini for Grothendieck constructions

Let $E=\sum_{b:B}P(b)$ with projection $\pi:E\to B$. For a diagram
$F:E\to C$ and a cartesian family $P$, the limit of $F$ is computed by
first taking its limit on each fiber and then taking the limit on
$B$. The dual computation uses a cocartesian family and colimits.
The two theorems compose the diagonal adjunction on the base with
the fiberwise Kan adjunction of the projection. The forward
directions are proved from chosen (co)limits for the stated shapes.

For related Fubini and naturality statements, see
[Cisinski–Cnossen–Walde, Remark 13.2.8](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/limits-and-colimits-of-categories/index.html).
That remark concerns product-shaped diagrams in a total category.
Here the indexing type itself is the total type of a family and the
diagram takes values in a fixed Segal target.

## Diagonal adjunctions and chosen cones

The iterated computation corresponds to
[Cisinski–Cnossen–Walde, Lemma 13.3.1](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/colimits-indexed-by-colimits/index.html).
Here the (co)limits and their choices live in simplicial type theory.
The comparison concerns the total type of the family. Passing to a
localized colimit category as in Corollary 13.3.2 would additionally
require a suitable localization theorem.

```rzk
#lang rzk-1

#def chosen-limit-functor
  ( I C : U)
  ( limits : (F : I → C) → limit I C F)
  : (I → C) → C
  := \ F → first (first (limits F))

#def chosen-colimit-functor
  ( I C : U)
  ( colimits : (F : I → C) → colimit I C F)
  : (I → C) → C
  := \ F → first (first (colimits F))

#def is-transposing-adj-chosen-limits
  ( funext : FunExt)
  ( I C : U)
  ( seg-C : is-segal C)
  ( limits : (F : I → C) → limit I C F)
  : is-transposing-adj C (I → C) (constant I C) (chosen-limit-functor I C limits)
  :=
    \ c F → inv-equiv (hom C c (chosen-limit-functor I C limits F)) (family-cone I C F c)
      (second (representing-element-family-cone-limit funext I C seg-C F (limits F)) c)

#def is-transposing-adj-chosen-colimits
  ( funext : FunExt)
  ( I C : U)
  ( seg-C : is-segal C)
  ( colimits : (F : I → C) → colimit I C F)
  : is-transposing-adj (I → C) C (chosen-colimit-functor I C colimits) (constant I C)
  :=
    \ F c → second (representing-element-family-cocone-colimit funext I C seg-C F (colimits F)) c

#def colimit-from-diagonal-adjunction
  ( extext : ExtExt)
  ( I C : U)
  ( seg-C : is-segal C)
  ( L : (I → C) → C)
  ( adj : is-transposing-adj (I → C) C L (constant I C))
  ( F : I → C)
  : colimit I C F
  := colimit-representing-element-family-cocone extext I C seg-C F (L F , adj F)

#def chosen-limit-counit-is-cone
  ( funext : FunExt)
  ( I C : U)
  ( seg-C : is-segal C)
  ( limits : (F : I → C) → limit I C F)
  ( F : I → C)
  : transposing-counit-component C (I → C) (constant I C) (chosen-limit-functor I C limits)
      (is-transposing-adj-chosen-limits funext I C seg-C limits) F
    = second (first (limits F))
  :=
    let z : C := chosen-limit-functor I C limits F in
    let arrows : U := hom C z z in
    let cones : U := family-cone I C F z in
    let e : Equiv arrows cones := second (representing-element-family-cone-limit funext I C seg-C F (limits F)) z in
    let h : arrows := id-hom C z in
    concat cones (first (inv-equiv cones arrows (inv-equiv arrows cones e)) h) (first e h) (second (first (limits F)))
      (inverse-of-inverse-equiv-at arrows cones e h)
      (contra-evid-yon C seg-C z (family-cone I C F)
        (is-contravariant-family-cone-is-segal funext I C seg-C F) (second (first (limits F))))

#def chosen-colimit-unit-is-cocone
  ( funext : FunExt)
  ( I C : U)
  ( seg-C : is-segal C)
  ( colimits : (F : I → C) → colimit I C F)
  ( F : I → C)
  : transposing-unit-component (I → C) C (chosen-colimit-functor I C colimits) (constant I C)
      (is-transposing-adj-chosen-colimits funext I C seg-C colimits) F
    = second (first (colimits F))
  :=
    evid-yon C seg-C (chosen-colimit-functor I C colimits F) (family-cocone I C F)
      (is-covariant-family-cone-is-segal funext I C seg-C F) (second (first (colimits F)))
```

## Limits and colimits on the total indexing type

```rzk
#section grothendieck-fubini

#variables B C : U
#variable P : B → U
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-C : is-segal C
#variable inner-P : is-inner-family B P
#variable cartesian-P : has-cartesian-lifts B P
#variable cocartesian-P : has-cocartesian-lifts B P
#variable base-limits : (G : B → C) → limit B C G
#variable base-colimits : (G : B → C) → colimit B C G
#variable fiber-limits : (F : total-type B P → C) → (b : B) → limit (P b) C (\ z → F (b , z))
#variable fiber-colimits : (F : total-type B P → C) → (b : B) → colimit (P b) C (\ z → F (b , z))

#def diagram-of-fiber-limits uses (fiber-limits)
  : (total-type B P → C) → B → C
  := \ F b → first (first (fiber-limits F b))

#def diagram-of-fiber-colimits uses (fiber-colimits)
  : (total-type B P → C) → B → C
  := \ F b → first (first (fiber-colimits F b))

#def iterated-limit uses (base-limits fiber-limits)
  : (total-type B P → C) → C
  := \ F → chosen-limit-functor B C base-limits (diagram-of-fiber-limits F)

#def iterated-colimit uses (base-colimits fiber-colimits)
  : (total-type B P → C) → C
  := \ F → chosen-colimit-functor B C base-colimits (diagram-of-fiber-colimits F)

#def is-transposing-adj-iterated-limit
  uses (funext extext seg-C inner-P cartesian-P base-limits fiber-limits)
  : is-transposing-adj C (total-type B P → C) (constant (total-type B P) C) iterated-limit
  :=
    is-transposing-adj-composite C (B → C) (total-type B P → C)
      (constant B C) (chosen-limit-functor B C base-limits)
      (right-kan-precompose (total-type B P) B C (projection-total-type B P)) diagram-of-fiber-limits
      (is-transposing-adj-chosen-limits funext B C seg-C base-limits)
      (is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits)

#def is-transposing-adj-iterated-colimit
  uses (funext extext seg-C inner-P cocartesian-P base-colimits fiber-colimits)
  : is-transposing-adj (total-type B P → C) C iterated-colimit (constant (total-type B P) C)
  :=
    is-transposing-adj-composite (total-type B P → C) (B → C) C
      diagram-of-fiber-colimits (right-kan-precompose (total-type B P) B C (projection-total-type B P))
      (chosen-colimit-functor B C base-colimits) (constant B C)
      (is-transposing-adj-fiberwise-left-kan B C P inner-P seg-C funext extext cocartesian-P fiber-colimits)
      (is-transposing-adj-chosen-colimits funext B C seg-C base-colimits)

#def grothendieck-fubini-limit
  uses (funext extext seg-C inner-P cartesian-P base-limits fiber-limits)
  ( F : total-type B P → C)
  : limit (total-type B P) C F
  := limit-from-diagonal-adjunction extext (total-type B P) C seg-C iterated-limit is-transposing-adj-iterated-limit F

#def grothendieck-fubini-colimit
  uses (funext extext seg-C inner-P cocartesian-P base-colimits fiber-colimits)
  ( F : total-type B P → C)
  : colimit (total-type B P) C F
  := colimit-from-diagonal-adjunction extext (total-type B P) C seg-C iterated-colimit is-transposing-adj-iterated-colimit F

#def fiberwise-right-kan-counit-is-fiber-leg
  uses (funext extext seg-C inner-P cartesian-P fiber-limits)
  ( F : total-type B P → C)
  ( b : B)
  ( z : P b)
  : (\ t → transposing-counit-component (B → C) (total-type B P → C)
      (right-kan-precompose (total-type B P) B C (projection-total-type B P)) diagram-of-fiber-limits
      (is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits) F t (b , z))
    =_{hom C (diagram-of-fiber-limits F b) (F (b , z))} (\ t → second (first (fiber-limits F b)) t z)
  :=
    let E : U := total-type B P in
    let pi : E → B := projection-total-type B P in
    let K : U := comma-under E B pi b in
    let G : K → C := right-kan-comma-diagram E B C pi F b in
    let limits : (D : E → C) → (b' : B) → limit (comma-under E B pi b') C (right-kan-comma-diagram E B C pi D b') :=
      \ D b' → comma-limit-from-fiber-limit B C P inner-P seg-C funext extext cartesian-P D b' (fiber-limits D b') in
    let vertex : C := diagram-of-fiber-limits F b in
    let inclusion : P b → K := fiber-into-comma-under B P b in
    let eF : hom (E → C) (\ e → diagram-of-fiber-limits F (pi e)) F :=
      right-kan-counit E B C pi funext seg-C limits F in
    let counit : hom (E → C) (\ e → diagram-of-fiber-limits F (pi e)) F :=
      transposing-counit-component (B → C) (E → C) (right-kan-precompose E B C pi) diagram-of-fiber-limits
        (is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits) F in
    let cone' : family-cone K C G vertex := second (first (right-kan-pointwise-limit E B C pi funext seg-C limits F b)) in
    let cone0 : family-cone K C G vertex := second (first (limits F b)) in
    let arrows : U := hom C vertex (F (b , z)) in
    triple-concat arrows (\ t → counit t (b , z)) (\ t → eF t (b , z))
      (\ t → cone0 t (inclusion z)) (\ t → second (first (fiber-limits F b)) t z)
      (ap (hom (E → C) (\ e → diagram-of-fiber-limits F (pi e)) F) arrows counit eF (\ k t → k t (b , z))
        (pointwise-right-kan-adjunction-counit E B C pi funext (is-segal-base-is-inner B P inner-P) seg-C limits F))
      (ap (family-cone K C G vertex) arrows cone' cone0 (\ k t → k t (inclusion z))
        (contra-evid-yon C seg-C vertex (family-cone K C G)
          (is-contravariant-family-cone-is-segal funext K C seg-C G) cone0))
      (ap (family-cone (P b) C (\ z' → F (b , z')) vertex) arrows
        (\ t z' → cone0 t (inclusion z')) (second (first (fiber-limits F b))) (\ k t → k t z)
        (cone-of-extended-limit-restricts-to-original extext (P b) K C seg-C inclusion G
          (is-initial-functor-fiber-into-comma-under B P inner-P b funext extext cartesian-P) (fiber-limits F b)))

#def fiberwise-left-kan-unit-is-fiber-leg
  uses (funext extext seg-C inner-P cocartesian-P fiber-colimits)
  ( F : total-type B P → C)
  ( b : B)
  ( z : P b)
  : (\ t → transposing-unit-component (total-type B P → C) (B → C) diagram-of-fiber-colimits
      (right-kan-precompose (total-type B P) B C (projection-total-type B P))
      (is-transposing-adj-fiberwise-left-kan B C P inner-P seg-C funext extext cocartesian-P fiber-colimits) F t (b , z))
    =_{hom C (F (b , z)) (diagram-of-fiber-colimits F b)} (\ t → second (first (fiber-colimits F b)) t z)
  :=
    let E : U := total-type B P in
    let pi : E → B := projection-total-type B P in
    let K : U := comma-over E B pi b in
    let G : K → C := left-kan-comma-diagram E B C pi F b in
    let colimits : (D : E → C) → (b' : B) → colimit (comma-over E B pi b') C (left-kan-comma-diagram E B C pi D b') :=
      \ D b' → comma-colimit-from-fiber-colimit B C P inner-P seg-C funext extext cocartesian-P D b' (fiber-colimits D b') in
    let vertex : C := diagram-of-fiber-colimits F b in
    let inclusion : P b → K := fiber-into-comma-over B P b in
    let cocone' : family-cocone K C G vertex :=
      second (first (left-kan-pointwise-colimit E B C pi funext seg-C colimits F b)) in
    let cocone0 : family-cocone K C G vertex := second (first (colimits F b)) in
    let arrows : U := hom C (F (b , z)) vertex in
    concat arrows (\ t → cocone' t (inclusion z)) (\ t → cocone0 t (inclusion z))
      (\ t → second (first (fiber-colimits F b)) t z)
      (ap (family-cocone K C G vertex) arrows cocone' cocone0 (\ k t → k t (inclusion z))
        (evid-yon C seg-C vertex (family-cocone K C G)
          (is-covariant-family-cone-is-segal funext K C seg-C G) cocone0))
      (ap (family-cocone (P b) C (\ z' → F (b , z')) vertex) arrows
        (\ t z' → cocone0 t (inclusion z')) (second (first (fiber-colimits F b))) (\ k t → k t z)
        (cocone-of-extended-colimit-restricts-to-original extext (P b) K C seg-C inclusion G
          (is-final-functor-fiber-into-comma-over B P inner-P b funext extext cocartesian-P) (fiber-colimits F b)))

#def grothendieck-fubini-limit-leg
  uses (funext extext seg-C inner-P cartesian-P base-limits fiber-limits)
  ( F : total-type B P → C)
  ( b : B)
  ( z : P b)
  : comp-is-segal C seg-C (iterated-limit F) (diagram-of-fiber-limits F b) (F (b , z))
      (\ t → second (first (base-limits (diagram-of-fiber-limits F))) t b)
      (\ t → second (first (fiber-limits F b)) t z)
    =_{hom C (iterated-limit F) (F (b , z))}
      (\ t → second (first (grothendieck-fubini-limit F)) t (b , z))
  :=
    let E : U := total-type B P in
    let pi : E → B := projection-total-type B P in
    let diag : C → B → C := constant B C in
    let pull : (B → C) → E → C := right-kan-precompose E B C pi in
    let R : (B → C) → C := chosen-limit-functor B C base-limits in
    let S : (E → C) → B → C := diagram-of-fiber-limits in
    let adj-R : is-transposing-adj C (B → C) diag R := is-transposing-adj-chosen-limits funext B C seg-C base-limits in
    let adj-S : is-transposing-adj (B → C) (E → C) pull S :=
      is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits in
    let x : C := iterated-limit F in
    let y : C := S F b in
    let c : C := F (b , z) in
    let eps-base : hom (B → C) (diag x) (S F) := transposing-counit-component C (B → C) diag R adj-R (S F) in
    let eps-fiber : hom (E → C) (pull (S F)) F := transposing-counit-component (B → C) (E → C) pull S adj-S F in
    let alpha : hom C x y := \ t → eps-base t b in
    let beta : hom C y c := \ t → eps-fiber t (b , z) in
    let a0 : hom C x y := \ t → second (first (base-limits (S F))) t b in
    let a1 : hom C y c := \ t → second (first (fiber-limits F b)) t z in
    let K : U := hom C x c in
    let X : U := hom (E → C) (constant E C x) F in
    let seg-Bf : is-segal (B → C) := is-segal-function-type funext B (\ _ → C) (\ _ → seg-C) in
    let seg-Ef : is-segal (E → C) := is-segal-function-type funext E (\ _ → C) (\ _ → seg-C) in
    let combined : X := comp-is-segal (E → C) seg-Ef (constant E C x) (pull (S F)) F
      (ap-hom (B → C) (E → C) pull (diag x) (S F) eps-base) eps-fiber in
    let chosen : X := second (first (grothendieck-fubini-limit F)) in
    quadruple-concat K (comp-is-segal C seg-C x y c a0 a1) (comp-is-segal C seg-C x y c alpha a1)
      (comp-is-segal C seg-C x y c alpha beta) (\ t → combined t (b , z)) (\ t → chosen t (b , z))
      (ap (hom C x y) K a0 alpha (\ k → comp-is-segal C seg-C x y c k a1)
        (rev (hom C x y) alpha a0
          (ap (hom (B → C) (diag x) (S F)) (hom C x y) eps-base (second (first (base-limits (S F))))
            (\ k t → k t b) (chosen-limit-counit-is-cone funext B C seg-C base-limits (S F)))))
      (ap (hom C y c) K a1 beta (comp-is-segal C seg-C x y c alpha)
        (rev (hom C y c) beta a1 (fiberwise-right-kan-counit-is-fiber-leg F b z)))
      (functors-pres-comp (E → C) C seg-Ef seg-C (\ k → k (b , z)) (constant E C x) (pull (S F)) F
        (ap-hom (B → C) (E → C) pull (diag x) (S F) eps-base) eps-fiber)
      (ap X K combined chosen (\ k t → k t (b , z))
        (transposing-counit-of-composite C (B → C) (E → C) seg-Bf seg-Ef diag R pull S adj-R adj-S F))

#def grothendieck-fubini-colimit-leg
  uses (funext extext seg-C inner-P cocartesian-P base-colimits fiber-colimits)
  ( F : total-type B P → C)
  ( b : B)
  ( z : P b)
  : comp-is-segal C seg-C (F (b , z)) (diagram-of-fiber-colimits F b) (iterated-colimit F)
      (\ t → second (first (fiber-colimits F b)) t z)
      (\ t → second (first (base-colimits (diagram-of-fiber-colimits F))) t b)
    =_{hom C (F (b , z)) (iterated-colimit F)}
      (\ t → second (first (grothendieck-fubini-colimit F)) t (b , z))
  :=
    let E : U := total-type B P in
    let pi : E → B := projection-total-type B P in
    let diag : C → B → C := constant B C in
    let pull : (B → C) → E → C := right-kan-precompose E B C pi in
    let L : (E → C) → B → C := diagram-of-fiber-colimits in
    let M : (B → C) → C := chosen-colimit-functor B C base-colimits in
    let adj-L : is-transposing-adj (E → C) (B → C) L pull :=
      is-transposing-adj-fiberwise-left-kan B C P inner-P seg-C funext extext cocartesian-P fiber-colimits in
    let adj-M : is-transposing-adj (B → C) C M diag :=
      is-transposing-adj-chosen-colimits funext B C seg-C base-colimits in
    let x : C := F (b , z) in
    let y : C := L F b in
    let c : C := iterated-colimit F in
    let eta-fiber : hom (E → C) F (pull (L F)) := transposing-unit-component (E → C) (B → C) L pull adj-L F in
    let eta-base : hom (B → C) (L F) (diag c) := transposing-unit-component (B → C) C M diag adj-M (L F) in
    let alpha : hom C x y := \ t → eta-fiber t (b , z) in
    let beta : hom C y c := \ t → eta-base t b in
    let a0 : hom C x y := \ t → second (first (fiber-colimits F b)) t z in
    let a1 : hom C y c := \ t → second (first (base-colimits (L F))) t b in
    let K : U := hom C x c in
    let X : U := hom (E → C) F (constant E C c) in
    let seg-Bf : is-segal (B → C) := is-segal-function-type funext B (\ _ → C) (\ _ → seg-C) in
    let seg-Ef : is-segal (E → C) := is-segal-function-type funext E (\ _ → C) (\ _ → seg-C) in
    let combined : X := comp-is-segal (E → C) seg-Ef F (pull (L F)) (constant E C c)
      eta-fiber (ap-hom (B → C) (E → C) pull (L F) (diag c) eta-base) in
    let chosen : X := second (first (grothendieck-fubini-colimit F)) in
    quadruple-concat K (comp-is-segal C seg-C x y c a0 a1) (comp-is-segal C seg-C x y c alpha a1)
      (comp-is-segal C seg-C x y c alpha beta) (\ t → combined t (b , z)) (\ t → chosen t (b , z))
      (ap (hom C x y) K a0 alpha (\ k → comp-is-segal C seg-C x y c k a1)
        (rev (hom C x y) alpha a0 (fiberwise-left-kan-unit-is-fiber-leg F b z)))
      (ap (hom C y c) K a1 beta (comp-is-segal C seg-C x y c alpha)
        (rev (hom C y c) beta a1
          (ap (hom (B → C) (L F) (diag c)) (hom C y c) eta-base (second (first (base-colimits (L F))))
            (\ k t → k t b) (chosen-colimit-unit-is-cocone funext B C seg-C base-colimits (L F)))))
      (functors-pres-comp (E → C) C seg-Ef seg-C (\ k → k (b , z)) F (pull (L F)) (constant E C c)
        eta-fiber (ap-hom (B → C) (E → C) pull (L F) (diag c) eta-base))
      (ap X K combined chosen (\ k t → k t (b , z))
        (transposing-unit-of-composite (E → C) (B → C) C seg-Ef seg-Bf L pull M diag adj-L adj-M F))

#variable total-limits : (F : total-type B P → C) → limit (total-type B P) C F
#variable total-colimits : (F : total-type B P → C) → colimit (total-type B P) C F

#def grothendieck-fubini-limit-comparison
  uses (funext extext seg-C inner-P cartesian-P base-limits fiber-limits total-limits)
  : Iso ((total-type B P → C) → C)
      (is-segal-function-type funext (total-type B P → C) (\ _ → C) (\ _ → seg-C))
      iterated-limit (chosen-limit-functor (total-type B P) C total-limits)
  :=
    let E : U := total-type B P in
    let L : C → E → C := constant E C in
    let R : (E → C) → C := chosen-limit-functor E C total-limits in
    let adj : is-transposing-adj C (E → C) L R := is-transposing-adj-chosen-limits funext E C seg-C total-limits in
    ( right-adjoint-comparison C (E → C) L iterated-limit R is-transposing-adj-iterated-limit adj
    , is-iso-right-adjoint-comparison funext C (E → C) L seg-C iterated-limit R is-transposing-adj-iterated-limit adj)

#def grothendieck-fubini-colimit-comparison
  uses (funext extext seg-C inner-P cocartesian-P base-colimits fiber-colimits total-colimits)
  : Iso ((total-type B P → C) → C)
      (is-segal-function-type funext (total-type B P → C) (\ _ → C) (\ _ → seg-C))
      iterated-colimit (chosen-colimit-functor (total-type B P) C total-colimits)
  :=
    let E : U := total-type B P in
    let R : C → E → C := constant E C in
    let L : (E → C) → C := chosen-colimit-functor E C total-colimits in
    let adj : is-transposing-adj (E → C) C L R := is-transposing-adj-chosen-colimits funext E C seg-C total-colimits in
    ( left-adjoint-comparison (E → C) C R iterated-colimit L is-transposing-adj-iterated-colimit adj
    , is-iso-left-adjoint-comparison funext (E → C) C R seg-C iterated-colimit L is-transposing-adj-iterated-colimit adj)

#def grothendieck-fubini-limit-comparison-preserves-cone
  uses (funext extext seg-C inner-P cartesian-P base-limits fiber-limits total-limits)
  ( F : total-type B P → C)
  : comp-is-segal (total-type B P → C)
      (is-segal-function-type funext (total-type B P) (\ _ → C) (\ _ → seg-C))
      (constant (total-type B P) C (iterated-limit F))
      (constant (total-type B P) C (chosen-limit-functor (total-type B P) C total-limits F)) F
      (\ t _ → first grothendieck-fubini-limit-comparison t F)
      (second (first (total-limits F)))
    = second (first (grothendieck-fubini-limit F))
  :=
    let E : U := total-type B P in
    let diag : C → E → C := constant E C in
    let R : (E → C) → C := chosen-limit-functor E C total-limits in
    let adj : is-transposing-adj C (E → C) diag R := is-transposing-adj-chosen-limits funext E C seg-C total-limits in
    let seg-Ef : is-segal (E → C) := is-segal-function-type funext E (\ _ → C) (\ _ → seg-C) in
    let h : hom (E → C) (diag (iterated-limit F)) (diag (R F)) :=
      \ t _ → first grothendieck-fubini-limit-comparison t F in
    let compose : hom (E → C) (diag (R F)) F → hom (E → C) (diag (iterated-limit F)) F :=
      comp-is-segal (E → C) seg-Ef (diag (iterated-limit F)) (diag (R F)) F h in
    let eps : hom (E → C) (diag (R F)) F := transposing-counit-component C (E → C) diag R adj F in
    let chosen : hom (E → C) (diag (R F)) F := second (first (total-limits F)) in
    concat (hom (E → C) (diag (iterated-limit F)) F) (compose chosen) (compose eps)
      (second (first (grothendieck-fubini-limit F)))
      (ap (hom (E → C) (diag (R F)) F) (hom (E → C) (diag (iterated-limit F)) F) chosen eps compose
        (rev (hom (E → C) (diag (R F)) F) eps chosen (chosen-limit-counit-is-cone funext E C seg-C total-limits F)))
      (right-adjoint-comparison-preserves-counit C (E → C) diag seg-C seg-Ef iterated-limit R
        is-transposing-adj-iterated-limit adj F)

#def grothendieck-fubini-colimit-comparison-preserves-cocone
  uses (funext extext seg-C inner-P cocartesian-P base-colimits fiber-colimits total-colimits)
  ( F : total-type B P → C)
  : comp-is-segal (total-type B P → C)
      (is-segal-function-type funext (total-type B P) (\ _ → C) (\ _ → seg-C))
      F (constant (total-type B P) C (iterated-colimit F))
      (constant (total-type B P) C (chosen-colimit-functor (total-type B P) C total-colimits F))
      (second (first (grothendieck-fubini-colimit F)))
      (\ t _ → first grothendieck-fubini-colimit-comparison t F)
    = second (first (total-colimits F))
  :=
    let E : U := total-type B P in
    let diag : C → E → C := constant E C in
    let L : (E → C) → C := chosen-colimit-functor E C total-colimits in
    let adj : is-transposing-adj (E → C) C L diag :=
      is-transposing-adj-chosen-colimits funext E C seg-C total-colimits in
    let seg-Ef : is-segal (E → C) := is-segal-function-type funext E (\ _ → C) (\ _ → seg-C) in
    let h : hom (E → C) (diag (iterated-colimit F)) (diag (L F)) :=
      \ t _ → first grothendieck-fubini-colimit-comparison t F in
    let eta : hom (E → C) F (diag (L F)) := transposing-unit-component (E → C) C L diag adj F in
    concat (hom (E → C) F (diag (L F)))
      (comp-is-segal (E → C) seg-Ef F (diag (iterated-colimit F)) (diag (L F))
        (second (first (grothendieck-fubini-colimit F))) h)
      eta (second (first (total-colimits F)))
      (left-adjoint-comparison-preserves-unit (E → C) C diag seg-Ef seg-C iterated-colimit L
        is-transposing-adj-iterated-colimit adj F)
      (chosen-colimit-unit-is-cocone funext E C seg-C total-colimits F)

#end grothendieck-fubini
```
