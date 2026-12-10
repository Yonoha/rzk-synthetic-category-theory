# Chosen suspension and loop squares

The chosen cofiber of the arrow into zero supplies suspension.
The chosen fiber of the arrow out of zero supplies looping. Transport
along the relevant contracted hom type carries the chosen coherence and
universal property to the canonical leg in both cases. With both
choices, the selected squares give the transposing adjunction.
A chosen stable structure supplies both choices, and Rezk completeness
together with stability gives the suspension equivalence. See Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Definition 4.1.6, Lemma
4.1.7 and Theorem 4.2.2, and Lurie, *Higher Algebra*, §1.1.2.

```rzk
#lang rzk-1

#section suspension-and-loop-choices

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def chosen-suspension-square-from-cofibers uses (extext A seg-A z zero-z)
  ( cofibers : has-chosen-cofibers extext A seg-A z zero-z)
  ( x : A)
  : Σ (sx : A) , is-suspension-square extext A seg-A z zero-z x sx
  :=
    let to-zero : hom A x z := first (second zero-z x) in
    let (sx , (g , witness)) := cofibers x z to-zero in
    let canonical-g : hom A z sx := first (first zero-z sx) in
    let zero := zero-morphism A seg-A z zero-z x sx in
    let family : hom A z sx → U :=
      \ k →
        Σ (h : comp-is-segal A seg-A x z sx to-zero k = zero) ,
          is-cofiber-square-with-zero-object extext A seg-A x z z sx zero-z to-zero k h in
    ( sx
    , transport (hom A z sx) family g canonical-g
        ( all-elements-equal-is-contr
          (hom A z sx) (first zero-z sx) g canonical-g)
        witness)

#def chosen-loop-square-from-fibers uses (extext A seg-A z zero-z)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  ( y : A)
  : Σ (oy : A) , is-loop-square extext A seg-A z zero-z y oy
  :=
    let from-zero : hom A z y := first (first zero-z y) in
    let (oy , (i , witness)) := fibers z y from-zero in
    let canonical-i : hom A oy z := first (second zero-z oy) in
    let zero := zero-morphism A seg-A z zero-z oy y in
    let family : hom A oy z → U :=
      \ k →
        Σ (h : comp-is-segal A seg-A oy z y k from-zero = zero) ,
          is-fiber-square-with-zero-object extext A seg-A oy z z y zero-z k from-zero h in
    ( oy
    , transport (hom A oy z) family i canonical-i
        ( all-elements-equal-is-contr
          (hom A oy z) (second zero-z oy) i canonical-i)
        witness)

#def is-transposing-adj-chosen-suspension-loop uses (extext A seg-A z zero-z)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  ( cofibers : has-chosen-cofibers extext A seg-A z zero-z)
  : is-transposing-adj A A
      (\ x → first (chosen-suspension-square-from-cofibers cofibers x))
      (\ y → first (chosen-loop-square-from-fibers fibers y))
  :=
    let suspension := chosen-suspension-square-from-cofibers cofibers in
    let loop-square := chosen-loop-square-from-fibers fibers in
    is-transposing-adj-suspension-loop extext A seg-A z zero-z
      (\ x → first (suspension x)) (\ y → first (loop-square y))
      (\ x → second (suspension x)) (\ y → second (loop-square y))

#variable stable : has-chosen-stable-structure extext A seg-A z zero-z

#def chosen-suspension-square-from-stability uses (extext A seg-A z zero-z stable)
  ( x : A)
  : Σ (sx : A) , is-suspension-square extext A seg-A z zero-z x sx
  := chosen-suspension-square-from-cofibers (first (second stable)) x

#def chosen-loop-square-from-stability uses (extext A seg-A z zero-z stable)
  ( y : A)
  : Σ (oy : A) , is-loop-square extext A seg-A z zero-z y oy
  := chosen-loop-square-from-fibers (first stable) y

#end suspension-and-loop-choices

#def chosen-suspension-equivalence-from-stability
  ( extext : ExtExt)
  ( A : U)
  ( rezk-A : is-rezk A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( stable : has-chosen-stable-structure extext A (first rezk-A) z zero-z)
  : Σ (S : A → A) , Σ (O : A → A) , Σ (e : is-equiv A A S) ,
      product
        ( product
          ((x : A) → is-suspension-square extext A (first rezk-A) z zero-z x (S x))
          ((y : A) → is-loop-square extext A (first rezk-A) z zero-z y (O y)))
        ( product (first (first e) = O) (first (second e) = O))
  :=
    let suspension := chosen-suspension-square-from-stability extext A (first rezk-A) z zero-z stable in
    let loop-square := chosen-loop-square-from-stability extext A (first rezk-A) z zero-z stable in
    let S : A → A := \ x → first (suspension x) in
    let O : A → A := \ y → first (loop-square y) in
    let suspension-squares := \ (x : A) → second (suspension x) in
    let loop-squares := \ (y : A) → second (loop-square y) in
    let e := is-equiv-suspension-chosen-stable-rezk extext A rezk-A z zero-z stable
      S O suspension-squares loop-squares in
    ( S , (O , (e , ((suspension-squares , loop-squares) , (refl , refl)))))
```
