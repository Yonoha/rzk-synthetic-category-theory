# The equivalence criterion for Rezk types

[HTT §1.2.10, printed p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
characterizes equivalence by full faithfulness and essential surjectivity.
Here we give the internal criterion for Rezk types. Full faithfulness says that
each actual map on arrows is an equivalence. For each target object we ask
for an object of the source and an isomorphism from its image. We prove that
this type of witnesses is a proposition under full faithfulness.
The criterion takes extension extensionality (`ExtExt`) as its only
additional axiom parameter. It uses no truncation axiom.

This is a synthetic counterpart to the
[enriched criterion](https://github.com/higher-category-formalization/lean-formalizations/pull/545).
The comparison with H-valued hom objects across models remains open.
The embedding step follows the argument suggested in
[sHoTT #156](https://github.com/rzk-lang/sHoTT/issues/156). We state the
hom hypothesis directly, as in [sHoTT #194](https://github.com/rzk-lang/sHoTT/pull/194),
without requiring its proposed predicate at the current pin.

## Reflecting isomorphisms

An equivalence on endomorphisms reflects the inverse equations. An
equivalence on arrows in the reverse direction lifts a chosen inverse.
This argument only needs the Segal hypotheses.

```rzk
#lang rzk-1

#section reflection-of-segal-isomorphisms

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variable full-F : (x y : A) →
  is-equiv (hom A x y) (hom B (F x) (F y)) (ap-hom A B F x y)

#def reflect-composite-identity-on-homs uses (A B seg-A seg-B F full-F)
  ( x y : A)
  ( f : hom A x y)
  ( g : hom A y x)
  ( p : has-retraction-arrow B seg-B (F x) (F y)
      (ap-hom A B F x y f) (ap-hom A B F y x g))
  : has-retraction-arrow A seg-A x y f g
  :=
    let H := hom B (F x) (F x) in
    let q := ap-hom A B F x x in
    let c := comp-is-segal A seg-A x y x f g in
    let d := comp-is-segal B seg-B (F x) (F y) (F x)
      (ap-hom A B F x y f) (ap-hom A B F y x g) in
    ap-cancel-has-retraction (hom A x x) H q (first (full-F x x)) c (id-hom A x)
      (concat H (q c) d (id-hom B (F x))
        (rev H d (q c) (functors-pres-comp A B seg-A seg-B F x y x f g)) p)

#def reflect-iso-arrow-on-homs uses (extext A B seg-A seg-B F full-F)
  ( x y : A)
  ( f : hom A x y)
  ( i : is-iso-arrow B seg-B (F x) (F y) (ap-hom A B F x y f))
  : is-iso-arrow A seg-A x y f
  :=
    let h := ap-hom A B F x y f in
    let inv := has-inverse-arrow-is-iso-arrow extext B seg-B (F x) (F y) h i in
    let g := first (second (full-F y x)) (first inv) in
    let k := ap-hom A B F y x g in
    let laws := transport-rev (hom B (F y) (F x))
      (\ t → product (has-retraction-arrow B seg-B (F x) (F y) h t)
                     (has-section-arrow B seg-B (F x) (F y) h t))
      k (first inv) (second (second (full-F y x)) (first inv)) (second inv) in
    ( (g , reflect-composite-identity-on-homs x y f g (first laws))
    , (g , reflect-composite-identity-on-homs y x g f (second laws)))

#def is-equiv-ap-iso-segal-map-on-homs uses (extext A B seg-A seg-B F full-F)
  ( x y : A)
  : is-equiv (Iso A seg-A x y) (Iso B seg-B (F x) (F y))
      (ap-iso-segal-map A B seg-A seg-B F x y)
  :=
    let Uxy := hom A x y in
    let Vxy := hom B (F x) (F y) in
    let P := is-iso-arrow A seg-A x y in
    let Q := is-iso-arrow B seg-B (F x) (F y) in
    let u := ap-hom A B F x y in
    let proofs := total-equiv-family-of-equiv Uxy P (\ f → Q (u f))
      (\ f → equiv-iff-is-prop-is-prop (P f) (Q (u f))
        (is-prop-is-iso-arrow extext A seg-A x y f)
        (is-prop-is-iso-arrow extext B seg-B (F x) (F y) (u f))
        (ap-hom-is-iso-arrow A B seg-A seg-B F x y f , reflect-iso-arrow-on-homs x y f)) in
    let arrows := equiv-total-pullback-is-equiv Uxy Vxy u (full-F x y) Q in
    is-equiv-comp (Iso A seg-A x y) (Σ (f : Uxy) , Q (u f)) (Iso B seg-B (F x) (F y))
      (first proofs) (second proofs) (first arrows) (second arrows)

#end reflection-of-segal-isomorphisms
```

## From full faithfulness to an embedding

For Rezk types, paths and isomorphisms agree. The naturality of this
identification on the underlying arrows lifts to isomorphisms because
the witness of invertibility is a proposition. Cancelling the target
identification gives the equivalence on paths.

```rzk
#section full-faithfulness-of-rezk-map

#variable extext : ExtExt
#variables A B : U
#variable rezk-A : is-rezk A
#variable rezk-B : is-rezk B
#variable F : A → B
#variable full-F : (x y : A) →
  is-equiv (hom A x y) (hom B (F x) (F y)) (ap-hom A B F x y)

#def is-emb-rezk-map-on-homs uses (extext A B rezk-A rezk-B F full-F)
  : is-emb A B F
  := \ x y →
    let S := first rezk-A in
    let T := first rezk-B in
    let I := Iso A S x y in
    let J := Iso B T (F x) (F y) in
    let u := iso-eq A S x y in
    let v := iso-eq B T (F x) (F y) in
    let G := ap-iso-segal-map A B S T F x y in
    let p := ap A B x y F in
    let compare : (e : x = y) → G (u e) = v (p e) :=
      \ e → subtype-eq-reflection (hom B (F x) (F y)) (is-iso-arrow B T (F x) (F y))
        (is-prop-is-iso-arrow extext B T (F x) (F y))
        (G (u e)) (v (p e)) (compute-ap-hom-of-iso-eq A B S T F x y e) in
    is-equiv-right-factor (x = y) (F x = F y) J p v (second rezk-B (F x) (F y))
      (is-equiv-rev-homotopy (x = y) J (\ e → G (u e)) (\ e → v (p e)) compare
        (is-equiv-comp (x = y) I J u (second rezk-A x y)
          G (is-equiv-ap-iso-segal-map-on-homs extext A B S T F full-F x y)))
```

## The object fibers and the criterion

Rezk completeness in the target identifies each path fiber with the
corresponding type of objects equipped with an isomorphism. The embedding
theorem makes both types propositions. Thus asking for inhabitants in
the presence of full faithfulness imposes no extra choice of representatives.

```rzk
#def equiv-fib-iso-fib-rezk-map uses (A B rezk-B F)
  ( b : B)
  : Equiv (fib A B F b) (Σ (a : A) , Iso B (first rezk-B) (F a) b)
  :=
    total-equiv-family-of-equiv A (\ a → F a = b) (\ a → Iso B (first rezk-B) (F a) b)
      (\ a → (iso-eq B (first rezk-B) (F a) b , second rezk-B (F a) b))

#def is-prop-iso-fib-rezk-map-on-homs uses (extext A B rezk-A rezk-B F full-F)
  ( b : B)
  : is-prop (Σ (a : A) , Iso B (first rezk-B) (F a) b)
  :=
    is-prop-Equiv-is-prop' (fib A B F b) (Σ (a : A) , Iso B (first rezk-B) (F a) b)
      (equiv-fib-iso-fib-rezk-map b)
      (is-prop-fib-is-emb A B F is-emb-rezk-map-on-homs b)

#def is-equiv-rezk-map-from-homs-and-objects uses (extext A B rezk-A rezk-B F full-F)
  ( objects : (b : B) → Σ (a : A) , Iso B (first rezk-B) (F a) b)
  : is-equiv A B F
  :=
    is-equiv-is-contr-map A B F
      (\ b → is-contr-is-inhabited-fib-is-emb A B F is-emb-rezk-map-on-homs b
        (first (objects b) ,
          eq-iso-is-rezk B rezk-B (F (first (objects b))) b (second (objects b))))

#end full-faithfulness-of-rezk-map

#def iff-equiv-rezk-map-homs-and-objects
  ( extext : ExtExt)
  ( A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( F : A → B)
  : iff (is-equiv A B F)
      (product
        ((x y : A) → is-equiv (hom A x y) (hom B (F x) (F y)) (ap-hom A B F x y))
        ((b : B) → Σ (a : A) , Iso B (first rezk-B) (F a) b))
  :=
    ( (\ e →
        ( is-equiv-ap-hom-is-equiv extext A B F e
        , \ b → first (equiv-fib-iso-fib-rezk-map A B rezk-B F b)
            (first (second e) b , second (second e) b)))
    , (\ (ff , es) → is-equiv-rezk-map-from-homs-and-objects extext A B rezk-A rezk-B F ff es))
```
