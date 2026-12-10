# The loop of a suspension in a stable structure

Stability allows a chosen suspension square to serve as a loop square
with the same coherence. Mapping into the two loop objects gives the
same mapping-space fiber. Contravariant Yoneda evaluates the comparison
at the identity and supplies its inverse. This is the objectwise unit comparison
in the stability-to-equivalence direction of Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Theorem 4.2.2. See also Lurie, *Higher Algebra*, §1.1.2.

```rzk
#lang rzk-1

#section compare-contravariant-representables

#variable A : U
#variable seg-A : is-segal A
#variables a b : A
#variable hom-equiv : (t : A) → Equiv (hom A t a) (hom A t b)

#def iso-from-contravariant-hom-equivalences uses (A seg-A a b hom-equiv)
  : Iso A seg-A a b
  :=
    let inverse-equiv : (t : A) → Equiv (hom A t b) (hom A t a) :=
      \ t → inv-equiv (hom A t a) (hom A t b) (hom-equiv t) in
    let f := first (hom-equiv a) (id-hom A a) in
    let g := first (inverse-equiv b) (id-hom A b) in
    let gf := comp-is-segal A seg-A a b a f g in
    let fg := comp-is-segal A seg-A b a b g f in
    let gf-is-id := concat (hom A a a) gf (first (inverse-equiv a) f) (id-hom A a)
      (contra-yon-evid-twice-pointwise A seg-A b (\ t → hom A t a)
        (is-contravariant-representable-is-segal A seg-A a) (\ t → first (inverse-equiv t)) a f)
      (inv-equiv-cancel (hom A a a) (hom A a b) (hom-equiv a) (id-hom A a)) in
    let fg-is-id := concat (hom A b b) fg (first (hom-equiv b) g) (id-hom A b)
      (contra-yon-evid-twice-pointwise A seg-A a (\ t → hom A t b)
        (is-contravariant-representable-is-segal A seg-A b) (\ t → first (hom-equiv t)) b g)
      (inv-equiv-cancel' (hom A b a) (hom A b b) (hom-equiv b) (id-hom A b)) in
    (f , ((g , gf-is-id) , (g , fg-is-id)))

#end compare-contravariant-representables

#section compare-loop-of-suspension

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def iso-to-loop-of-suspension uses (extext A seg-A z zero-z)
  ( stable : has-chosen-stable-structure extext A seg-A z zero-z)
  ( x sx osx : A)
  ( suspension : is-suspension-square extext A seg-A z zero-z x sx)
  ( loop : is-loop-square extext A seg-A z zero-z sx osx)
  : Iso A seg-A x osx
  :=
    let from-zero := first (first zero-z sx) in
    let x-to-zero := first (second zero-z x) in
    let osx-to-zero := first (second zero-z osx) in
    let agreement := second (second stable) in
    let x-fiber-property :=
      second (agreement x z sx x-to-zero from-zero (first suspension)) (second suspension) in
    iso-from-contravariant-hom-equivalences A seg-A x osx
      (\ t →
        let fiber-type := fib (hom A t z) (hom A t sx)
          (\ u → comp-is-segal A seg-A t z sx u from-zero)
          (zero-morphism A seg-A z zero-z t sx) in
        let x-comparison := equiv-hom-fiber-is-fiber-square extext A seg-A x z z sx zero-z
          x-to-zero from-zero (first suspension) x-fiber-property t in
        let osx-comparison := equiv-hom-fiber-is-fiber-square extext A seg-A osx z z sx zero-z
          osx-to-zero from-zero (first loop) (second loop) t in
        equiv-comp (hom A t x) fiber-type (hom A t osx) x-comparison
          (inv-equiv (hom A t osx) fiber-type osx-comparison))

#end compare-loop-of-suspension
```
