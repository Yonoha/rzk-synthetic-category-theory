# The suspension of a loop in a stable structure

Stability lets a chosen loop square also serve as a suspension square
with the same nullhomotopy. Mapping out of the two suspension objects
gives the same mapping-space fiber. Covariant Yoneda identifies the
representing objects, giving the objectwise counit-side comparison in
Cnossen, *Stable Homotopy Theory and Higher Algebra*, Theorem 4.2.2.
See also Lurie, *Higher Algebra*, §1.1.2.

```rzk
#lang rzk-1

#section compare-covariant-representables

#variable A : U
#variable seg-A : is-segal A
#variables a b : A
#variable hom-equiv : (t : A) → Equiv (hom A b t) (hom A a t)

#def iso-from-covariant-hom-equivalences uses (A seg-A a b hom-equiv)
  : Iso A seg-A a b
  :=
    let inverse-equiv : (t : A) → Equiv (hom A a t) (hom A b t) :=
      \ t → inv-equiv (hom A b t) (hom A a t) (hom-equiv t) in
    let f := first (hom-equiv b) (id-hom A b) in
    let g := first (inverse-equiv a) (id-hom A a) in
    let gf := comp-is-segal A seg-A a b a f g in
    let fg := comp-is-segal A seg-A b a b g f in
    let gf-is-id := concat (hom A a a) gf (first (hom-equiv a) g) (id-hom A a)
      (yon-evid-twice-pointwise A seg-A b (hom A a)
        (is-covariant-representable-is-segal A seg-A a) (\ t → first (hom-equiv t)) a g)
      (inv-equiv-cancel' (hom A b a) (hom A a a) (hom-equiv a) (id-hom A a)) in
    let fg-is-id := concat (hom A b b) fg (first (inverse-equiv b) f) (id-hom A b)
      (yon-evid-twice-pointwise A seg-A a (hom A b)
        (is-covariant-representable-is-segal A seg-A b) (\ t → first (inverse-equiv t)) b f)
      (inv-equiv-cancel (hom A b b) (hom A a b) (hom-equiv b) (id-hom A b)) in
    (f , ((g , gf-is-id) , (g , fg-is-id)))

#end compare-covariant-representables

#section compare-suspension-of-loop

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def iso-from-suspension-of-loop uses (extext A seg-A z zero-z)
  ( stable : has-chosen-stable-structure extext A seg-A z zero-z)
  ( y oy soy : A)
  ( loop : is-loop-square extext A seg-A z zero-z y oy)
  ( suspension : is-suspension-square extext A seg-A z zero-z oy soy)
  : Iso A seg-A soy y
  :=
    let to-zero := first (second zero-z oy) in
    let from-zero-to-y := first (first zero-z y) in
    let from-zero-to-soy := first (first zero-z soy) in
    let agreement := second (second stable) in
    let y-cofiber-property :=
      first (agreement oy z y to-zero from-zero-to-y (first loop)) (second loop) in
    iso-from-covariant-hom-equivalences A seg-A soy y
      (\ t →
        let fiber-type := fib (hom A z t) (hom A oy t)
          (\ u → comp-is-segal A seg-A oy z t to-zero u)
          (zero-morphism A seg-A z zero-z oy t) in
        let y-comparison := equiv-hom-cofiber-is-cofiber-square extext A seg-A oy z z y zero-z
          to-zero from-zero-to-y (first loop) y-cofiber-property t in
        let soy-comparison := equiv-hom-cofiber-is-cofiber-square extext A seg-A oy z z soy zero-z
          to-zero from-zero-to-soy (first suspension) (second suspension) t in
        equiv-comp (hom A y t) fiber-type (hom A soy t) y-comparison
          (inv-equiv (hom A soy t) fiber-type soy-comparison))

#end compare-suspension-of-loop
```
