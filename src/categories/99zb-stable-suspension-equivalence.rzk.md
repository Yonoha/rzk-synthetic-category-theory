# Suspension is an equivalence in a stable Rezk type

The two chosen-square comparisons identify each composite of suspension
and loop with the identity objectwise. Rezk completeness converts these
isomorphisms into the two homotopies for the inverse. This gives the
stability-to-suspension-equivalence direction of Cnossen, *Stable Homotopy
Theory and Higher Algebra*, Theorem 4.2.2, and Lurie, *Higher Algebra*, §1.1.2.

```rzk
#lang rzk-1

#section stable-suspension-equivalence

#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variable z : A
#variable zero-z : is-zero-object A z

#def is-equiv-suspension-chosen-stable-rezk uses (extext A rezk-A z zero-z)
  ( stable : has-chosen-stable-structure extext A (first rezk-A) z zero-z)
  ( S O : A → A)
  ( suspension-squares : (x : A) → is-suspension-square extext A (first rezk-A) z zero-z x (S x))
  ( loop-squares : (y : A) → is-loop-square extext A (first rezk-A) z zero-z y (O y))
  : is-equiv A A S
  :=
    let seg-A := first rezk-A in
    second (equiv-has-inverse A A S O
      (\ x → rev A x (O (S x))
        (eq-iso-is-rezk A rezk-A x (O (S x))
          (iso-to-loop-of-suspension extext A seg-A z zero-z stable
            x (S x) (O (S x)) (suspension-squares x) (loop-squares (S x)))))
      (\ y → eq-iso-is-rezk A rezk-A (S (O y)) y
        (iso-from-suspension-of-loop extext A seg-A z zero-z stable
          y (O y) (S (O y)) (loop-squares y) (suspension-squares (O y)))))

#end stable-suspension-equivalence
```
