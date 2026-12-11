# The natural loop action with its unit normalization specified

```rzk
#lang rzk-1

#section chosen-normalized-loop-action

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable x : A

#def unit-normalized-loop-action-type uses (extext A seg-A z zero-z fibers x)
  ( p : coslice A x)
  : U
  :=
    let (v , f) := p in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers (O x) v) in
    eval (ap-hom A A O x v f) =
      marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x v f

#def unit-normalized-loop-action-type-is-covariant uses (extext A seg-A z zero-z fibers x)
  : is-covariant (coslice A x) unit-normalized-loop-action-type
  :=
    let S := coslice A x in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let v := \ ((d , _) : S) → d in
    let H := \ (p : S) → hom A t (v p) in
    let b := \ (p : S) → zero-morphism A seg-A z zero-z t (v p) in
    let base := is-covariant-substitution-is-covariant A S (hom A t)
      (is-covariant-representable-is-segal A seg-A t) v in
    let paths := is-covariant-section-paths extext S H base b b in
    let C := \ (p : S) → b p = b p in
    let actual := \ ((d , f) : S) →
      first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t d) (ap-hom A A O x d f) in
    let action := \ ((d , f) : S) →
      marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x d f in
    is-covariant-section-paths extext S C paths actual action

#def explicit-loop-action-unit uses (extext A seg-A z zero-z fibers x)
  : unit-normalized-loop-action-type (x , id-hom A x)
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x in
    let t := first loops in
    let W := hom A t x in
    let b := zero-morphism A seg-A z zero-z t x in
    let raw := first (second loops) in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) in
    let at-id := eval (id-hom A t) in
    let target := marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x x (id-hom A x) in
    concat (b = b) at-id raw target
      (represented-loop-at-identity-is-chosen-null extext A seg-A z zero-z t x raw)
      (rev (b = b) target raw (pointed-postcomposition-action-at-identity extext A seg-A z zero-z t x raw))

#def unit-normalized-loop-action-data uses (funext extext A seg-A z zero-z fibers x)
  : Σ (H : (p : coslice A x) → unit-normalized-loop-action-type p) ,
    H (x , id-hom A x) = explicit-loop-action-unit
  :=
    let e := dependent-yoneda-lemma' funext A seg-A x unit-normalized-loop-action-type
      unit-normalized-loop-action-type-is-covariant in
    (first (second e) explicit-loop-action-unit , second (second e) explicit-loop-action-unit)

#end chosen-normalized-loop-action
```
