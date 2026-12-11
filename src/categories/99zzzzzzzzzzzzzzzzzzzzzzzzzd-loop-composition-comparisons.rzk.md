# Composition comparisons for the chosen loop classifier

```rzk
#lang rzk-1

#section loop-composition-comparisons

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables y v : A
#variable g : hom A y v

#def composite-loop-certificate-data
  uses (extext A seg-A z zero-z fibers y v g)
  ( x : A)
  ( f : hom A x y)
  : let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    let zz := zero-morphism A seg-A z zero-z t v in
    let C := zz = zz in
    Σ (a : C) , Σ (b : C) , product (a = b) (a = b)
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let H := hom A t (O v) in
    let zero := zero-morphism A seg-A z zero-z t in
    let C := zero v = zero v in
    let L := comp-is-segal A seg-A x y v f g in
    let F := ap-hom A A O x y f in
    let G := ap-hom A A O y v g in
    let h := comp-is-segal A seg-A t (O y) (O v) F G in
    let k := ap-hom A A O x v L in
    let evaluate := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let Q := zero y = zero y in
    let alpha := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t y) F in
    let P := postcomp-is-segal A seg-A y v g t in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t y v g in
    let post := \ (e : Q) →
      change-cone-path-endpoints (hom A t v) (P (zero y)) (P (zero y)) (zero v) (zero v)
        (ap (hom A t y) (hom A t v) (zero y) (zero y) P e) m m in
    let ell := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)) in
    let q := square-action-on-an-apex-loop extext A seg-A z zero-z fibers x y ell f in
    let q0 := square-action-on-an-apex-loop extext A seg-A z zero-z fibers x v ell L in
    let compare := ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f g in
    let direct := concat C (evaluate h) (evaluate k) q0 (ap H C h k evaluate compare)
      (represented-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x v L) in
    let raw := conjugate-loop-along-path (hom A t v) (zero v) (P (zero y))
      (rev (hom A t v) (P (zero y)) (zero v) m)
      (ap (hom A t y) (hom A t v) (zero y) (zero y) P alpha) in
    let st := concat C (evaluate h) raw (post alpha)
      (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t y v g F)
      (conjugated-postcomposition-action-as-marked-face extext A seg-A z zero-z t y v g alpha) in
    let sequential := triple-concat C (evaluate h) (post alpha) (post q) q0 st
      (ap Q C alpha q post (represented-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x y f))
      (composed-actual-loop-actions-compare-by-pointed-associativity extext A seg-A z zero-z t x y v f g ell) in
    (evaluate h , (q0 , (direct , sequential)))

#def composite-loop-certificate
  uses (extext A seg-A z zero-z fibers y v g)
  ( x : A)
  ( f : hom A x y)
  : U
  :=
    let (_ , (_ , (direct , sequential))) := composite-loop-certificate-data x f in
    direct = sequential

#def composite-loop-certificate-is-contravariant
  uses (extext A seg-A z zero-z fibers y v g)
  : is-contravariant (slice A y) (\ (x , f) → composite-loop-certificate x f)
  :=
    let S := slice A y in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let source := \ ((x , _) : S) → O x in
    let H := \ (u : S) → hom A (source u) v in
    let hz := \ (u : S) → zero-morphism A seg-A z zero-z (source u) v in
    let f1 := is-contravariant-substitution-is-contravariant A S (\ t → hom A t v)
      (is-contravariant-representable-is-segal A seg-A v) source in
    let f2 := is-contravariant-section-paths extext S H f1 hz hz in
    let C := \ (u : S) → hz u = hz u in
    let data := \ ((x , h) : S) → composite-loop-certificate-data x h in
    let a := \ (u : S) → first (data u) in
    let b := \ (u : S) → first (second (data u)) in
    let f3 := is-contravariant-section-paths extext S C f2 a b in
    let l := \ (u : S) → first (second (second (data u))) in
    let r := \ (u : S) → second (second (second (data u))) in
    is-contravariant-section-paths extext S (\ u → a u = b u) f3 l r

#def reduce-composite-loop-certificate-to-unit
  uses (extext A seg-A z zero-z fibers y v g)
  ( funext : FunExt)
  ( unit-proof : composite-loop-certificate y (id-hom A y))
  ( x : A)
  ( f : hom A x y)
  : composite-loop-certificate x f
  :=
    let C := \ ((x' , f') : slice A y) → composite-loop-certificate x' f' in
    let E := contra-dependent-yoneda-lemma' funext A seg-A y C composite-loop-certificate-is-contravariant in
    let ev := contra-dependent-evid A y C in
    (first (first E)) unit-proof (x , f)

#end loop-composition-comparisons

#def reduce-composite-loop-comparison-to-two-units
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( fibers : has-chosen-fibers extext A seg-A z zero-z)
  ( y : A)
  ( at-unit : composite-loop-certificate extext A seg-A z zero-z fibers y y (id-hom A y) y (id-hom A y))
  ( x v : A)
  ( f : hom A x y)
  ( g : hom A y v)
  : composite-loop-certificate extext A seg-A z zero-z fibers y v g x f
  :=
    let S := coslice A y in
    let id := id-hom A y in
    let t := looped-object-of-recovery extext A seg-A z zero-z fibers y in
    let target := \ ((r , _) : S) → r in
    let H := \ (u : S) → hom A t (target u) in
    let hz := \ (u : S) → zero-morphism A seg-A z zero-z t (target u) in
    let f1 := is-covariant-substitution-is-covariant A S (hom A t)
      (is-covariant-representable-is-segal A seg-A t) target in
    let f2 := is-covariant-section-paths extext S H f1 hz hz in
    let C := \ (u : S) → hz u = hz u in
    let data := \ ((r , h) : S) → composite-loop-certificate-data extext A seg-A z zero-z fibers y r h y id in
    let a := \ (u : S) → first (data u) in
    let b := \ (u : S) → first (second (data u)) in
    let f3 := is-covariant-section-paths extext S C f2 a b in
    let l := \ (u : S) → first (second (second (data u))) in
    let r := \ (u : S) → second (second (second (data u))) in
    let f4 := is-covariant-section-paths extext S (\ u → a u = b u) f3 l r in
    let K := \ (u : S) → l u = r u in
    let ev := dependent-evid A y K in
    let E := dependent-yoneda-lemma' funext A seg-A y K f4 in
    let step := (first (first E)) at-unit (v , g) in
    reduce-composite-loop-certificate-to-unit extext A seg-A z zero-z fibers y v g funext step x f
```
