# Base change and descent for sequential colimits

Pulling a sequential colimit in types back along a map into its
base gives the sequential colimit of the pulled-back stages.
The comparison below uses the existing flattening theorem and
makes the transition map on each fiber explicit. These are
type-level colimit calculations for the cartesian comparison in
[Sattler–Wärn, Lemma 4.4(6)–(7)](https://arxiv.org/pdf/2603.28688#page=14).

```rzk
#lang rzk-1

#section sequential-colimit-step-homotopy

#variable D : sequence-index → U
#variables step other : (n : sequence-index) → D n → D (sequence-next n)
#variable agreement : (n : sequence-index) → (x : D n) → other n x = step n x

#def colimit-map-from-step-homotopy uses (D step other agreement)
  : sequential-colimit D step → sequential-colimit D other
  :=
    let Q := sequential-colimit D other in
    let point := sequential-inclusion D other in
    rec-sequential-colimit D step Q point
      (\ n x →
        let m := sequence-next n in
        concat Q (point n x) (point m (other n x)) (point m (step n x))
          (sequential-glue D other n x)
          (ap (D m) Q (other n x) (step n x) (point m) (agreement n x)))

#def equiv-cocones-from-step-homotopy uses (D step other agreement)
  ( funext : FunExt)
  ( S : U)
  : Equiv (sequential-colimit-cocones D other S) (sequential-colimit-cocones D step S)
  :=
    let F := (n : sequence-index) → D n → S in
    let Mor : ((n : sequence-index) → D n → D (sequence-next n)) → F → U :=
      \ next f → (n : sequence-index) → (x : D n) → f n x = f (sequence-next n) (next n x) in
    total-equiv-family-of-equiv F (Mor other) (Mor step)
      (\ f →
        equiv-function-equiv-family funext sequence-index
          (\ n → (x : D n) → f n x = f (sequence-next n) (other n x))
          (\ n → (x : D n) → f n x = f (sequence-next n) (step n x))
          (\ n →
            let m := sequence-next n in
            equiv-function-equiv-family funext (D n)
              (\ x → f n x = f m (other n x)) (\ x → f n x = f m (step n x))
              (\ x → equiv-postconcat S (f n x) (f m (other n x)) (f m (step n x))
                (ap (D m) S (other n x) (step n x) (f m) (agreement n x)))))

#def is-equiv-colimit-map-from-step-homotopy uses (D step other agreement)
  ( funext : FunExt)
  : is-equiv (sequential-colimit D step) (sequential-colimit D other) colimit-map-from-step-homotopy
  :=
    let P := sequential-colimit D step in
    let Q := sequential-colimit D other in
    let q := colimit-map-from-step-homotopy in
    let point := sequential-inclusion D other in
    let cell : (n : sequence-index) → (x : D n) → point n x = point (sequence-next n) (step n x) :=
      \ n x →
        let m := sequence-next n in
        concat Q (point n x) (point m (other n x)) (point m (step n x))
          (sequential-glue D other n x)
          (ap (D m) Q (other n x) (step n x) (point m) (agreement n x)) in
    is-equiv-from-precomposition-tests P Q q
      (\ S →
        let F := (n : sequence-index) → D n → S in
        let H : F → U := \ f → (n : sequence-index) → (x : D n) → f n x = f (sequence-next n) (step n x) in
        let X := sequential-colimit-cocones D other S in
        let Y := sequential-colimit-cocones D step S in
        let a := equiv-restrict-to-sequential-colimit-cocone D other S funext in
        let b := equiv-restrict-to-sequential-colimit-cocone D step S funext in
        let e := equiv-cocones-from-step-homotopy funext S in
        let restrict : (Q → S) → P → S := \ k x → k (q x) in
        let compare : (k : Q → S) → first b (restrict k) = first e (first a k) :=
          \ k →
            let f : F := \ n x → k (point n x) in
            let p := second (first b (restrict k)) in
            let r := second (first e (first a k)) in
            let path : (n : sequence-index) → (x : D n) → p n x = r n x :=
              \ n x →
                let m := sequence-next n in
                let x0 := point n x in
                let x1 := point m (other n x) in
                let x2 := point m (step n x) in
                let over-source := sequential-glue D step n x in
                let first-cell := sequential-glue D other n x in
                let last-cell := ap (D m) Q (other n x) (step n x) (point m) (agreement n x) in
                let Hx := k x0 = k x2 in
                let old := ap P Q (sequential-inclusion D step n x)
                  (sequential-inclusion D step m (step n x)) q over-source in
                let beta := compute-rec-sequential-colimit-sequential-glue D step Q point cell n x in
                let first-image := ap Q S x0 x1 k first-cell in
                let last-image := ap Q S x1 x2 k last-cell in
                let last-path := ap (D m) S (other n x) (step n x) (f m) (agreement n x) in
                let expansion := concat S (k x0) (k x1) (k x2) first-image last-image in
                let first-two := concat Hx (p n x) (ap Q S x0 x2 k old) (ap Q S x0 x2 k (cell n x))
                  (ap-comp P Q S (sequential-inclusion D step n x) (sequential-inclusion D step m (step n x)) q k over-source)
                  (ap (x0 = x2) Hx old (cell n x) (ap Q S x0 x2 k) beta) in
                triple-concat Hx (p n x) (ap Q S x0 x2 k (cell n x)) expansion (r n x)
                  first-two
                  (ap-concat Q S x0 x1 x2 k first-cell last-cell)
                  (ap (k x1 = k x2) Hx last-image last-path
                    (\ u → concat S (k x0) (k x1) (k x2) first-image u)
                    (rev-ap-comp (D m) Q S (other n x) (step n x) (point m) k (agreement n x))) in
            ap (H f) Y p r (\ path → (f , path))
              (eq-htpy funext sequence-index
                (\ n → (x : D n) → f n x = f (sequence-next n) (step n x)) p r
                (\ n → eq-htpy funext (D n) (\ x → f n x = f (sequence-next n) (step n x)) (p n) (r n) (path n))) in
        is-equiv-right-factor (Q → S) (P → S) Y restrict (first b) (second b)
          (is-equiv-homotopy (Q → S) Y (\ k → first b (restrict k)) (\ k → first e (first a k)) compare
            (is-equiv-comp (Q → S) X Y (first a) (second a) (first e) (second e))))

#end sequential-colimit-step-homotopy

#section sequential-colimit-base-change

#variable funext : FunExt
#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)
#variables Z T : U
#variable h : Z → T
#variable f : (n : sequence-index) → D n → T
#variable commutes : (n : sequence-index) → (x : D n) → f n x = f (sequence-next n) (step n x)

#def sequential-cocone-map uses (D step T f commutes)
  : sequential-colimit D step → T
  := rec-sequential-colimit D step T f commutes

#def sequential-base-change-family uses (D step Z T h f commutes)
  : sequential-colimit D step → U
  := \ q → fib Z T h (sequential-cocone-map q)

#def sequential-base-change-stage uses (D Z T h f)
  ( n : sequence-index)
  : U
  := Σ (x : D n) , fib Z T h (f n x)

#def sequential-base-change-step uses (D step Z T h f commutes)
  ( n : sequence-index)
  : sequential-base-change-stage n → sequential-base-change-stage (sequence-next n)
  :=
    \ (x , (z , p)) →
      (step n x , (z , concat T (h z) (f n x) (f (sequence-next n) (step n x)) p (commutes n x)))

#def sequential-base-change-path-transport uses (D step Z T h f commutes)
  ( n : sequence-index)
  ( x : D n)
  ( v : fib Z T h (f n x))
  : transport-for-path-constructor (sequential-colimit D step) sequential-base-change-family
      (sequential-inclusion D step n x) (sequential-inclusion D step (sequence-next n) (step n x))
      (sequential-glue D step n x) v =
      second (sequential-base-change-step n (x , v))
  :=
    let Q := sequential-colimit D step in
    let k := sequential-cocone-map in
    let a := sequential-inclusion D step n x in
    let b := sequential-inclusion D step (sequence-next n) (step n x) in
    let p := sequential-glue D step n x in
    let move : (b' : Q) → (q : a = b') →
      transport-for-path-constructor Q sequential-base-change-family a b' q v =
      (first v , concat T (h (first v)) (k a) (k b') (second v) (ap Q T a b' k q)) :=
      ind-path Q a
        (\ b' q → transport-for-path-constructor Q sequential-base-change-family a b' q v =
          (first v , concat T (h (first v)) (k a) (k b') (second v) (ap Q T a b' k q)))
        refl in
    let F := sequential-base-change-family b in
    let pack : (k a = k b) → F := \ e → (first v , concat T (h (first v)) (k a) (k b) (second v) e) in
    concat F (transport-for-path-constructor Q sequential-base-change-family a b p v)
      (pack (ap Q T a b k p)) (pack (commutes n x)) (move b p)
      (ap (k a = k b) F (ap Q T a b k p) (commutes n x) pack
        (compute-rec-sequential-colimit-sequential-glue D step T f commutes n x))

#def equiv-sequential-colimit-after-base-change uses (funext D step Z T h f commutes)
  : Equiv
      (sequential-colimit sequential-base-change-stage sequential-base-change-step)
      (total-type (sequential-colimit D step) sequential-base-change-family)
  :=
    let P := sequential-colimit sequential-base-change-stage sequential-base-change-step in
    let g := flattening-sequential-step D step sequential-base-change-family in
    let Q := sequential-colimit sequential-base-change-stage g in
    let target := total-type (sequential-colimit D step) sequential-base-change-family in
    let path : (n : sequence-index) → (a : sequential-base-change-stage n) →
      g n a = sequential-base-change-step n a :=
      \ n (x , v) →
        let m := sequence-next n in
        let F := fib Z T h (f m (step n x)) in
        let u := second (g n (x , v)) in
        let w := second (sequential-base-change-step n (x , v)) in
        ap F (sequential-base-change-stage m) u w (\ y → (step n x , y))
          (sequential-base-change-path-transport n x v) in
    equiv-comp P Q target
      (colimit-map-from-step-homotopy sequential-base-change-stage sequential-base-change-step g path ,
        is-equiv-colimit-map-from-step-homotopy sequential-base-change-stage sequential-base-change-step g path funext)
      (flattening-sequential-colimit-comparison D step sequential-base-change-family ,
        is-equiv-flattening-sequential-colimit-comparison D step sequential-base-change-family funext)

#end sequential-colimit-base-change
```

## Descent for a sequence of families

A sequence of families whose transition maps are fiberwise
equivalences descends to a family on the sequential colimit,
given a path of types implementing each of those equivalences.
The total type of the descended family is the sequential colimit
of the stage total types. The universe path data in this statement
is an explicit input.

```rzk
#section sequential-colimit-family-descent

#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)
#variable C : (n : sequence-index) → D n → U
#variable change : (n : sequence-index) → (x : D n) → C n x → C (sequence-next n) (step n x)
#variable identify : (n : sequence-index) → (x : D n) → C n x =_{U} C (sequence-next n) (step n x)
#variable computes : (n : sequence-index) → (x : D n) → (v : C n x) →
  transport U (\ A → A) (C n x) (C (sequence-next n) (step n x)) (identify n x) v = change n x v

#def sequential-colimit-descended-family uses (D step C identify)
  : sequential-colimit D step → U
  := rec-sequential-colimit D step U C identify

#def sequential-colimit-descent-stage uses (D C)
  ( n : sequence-index)
  : U
  := total-type (D n) (C n)

#def sequential-colimit-descent-step uses (D step C change)
  ( n : sequence-index)
  : sequential-colimit-descent-stage n → sequential-colimit-descent-stage (sequence-next n)
  := \ (x , v) → (step n x , change n x v)

#def sequential-colimit-descent-transport uses (D step C change identify computes)
  ( n : sequence-index)
  ( x : D n)
  ( v : C n x)
  : transport-for-path-constructor (sequential-colimit D step) sequential-colimit-descended-family
      (sequential-inclusion D step n x) (sequential-inclusion D step (sequence-next n) (step n x))
      (sequential-glue D step n x) v = change n x v
  :=
    let Q := sequential-colimit D step in
    let F := sequential-colimit-descended-family in
    let a := sequential-inclusion D step n x in
    let b := sequential-inclusion D step (sequence-next n) (step n x) in
    let p := sequential-glue D step n x in
    let H := C (sequence-next n) (step n x) in
    let mapped := ap Q U a b F p in
    let along-name : transport-for-path-constructor Q F a b p v =
      transport U (\ A → A) (F a) (F b) mapped v :=
      ind-path Q a
        (\ b' p' → transport-for-path-constructor Q F a b' p' v =
          transport U (\ A → A) (F a) (F b') (ap Q U a b' F p') v) refl b p in
    let run : (F a =_{U} F b) → H := \ e → transport U (\ A → A) (F a) (F b) e v in
    triple-concat H
      (transport-for-path-constructor Q F a b p v) (run mapped) (run (identify n x)) (change n x v)
      along-name
      (ap (F a =_{U} F b) H mapped (identify n x) run
        (compute-rec-sequential-colimit-sequential-glue D step U C identify n x))
      (computes n x v)

#def equiv-sequential-colimit-of-stage-totals-and-descended-total uses (D step C change identify computes)
  ( funext : FunExt)
  : Equiv
      (sequential-colimit sequential-colimit-descent-stage sequential-colimit-descent-step)
      (total-type (sequential-colimit D step) sequential-colimit-descended-family)
  :=
    let F := sequential-colimit-descended-family in
    let g := flattening-sequential-step D step F in
    let P := sequential-colimit sequential-colimit-descent-stage sequential-colimit-descent-step in
    let Q := sequential-colimit sequential-colimit-descent-stage g in
    let T := total-type (sequential-colimit D step) F in
    let agreement : (n : sequence-index) → (a : sequential-colimit-descent-stage n) →
      g n a = sequential-colimit-descent-step n a :=
      \ n (x , v) →
        let m := sequence-next n in
        let H := C m (step n x) in
        let u := second (g n (x , v)) in
        ap H (sequential-colimit-descent-stage m) u (change n x v) (\ y → (step n x , y))
          (sequential-colimit-descent-transport n x v) in
    equiv-comp P Q T
      (colimit-map-from-step-homotopy sequential-colimit-descent-stage sequential-colimit-descent-step g agreement ,
        is-equiv-colimit-map-from-step-homotopy sequential-colimit-descent-stage sequential-colimit-descent-step g agreement funext)
      (flattening-sequential-colimit-comparison D step F ,
        is-equiv-flattening-sequential-colimit-comparison D step F funext)

#end sequential-colimit-family-descent
```

## Cartesian comparison over a fixed base

If all transition squares over a fixed base are cartesian, the
pulled-back stage maps are equivalences. So the pullback of the
sequential colimit receives an equivalence from the pulled-back
initial stage.

```rzk
#section cartesian-initial-sequential-stage

#variable funext : FunExt
#variable D : sequence-index → U
#variable step : (n : sequence-index) → D n → D (sequence-next n)
#variables Z T : U
#variable h : Z → T
#variable f : (n : sequence-index) → D n → T
#variable commutes : (n : sequence-index) → (x : D n) → f n x = f (sequence-next n) (step n x)

#def sequential-fiber-over-map uses (D Z T h f)
  ( n : sequence-index)
  ( z : Z)
  : U
  := Σ (x : D n) , h z = f n x

#def sequential-step-on-fiber-over-map uses (D step Z T h f commutes)
  ( n : sequence-index)
  ( z : Z)
  : sequential-fiber-over-map n z → sequential-fiber-over-map (sequence-next n) z
  :=
    \ (x , p) →
      (step n x , concat T (h z) (f n x) (f (sequence-next n) (step n x)) p (commutes n x))

#def is-equiv-sequential-base-change-step-from-fibers uses (D step Z T h f commutes)
  ( n : sequence-index)
  ( cartesian-step : (z : Z) → is-equiv (sequential-fiber-over-map n z)
    (sequential-fiber-over-map (sequence-next n) z) (sequential-step-on-fiber-over-map n z))
  : is-equiv (sequential-base-change-stage D Z T h f n)
      (sequential-base-change-stage D Z T h f (sequence-next n)) (sequential-base-change-step D step Z T h f commutes n)
  :=
    let m := sequence-next n in
    let A := sequential-base-change-stage D Z T h f n in
    let B := sequential-base-change-stage D Z T h f m in
    let U' := total-type Z (sequential-fiber-over-map n) in
    let V' := total-type Z (sequential-fiber-over-map m) in
    let eA := fubini-Σ (D n) Z (\ x z → h z = f n x) in
    let eB := fubini-Σ (D m) Z (\ x z → h z = f m x) in
    let p := sequential-base-change-step D step Z T h f commutes n in
    let q := total-map Z (sequential-fiber-over-map n) (sequential-fiber-over-map m)
      (sequential-step-on-fiber-over-map n) in
    is-equiv-Equiv-is-equiv A B p U' V' q
      (((first eA , first eB) , \ _ → refl) , (second eA , second eB))
      (is-equiv-total-is-equiv-fiberwise Z (sequential-fiber-over-map n) (sequential-fiber-over-map m)
        (sequential-step-on-fiber-over-map n) cartesian-step)

#def is-equiv-initial-stage-after-cartesian-base-change uses (funext D step Z T h f commutes)
  ( transitions : (n : sequence-index) → (z : Z) → is-equiv (sequential-fiber-over-map n z)
    (sequential-fiber-over-map (sequence-next n) z) (sequential-step-on-fiber-over-map n z))
  : is-equiv (sequential-base-change-stage D Z T h f sequence-zero)
      (total-type (sequential-colimit D step) (sequential-base-change-family D step Z T h f commutes))
      (\ (x , v) → (sequential-inclusion D step sequence-zero x , v))
  :=
    let C := sequential-base-change-stage D Z T h f in
    let move := sequential-base-change-step D step Z T h f commutes in
    let Q := sequential-colimit C move in
    let F := sequential-base-change-family D step Z T h f commutes in
    let to-total := equiv-sequential-colimit-after-base-change funext D step Z T h f commutes in
    let j := sequential-inclusion C move sequence-zero in
    let local-j : is-equiv (C sequence-zero) Q j :=
      is-equiv-from-precomposition-tests (C sequence-zero) Q j
        (\ S → is-equiv-restrict-to-initial-stage funext C move S
          (\ n → is-equiv-precompose-with-equivalence funext (C n) (C (sequence-next n)) S
            (move n , is-equiv-sequential-base-change-step-from-fibers n (transitions n)))) in
    is-equiv-comp (C sequence-zero) Q (total-type (sequential-colimit D step) F)
      j local-j (first to-total) (second to-total)

#end cartesian-initial-sequential-stage
```
