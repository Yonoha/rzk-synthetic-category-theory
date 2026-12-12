# Normalization with varying endpoints at a trivial base

This is the computation of the existing two-leg normalization when
all the base paths are reflexive. Allow the two final paths to end
anywhere. Both operations on the endpoint markings can then be
checked by path induction.

```rzk
#lang rzk-1

#section separate-endpoints

#variables Y W : U
#variable R : Y → W

#def two-arms-at-trivial-base uses (Y W R)
  ( x y r : Y)
  ( l : x = y)
  ( m : x = r)
  : let a := R x in
    let b := R y in
    let c := R r in
    diagonal-evaluation Y W R x y r a b c refl refl refl
      (concat Y x x y refl l) (concat Y x x r refl m) =
    concat W b a c
      (concat W b b a refl (rev W a b (ap Y W x y R l)))
      (concat W a a c refl (ap Y W x r R m))
  :=
    let a := R x in
    let b := R y in
    let c := R r in
    let i := ap Y W x y R l in
    let j := ap Y W x r R m in
    let k := rev W a b i in
    let path := b = c in
    let close := concat W b b c refl in
    let l0 := ap Y W x y R (concat Y x x y refl l) in
    let r0 := ap Y W x r R (concat Y x x r refl m) in
    let l1 := concat W a a b refl i in
    let r1 := concat W a a c refl j in
    let change := change-cone-path-endpoints W a a b c refl in
    let actual := change l0 r0 in
    let moved := change l1 r1 in
    let step := change i j in
    let compare := concat path actual moved step
      (concat path actual (change l1 r0) moved
        (ap (a = b) path l0 l1 (\ q → change q r0) (ap-concat Y W x x y R refl l))
        (ap (a = c) path r0 r1 (change l1) (ap-concat Y W x x r R refl m)))
      (change-cone-path-endpoints-composite W a a a a b c refl refl refl i j) in
    concat path (close actual) (close step) (concat W b a c (concat W b b a refl k) r1)
      (ap path path actual step close compare)
      (rev-associative-concat W b b a c refl k r1)

#end separate-endpoints

#section marked-arms

#variables Y W : U
#variable R : Y → W

#def first-trivial-arm uses (Y W R)
  ( x y : Y)
  ( d : x = y)
  : let a := R x in
    let b := R y in
    let u := concat Y x x y refl d in
    let w := concat Y x y x u (rev Y x y d) in
    let move := diagonal-evaluation Y W R x y x a b a refl refl refl u in
    let back := rev (x = x) w refl (retraction-postconcat Y x x y d refl) in
    let N := inverse-factor-image Y W R y x b a refl refl d in
    concat (b = a) (move refl) (move w) N
      (ap (x = x) (b = a) refl w move back)
      (diagonal-evaluation-at-factor Y W R x y x a b a refl refl refl u d) =
    concat (b = a) (move refl) (concat W b a a N refl) N
      (two-arms-at-trivial-base Y W R x y x d refl)
      (concat-eq-right W b a a N refl refl refl)
  :=
    let Goal := \ (r : Y) (e : x = r) →
      let a := R x in
      let b := R r in
      let u := concat Y x x r refl e in
      let w := concat Y x r x u (rev Y x r e) in
      let move := diagonal-evaluation Y W R x r x a b a refl refl refl u in
      let back := rev (x = x) w refl (retraction-postconcat Y x x r e refl) in
      let N := inverse-factor-image Y W R r x b a refl refl e in
      concat (b = a) (move refl) (move w) N
        (ap (x = x) (b = a) refl w move back)
        (diagonal-evaluation-at-factor Y W R x r x a b a refl refl refl u e) =
      concat (b = a) (move refl) (concat W b a a N refl) N
        (two-arms-at-trivial-base Y W R x r x e refl)
        (concat-eq-right W b a a N refl refl refl) in
    ind-path Y x Goal refl y d

#def second-trivial-arm uses (Y W R)
  ( x r : Y)
  ( d : r = x)
  : let a := R x in
    let b := R r in
    let v := rev Y r x d in
    let m := diagonal-evaluation Y W R x x r a a b refl refl refl refl (concat Y x x r refl v) in
    let j := ap Y W x r R v in
    let k := rev W b a (ap Y W r x R d) in
    let conj := concat W a a b refl in
    let p := conj j in
    let n := concat W a a b refl p in
    diagonal-evaluation-at-factor Y W R x x r a a b refl refl refl refl d =
    quadruple-concat (a = b) m n n p (conj k)
      (two-arms-at-trivial-base Y W R x x r refl v)
      (concat-eq-left W a a b refl refl refl p)
      (left-unit-concat W a b p)
      (ap (a = b) (a = b) j k conj (ap-rev Y W r x R d))
  :=
    let Goal := \ (y : Y) (e : y = x) →
      let a := R x in
      let b := R y in
      let v := rev Y y x e in
      let m := diagonal-evaluation Y W R x x y a a b refl refl refl refl (concat Y x x y refl v) in
      let j := ap Y W x y R v in
      let k := rev W b a (ap Y W y x R e) in
      let conj := concat W a a b refl in
      let p := conj j in
      let n := concat W a a b refl p in
      diagonal-evaluation-at-factor Y W R x x y a a b refl refl refl refl e =
      quadruple-concat (a = b) m n n p (conj k)
        (two-arms-at-trivial-base Y W R x x y refl v)
        (concat-eq-left W a a b refl refl refl p)
        (left-unit-concat W a b p)
        (ap (a = b) (a = b) j k conj (ap-rev Y W y x R e)) in
    ind-path-end Y x Goal refl r d

#end marked-arms

```
