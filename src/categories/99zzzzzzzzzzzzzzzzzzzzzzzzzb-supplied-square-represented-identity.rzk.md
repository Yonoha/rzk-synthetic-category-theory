# The supplied loop square at the represented identity

```rzk
#lang rzk-1

#section supplied-square-represented-identity

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s

#def square-action-on-an-apex-loop
  uses (extext A seg-A z zero-z fibers x v)
  ( ell : let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    let b := zero-morphism A seg-A z zero-z t x in b = b)
  ( k : hom A x v)
  : let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    let b := zero-morphism A seg-A z zero-z t v in b = b
  :=
    let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zv := zero-morphism A seg-A z zero-z t v in
    let P := postcomp-is-segal A seg-A x v k t in
    let m := postcompose-zero-morphism extext A seg-A z zero-z t x v k in
    change-cone-path-endpoints (hom A t v) (P zx) (P zx) zv zv
      (ap (hom A t x) (hom A t v) zx zx P ell) m m

#def supplied-square-action-on-an-apex-loop
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  ( ell : let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    let b := zero-morphism A seg-A z zero-z t x in b = b)
  : U
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let W := hom A t (O v) in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let zv := zero-morphism A seg-A z zero-z t v in
    let C := zv = zv in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let l := comp-is-segal A seg-A t (O y) (O v) (ap-hom A A O x y f) (ap-hom A A O y v r) in
    let k := comp-is-segal A seg-A t (O w) (O v) (ap-hom A A O x w g) (ap-hom A A O w v s) in
    let step := square-action-on-an-apex-loop ell in
    let native := ap-hom-square-path A A seg-A seg-A O x y w v f g r s p in
    Σ (l0 : eval l = step L) , Σ (k0 : eval k = step R) ,
      ap W C l k eval native =
        path-with-endpoint-comparisons C (eval l) (step L) (step R) (eval k) l0
          (ap (hom A x v) C L R step p) k0

#def supplied-square-action-at-represented-identity
  uses (extext A seg-A z zero-z fibers x y w v f g r s p)
  : let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    supplied-square-action-on-an-apex-loop
      (first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) (id-hom A t))
  :=
    let loops := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let W := hom A t (O v) in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t v) in
    let zx := zero-morphism A seg-A z zero-z t x in
    let zv := zero-morphism A seg-A z zero-z t v in
    let C := zv = zv in
    let raw := first (second (loops x)) in
    let ell := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) (id-hom A t) in
    let L := comp-is-segal A seg-A x y v f r in
    let R := comp-is-segal A seg-A x w v g s in
    let encode := ap-hom A A O x v in
    let l := comp-is-segal A seg-A t (O y) (O v) (ap-hom A A O x y f) (ap-hom A A O y v r) in
    let k := comp-is-segal A seg-A t (O w) (O v) (ap-hom A A O x w g) (ap-hom A A O w v s) in
    let ml := ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f r in
    let mk := ap-hom-pullback-cone-composition A A seg-A seg-A O x w v g s in
    let step := square-action-on-an-apex-loop raw in
    let cl := concat C (eval l) (eval (encode L)) (step L) (ap W C l (encode L) eval ml)
      (represented-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x v L) in
    let ck := concat C (eval k) (eval (encode R)) (step R) (ap W C k (encode R) eval mk)
      (represented-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x v R) in
    let evidence : supplied-square-action-on-an-apex-loop raw :=
      (cl , (ck , represented-original-square-action-at-loop-apex extext A seg-A z zero-z fibers x y w v f g r s p)) in
    let h := represented-loop-at-identity-is-chosen-null extext A seg-A z zero-z t x raw in
    ind-path (zx = zx) raw (\ e _ → supplied-square-action-on-an-apex-loop e) evidence ell
      (rev (zx = zx) ell raw h)

#end supplied-square-represented-identity
```
