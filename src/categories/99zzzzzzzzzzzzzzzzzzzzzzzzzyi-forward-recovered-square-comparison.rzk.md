# Comparing the recovered and supplied squares after forward recovery

```rzk
#lang rzk-1

#section forward-recovered-square

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable x : A

#def forward-recovered-square-data
  uses (funext extext A seg-A z zero-z fibers x)
  ( y w v : A)
  ( f : hom A x y)
  ( g : hom A x w)
  ( r : hom A y v)
  ( s : hom A w v)
  ( p : comp-is-segal A seg-A x y v f r = comp-is-segal A seg-A x w v g s)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let H := hom A (O x) (O v) in
    Σ (lhs : H) , Σ (rhs : H) , product (lhs = rhs) (lhs = rhs)
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let oy := O y in
    let ow := O w in
    let ov := O v in
    let H := hom A t ov in
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let F := ap-hom A A O x y f in
    let G := ap-hom A A O x w g in
    let R := ap-hom A A O y v r in
    let S := ap-hom A A O w v s in
    let dy := first-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let dw := second-looped-boundary-of-recovery extext A seg-A z zero-z fibers x y w f g in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext) in
    let κ := forward-looped-recovery-comparison extext A seg-A z zero-z fibers x y w v f g r s p in
    let marks := forward-looped-recovery-on-legs extext A seg-A z zero-z fibers x y w v f g r s p in
    let post := postcompose-span-cocone-with-arrow extext A seg-A t oy ow F G a ov κ (dw , (dy , q)) in
    let l := comp-is-segal A seg-A t oy ov F in
    let rr := comp-is-segal A seg-A t ow ov G in
    let left := ap (hom A oy ov) H (first (second post)) R l (first marks) in
    let right := ap (hom A ow ov) H (first post) S rr (second marks) in
    let recovery := change-cone-path-endpoints H (l (first (second post))) (rr (first post)) (l R) (rr S)
      (second (second post)) left right in
    (l R , (rr S , (recovery , ap-hom-square-path A A seg-A seg-A O x y w v f g r s p)))

#def forward-recovered-square-data-on-directed-square
  uses (funext extext A seg-A z zero-z fibers x)
  ( q : directed-square-with-fixed-source A x)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let v := q (1₂ , 1₂) in
    let H := hom A (O x) (O v) in
    Σ (l : H) , Σ (r : H) , product (l = r) (l = r)
  :=
    let y := q (0₂ , 1₂) in
    let w := q (1₂ , 0₂) in
    let v := q (1₂ , 1₂) in
    let f : hom A x y := \ k → q (0₂ , k) in
    let g : hom A x w := \ k → q (k , 0₂) in
    let r : hom A y v := \ k → q (k , 1₂) in
    let s : hom A w v := \ k → q (1₂ , k) in
    forward-recovered-square-data y w v f g r s (comp-eq-square-is-segal A seg-A q)

#def forward-recovered-square-comparison-family
  uses (funext extext A seg-A z zero-z fibers x)
  ( q : directed-square-with-fixed-source A x)
  : U
  :=
    let (_ , (_ , (recovered , original))) := forward-recovered-square-data-on-directed-square q in
    recovered = original

#def forward-recovered-square-comparison-is-covariant
  uses (funext extext A seg-A z zero-z fibers x)
  : is-covariant (directed-square-with-fixed-source A x) forward-recovered-square-comparison-family
  :=
    let Q := directed-square-with-fixed-source A x in
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let end := \ (q : Q) → O (q (1₂ , 1₂)) in
    let H := \ (q : Q) → hom A (O x) (end q) in
    let cov := is-covariant-substitution-is-covariant A Q (hom A (O x))
      (is-covariant-representable-is-segal A seg-A (O x)) end in
    let l := \ (q : Q) → first (forward-recovered-square-data-on-directed-square q) in
    let r := \ (q : Q) → first (second (forward-recovered-square-data-on-directed-square q)) in
    let Path := \ (q : Q) → l q =_{H q} r q in
    let paths := is-covariant-section-paths extext Q H cov l r in
    let recovered := \ (q : Q) → first (second (second (forward-recovered-square-data-on-directed-square q))) in
    let supplied := \ (q : Q) → second (second (second (forward-recovered-square-data-on-directed-square q))) in
    is-covariant-section-paths extext Q Path paths recovered supplied

#def forward-recovered-square-comparison-from-constant
  uses (funext extext A seg-A z zero-z fibers x)
  ( at-constant : forward-recovered-square-comparison-family (directed-square-constant-at-source A x))
  ( q : directed-square-with-fixed-source A x)
  : forward-recovered-square-comparison-family q
  :=
    extend-covariant-square-family-from-constant A x forward-recovered-square-comparison-family
      forward-recovered-square-comparison-is-covariant at-constant q

#end forward-recovered-square
```
