# Recovery of the outgoing cospan of an actual pullback completion

In a Rezk type a Segal isomorphism gives an equality of target objects.
Transporting the two boundary arrows along the oriented recovery isomorphism
gives the two actual outgoing arrows after applying the chosen loop function.
When that function is an equivalence the equality descends to the dependent
type of outgoing cospans, including the common target and both arrows.

See Cnossen, Definitions 1.3.13 and 4.1.6 and Theorem 4.2.2,
Riehl–Shulman, Lemma 10.7, and HoTT Book §§2.7 and 4.7.

```rzk
#lang rzk-1

#def path-of-dependent-product-elements
  ( A : U)
  ( P Q : A → U)
  ( x y : A)
  ( p : x = y)
  ( u : P x)
  ( v : Q x)
  ( u' : P y)
  ( v' : Q y)
  ( first-path : transport A P x y p u = u')
  ( second-path : transport A Q x y p v = v')
  : (x , (u , v)) =_{Σ (a : A) , product (P a) (Q a)} (y , (u' , v'))
  :=
    let Family := \ (a : A) → product (P a) (Q a) in
    let Total := Σ (a : A) , Family a in
    let Goal := \ (y' : A) (p' : x = y') →
      (i : P y') → (j : Q y') →
      (transport A P x y' p' u = i) → (transport A Q x y' p' v = j) →
      (x , (u , v)) =_{Total} (y' , (i , j)) in
    ind-path A x Goal
      (\ i j h k → eq-pair A Family (x , (u , v)) (x , (i , j))
        (refl , path-product (P x) (Q x) u i v j h k)) y p u' v' first-path second-path

#def transport-hom-along-rezk-isomorphism
  ( A : U)
  ( rezk-A : is-rezk A)
  ( t x y : A)
  ( κ : Iso A (first rezk-A) x y)
  ( h : hom A t x)
  : transport A (hom A t) x y (eq-iso-is-rezk A rezk-A x y κ) h =
    comp-is-segal A (first rezk-A) t x y h (first κ)
  :=
    let seg-A := first rezk-A in
    let e := eq-iso-is-rezk A rezk-A x y κ in
    let C := hom A t in
    let cov := is-covariant-representable-is-segal A seg-A t in
    let iso := iso-eq A seg-A x y e in
    let induced := covariant-transport A x y (first iso) C cov h in
    let transported := transport A C x y e h in
    let composed := comp-is-segal A seg-A t x y h (first κ) in
    concat (C y) transported induced composed
      (rev (C y) induced transported (compute-covariant-transport-of-hom-family-iso-eq-is-segal
        A seg-A C cov x y e h))
      (ap (Iso A seg-A x y) (C y) iso κ
        (\ i → comp-is-segal A seg-A t x y h (first i)) (compute-iso-eq-eq-iso-is-rezk A rezk-A x y κ))

#def outgoing-cospan
  ( A : U)
  ( y w : A)
  : U
  := Σ (v : A) , product (hom A y v) (hom A w v)

#def equiv-outgoing-cospan-is-equiv
  ( extext : ExtExt)
  ( A B : U)
  ( O : A → B)
  ( equiv-O : is-equiv A B O)
  ( y w : A)
  : Equiv (outgoing-cospan A y w) (outgoing-cospan B (O y) (O w))
  :=
    let P := \ (u : A) → product (hom A y u) (hom A w u) in
    let Q := \ (u : B) → product (hom B (O y) u) (hom B (O w) u) in
    let family := \ (u : A) → equiv-product-equivs
      (hom A y u) (hom B (O y) (O u))
      (ap-hom A B O y u , is-equiv-ap-hom-is-equiv extext A B O equiv-O y u)
      (hom A w u) (hom B (O w) (O u))
      (ap-hom A B O w u , is-equiv-ap-hom-is-equiv extext A B O equiv-O w u) in
    equiv-comp (outgoing-cospan A y w) (Σ (u : A) , Q (O u)) (outgoing-cospan B (O y) (O w))
      (total-equiv-family-of-equiv A P (\ u → Q (O u)) family)
      (equiv-total-pullback-is-equiv A B O equiv-O Q)

#section recover-outgoing-cospan

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A (first rezk-A) z zero-z
#variable loop-equiv : is-equiv A A
  (\ (x : A) → first (chosen-loop-square-from-fibers extext A (first rezk-A) z zero-z fibers x))
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A (first rezk-A) x y v f r = comp-is-segal A (first rezk-A) x w v g s
#variable universal : has-pullback-hom-mapping-property extext A (first rezk-A) x y w v f g r s p

#def actual-outgoing-cospan-of-chosen-completion-agrees
  uses (funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  : let (v0 , (_ , ((s0 , (r0 , _)) , _))) :=
      chosen-span-pullback-completion-from-loop-equivalence funext extext A (first rezk-A) z zero-z fibers loop-equiv x y w f g in
    (v0 , (r0 , s0)) =_{outgoing-cospan A y w} (v , (r , s))
  :=
    let seg-A := first rezk-A in
    let O := \ (u : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers u) in
    let (b , (i , _)) := fibers x y f in
    let a := first (fibers b w (comp-is-segal A seg-A b x w i g)) in
    let dy := first (realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let dw := first (realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x y w f g) in
    let P := span-cocone-data A seg-A (O x) (O y) (O w) (ap-hom A A O x y f) (ap-hom A A O x w g) in
    let full := Σ (u : A) , P u in
    let canonical : P a :=
      (dw , (dy , first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext))) in
    let (v0 , (matching , (c , (cert , _)))) :=
      chosen-span-pullback-completion-from-loop-equivalence funext extext A seg-A z zero-z fibers loop-equiv x y w f g in
    let C := outgoing-cospan A y w in
    let D := outgoing-cospan A (O y) (O w) in
    let E := equiv-outgoing-cospan-is-equiv extext A A O loop-equiv y w in
    let enc := first E in
    let proj : full → D := \ (u , (h , (k , _))) → (u , (k , h)) in
    let src : C := (v0 , (first (second c) , first c)) in
    let dst : C := (v , (r , s)) in
    let looped := ap-span-cocone A A seg-A seg-A O x y w f g v0 c in
    let back := rev A (O v0) a matching in
    let carried := transport A P a (O v0) back canonical in
    let compare := eq-pair A P (a , canonical) (O v0 , looped)
      (back , rev (P (O v0)) looped carried cert) in
    let toward-canonical := ap full D (a , canonical) (O v0 , looped) proj compare in
    let κ := first (oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism
      extext A seg-A z zero-z fibers x y w v f g r s p universal) in
    let (κy , κw) := oriented-mixed-span-fiber-loop-of-pullback-target-isomorphism-on-legs
      extext A seg-A z zero-z fibers x y w v f g r s p universal in
    let next := eq-iso-is-rezk A rezk-A a (O v) κ in
    let ly := comp-is-segal A seg-A (O y) a (O v) dy (first κ) in
    let lw := comp-is-segal A seg-A (O w) a (O v) dw (first κ) in
    let to-y := concat (hom A (O y) (O v)) (transport A (hom A (O y)) a (O v) next dy)
      ly (ap-hom A A O y v r) (transport-hom-along-rezk-isomorphism A rezk-A (O y) a (O v) κ dy) κy in
    let to-w := concat (hom A (O w) (O v)) (transport A (hom A (O w)) a (O v) next dw)
      lw (ap-hom A A O w v s) (transport-hom-along-rezk-isomorphism A rezk-A (O w) a (O v) κ dw) κw in
    let onward := path-of-dependent-product-elements A (hom A (O y)) (hom A (O w)) a (O v) next
      dy dw (ap-hom A A O y v r) (ap-hom A A O w v s) to-y to-w in
    inv-ap-is-emb C D enc (is-emb-is-equiv C D enc (second E)) src dst
      (concat D (enc src) (a , (dy , dw)) (enc dst)
        (rev D (a , (dy , dw)) (enc src) toward-canonical) onward)

#end recover-outgoing-cospan
```
