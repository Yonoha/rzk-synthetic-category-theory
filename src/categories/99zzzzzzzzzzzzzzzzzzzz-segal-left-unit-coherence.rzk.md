# The left unit coherence of the Segal associator

The tetrahedron obtained by duplicating the source vertex of the
chosen composite triangle gives the path between the two left unit
computations. This computes the associator used to whisker the actual
legs of the recovered loop square.

```rzk
#lang rzk-1

#def segal-associator-on-left-identity
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( a b c : A)
  ( f : hom A a b)
  ( g : hom A b c)
  : let I := id-hom A a in
    let H := hom A a c in
    let k := comp-is-segal A seg-A a b c f g in
    let l := spine-left-bracketing A seg-A a a b c I f g in
    let r := spine-right-bracketing A seg-A a a b c I f g in
    associative-is-segal extext A seg-A a a b c I f g =
      concat H l k r
        (ap (hom A a b) H (comp-is-segal A seg-A a a b I f) f
          (\ h → comp-is-segal A seg-A a b c h g) (id-comp-is-segal A seg-A a b f))
        (rev H r k (id-comp-is-segal A seg-A a c k))
  :=
    let I := id-hom A a in
    let H := hom A a c in
    let T0 := witness-comp-is-segal A seg-A a b c f g in
    let T : tetrahedra-on-spine A a a b c I f g := \ ((t , s) , r0) → T0 (s , r0) in
    let k := comp-is-segal A seg-A a b c f g in
    let l := spine-left-bracketing A seg-A a a b c I f g in
    let r := spine-right-bracketing A seg-A a a b c I f g in
    let right := comp-is-segal A seg-A a a c I in
    let kl := ap (hom A a b) H (comp-is-segal A seg-A a a b I f) f
      (\ h → comp-is-segal A seg-A a b c h g) (id-comp-is-segal A seg-A a b f) in
    let kr := id-comp-is-segal A seg-A a c k in
    let sp := uniqueness-comp-is-segal A seg-A a b c f g k T0 in
    let is-refl := uniqueness-comp-is-segal-chosen-is-refl A seg-A a b c f g in
    let via := \ (s13 s023 : k = k) →
      triple-concat H l k r r kl (zig-zag-concat H k k r s023 kr)
        (ap H H k k right (rev H k k s13)) in
    let from-tet := associativity-path-from-tetrahedron A seg-A a a b c I f g T in
    let actual := associative-is-segal extext A seg-A a a b c I f g in
    let core := rev H r k kr in
    let normal := concat H l k r kl core in
    quadruple-concat (l = r) actual from-tet (via refl sp) (via refl refl) normal
      (rev (l = r) from-tet actual (eq-associativity-path-from-tetrahedron A seg-A a a b c I f g extext T))
      (ap (k = k) (l = r) sp refl (\ s13 → via s13 sp) is-refl)
      (ap (k = k) (l = r) sp refl (via refl) is-refl)
      (ap (k = r) (l = r) (concat H k k r refl core) core
        (concat H l k r kl) (left-unit-concat H k r core))

#def normalized-whiskered-path-through-unit
  ( W : U)
  ( I : W → W)
  ( unit-path : (d : W) → I d = d)
  ( a b c : W)
  ( l : a = b)
  ( h : b = c)
  : concat W a (I c) c
      (concat W a (I b) (I c) (concat W a b (I b) l (rev W (I b) b (unit-path b)))
        (ap W W b c I h)) (unit-path c) =
      concat W a b c l h
  :=
    ind-path W b
      (\ c' h' → concat W a (I c') c'
        (concat W a (I b) (I c') (concat W a b (I b) l (rev W (I b) b (unit-path b)))
          (ap W W b c' I h')) (unit-path c') = concat W a b c' l h')
      (section-postconcat W a (I b) b (unit-path b) l) c h

#def whiskered-path-at-left-identity-normalized
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( a b c : A)
  ( i : hom A a b)
  ( k : hom A b c)
  ( w : hom A a c)
  ( h : comp-is-segal A seg-A a b c i k = w)
  : let K := hom A a c in
    let I := id-hom A a in
    let pre := comp-is-segal A seg-A a a c I in
    let e := comp-is-segal A seg-A a b c i k in
    let j := comp-is-segal A seg-A a a b I i in
    let F := \ (u : hom A a b) → comp-is-segal A seg-A a b c u k in
    let l := ap (hom A a b) K j i F (id-comp-is-segal A seg-A a b i) in
    concat K (F j) (pre w) w
      (concat K (F j) (pre e) (pre w) (associative-is-segal extext A seg-A a a b c I i k)
        (ap K K e w pre h)) (id-comp-is-segal A seg-A a c w) =
      concat K (F j) e w l h
  :=
    let K := hom A a c in
    let I := id-hom A a in
    let pre := comp-is-segal A seg-A a a c I in
    let unit-path := id-comp-is-segal A seg-A a c in
    let e := comp-is-segal A seg-A a b c i k in
    let j := comp-is-segal A seg-A a a b I i in
    let F := \ (u : hom A a b) → comp-is-segal A seg-A a b c u k in
    let l := ap (hom A a b) K j i F (id-comp-is-segal A seg-A a b i) in
    let put := \ (d : F j = pre e) →
      concat K (F j) (pre w) w (concat K (F j) (pre e) (pre w) d (ap K K e w pre h)) (unit-path w) in
    let raw := associative-is-segal extext A seg-A a a b c I i k in
    let calc := concat K (F j) e (pre e) l (rev K (pre e) e (unit-path e)) in
    concat (F j = w) (put raw) (put calc) (concat K (F j) e w l h)
      (ap (F j = pre e) (F j = w) raw calc put (segal-associator-on-left-identity extext A seg-A a b c i k))
      (normalized-whiskered-path-through-unit K pre unit-path (F j) e w l h)
```
