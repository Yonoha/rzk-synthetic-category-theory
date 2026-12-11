# Lifting a pullback completion of a span

For an equivalence of Segal types, a pullback completing the image of a
specified span lifts to a pullback of the original span. The comparison
retains both remaining arrows and the supplied commutativity path in one
dependent datum. First lift the fourth vertex, then lift the entire
cocone at that vertex. This is the equivalence step in Cnossen,
Definition 1.3.13 and the proof of Theorem 4.2.2.

```rzk
#lang rzk-1

#section span-pullback-completion

#variable A : U
#variable seg-A : is-segal A
#variables x y z : A
#variable f : hom A x y
#variable g : hom A x z

#def span-cocone-data uses (A seg-A x y z f g)
  ( w : A)
  : U
  :=
    Σ ( s : hom A z w) ,
      Σ ( r : hom A y w) ,
        comp-is-segal A seg-A x y w f r = comp-is-segal A seg-A x z w g s

#def is-pullback-span-cocone uses (A seg-A x y z f g)
  ( extext : ExtExt)
  ( w : A)
  ( (s , (r , p)) : span-cocone-data w)
  : U
  := has-pullback-hom-mapping-property extext A seg-A x y z w f g r s p

#end span-pullback-completion

#section lift-span-pullback

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variable equiv-F : is-equiv A B F
#variables x y z : A
#variable f : hom A x y
#variable g : hom A x z

#def ap-span-cocone uses (A B seg-A seg-B F x y z f g)
  ( w : A)
  ( (s , (r , p)) : span-cocone-data A seg-A x y z f g w)
  : span-cocone-data B seg-B (F x) (F y) (F z) (ap-hom A B F x y f) (ap-hom A B F x z g) (F w)
  :=
    ( ap-hom A B F z w s
    , ( ap-hom A B F y w r
      , ap-hom-square-path A B seg-A seg-B F x y z w f g r s p))

#def is-equiv-ap-span-cocone uses (extext A B seg-A seg-B F equiv-F x y z f g)
  ( w : A)
  : is-equiv (span-cocone-data A seg-A x y z f g w)
      (span-cocone-data B seg-B (F x) (F y) (F z) (ap-hom A B F x y f) (ap-hom A B F x z g) (F w))
      (ap-span-cocone w)
  :=
    let source-r := hom A y w in
    let source-s := hom A z w in
    let source-base := hom A x w in
    let target-r := hom B (F y) (F w) in
    let target-s := hom B (F z) (F w) in
    let target-base := hom B (F x) (F w) in
    let Ff := ap-hom A B F x y f in
    let Fg := ap-hom A B F x z g in
    let F-r := ap-hom A B F y w in
    let F-s := ap-hom A B F z w in
    let F-base := ap-hom A B F x w in
    let pre-f := comp-is-segal A seg-A x y w f in
    let pre-g := comp-is-segal A seg-A x z w g in
    let pre-Ff := comp-is-segal B seg-B (F x) (F y) (F w) Ff in
    let pre-Fg := comp-is-segal B seg-B (F x) (F z) (F w) Fg in
    let left-path := ap-hom-pullback-cone-composition A B seg-A seg-B F x y w f in
    let right-path := \ (s : source-s) →
      rev target-base (pre-Fg (F-s s)) (F-base (pre-g s))
        (ap-hom-pullback-cone-composition A B seg-A seg-B F x z w g s) in
    let source := span-cocone-data A seg-A x y z f g w in
    let target := span-cocone-data B seg-B (F x) (F y) (F z) Ff Fg (F w) in
    let induced := map-homotopy-pullback-of-cospans
      source-r source-s source-base target-r target-s target-base
      pre-f pre-g pre-Ff pre-Fg F-r F-s F-base left-path right-path in
    let induced-equiv := is-equiv-map-homotopy-pullback-of-equivalent-cospans
      source-r source-s source-base target-r target-s target-base
      pre-f pre-g pre-Ff pre-Fg F-r F-s F-base left-path right-path
      (is-equiv-ap-hom-is-equiv extext A B F equiv-F y w)
      (is-equiv-ap-hom-is-equiv extext A B F equiv-F z w)
      (is-equiv-ap-hom-is-equiv extext A B F equiv-F x w) in
    is-equiv-homotopy source target (ap-span-cocone w) induced
      (\ (s , (r , p)) →
        let a0 := pre-Ff (F-r r) in
        let a1 := F-base (pre-f r) in
        let a2 := F-base (pre-g s) in
        let a3 := pre-Fg (F-s s) in
        let p1 := left-path r in
        let p2 := ap source-base target-base (pre-f r) (pre-g s) F-base p in
        let p3 := right-path s in
        ap (a0 = a3) target
          (triple-concat target-base a0 a1 a2 a3 p1 p2 p3)
          (concat target-base a0 a2 a3 (concat target-base a0 a1 a2 p1 p2) p3)
          (\ q → (F-s s , (F-r r , q)))
          (rev-associative-concat target-base a0 a1 a2 a3 p1 p2 p3))
      induced-equiv

#def lift-pullback-span-cocone uses (extext A B seg-A seg-B F equiv-F x y z f g)
  ( b : B)
  ( c : span-cocone-data B seg-B (F x) (F y) (F z) (ap-hom A B F x y f) (ap-hom A B F x z g) b)
  ( is-pullback-c : is-pullback-span-cocone B seg-B (F x) (F y) (F z)
      (ap-hom A B F x y f) (ap-hom A B F x z g) extext b c)
  : let Target := span-cocone-data B seg-B (F x) (F y) (F z) (ap-hom A B F x y f) (ap-hom A B F x z g) in
    Σ ( w : A) , Σ ( vertex-path : F w = b) ,
      Σ ( d : span-cocone-data A seg-A x y z f g w) ,
        product
          (ap-span-cocone w d = transport B Target b (F w) (rev B (F w) b vertex-path) c)
          (is-pullback-span-cocone A seg-A x y z f g extext w d)
  :=
    let (choose , recover-vertex) := has-section-is-equiv A B F equiv-F in
    let w := choose b in
    let vertex-path := recover-vertex b in
    let back := rev B (F w) b vertex-path in
    let Ff := ap-hom A B F x y f in
    let Fg := ap-hom A B F x z g in
    let Source := span-cocone-data A seg-A x y z f g w in
    let Target := span-cocone-data B seg-B (F x) (F y) (F z) Ff Fg in
    let is-pullback-target := is-pullback-span-cocone B seg-B (F x) (F y) (F z) Ff Fg extext in
    let target := transport B Target b (F w) back c in
    let target-pullback := ind-path B b
      (\ b' path → is-pullback-target b' (transport B Target b b' path c)) is-pullback-c (F w) back in
    let (preimage , image-path) := has-section-is-equiv Source (Target (F w))
      (ap-span-cocone w) (is-equiv-ap-span-cocone w) in
    let d := preimage target in
    let (s , (r , p)) := d in
    let e := image-path target in
    let image-property := transport (Target (F w)) (is-pullback-target (F w))
      target (ap-span-cocone w d) (rev (Target (F w)) (ap-span-cocone w d) target e) target-pullback in
    let source-property := second (iff-has-pullback-hom-mapping-property-image-is-equiv
      extext A B seg-A seg-B F equiv-F x y z w f g r s p) image-property in
    (w , (vertex-path , (d , (e , source-property))))

#end lift-span-pullback
```
