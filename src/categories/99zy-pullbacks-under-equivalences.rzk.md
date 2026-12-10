# Pullback squares under ambient equivalences

An ambient equivalence between Segal types preserves and reflects the
representable pullback property of the supplied commutative square.
At an image test object, the naturality of restriction compares the
two actual representable maps by equivalences of their domains and
codomains. For an arbitrary target test object, the section of the
ambient equivalence transports the result along its section path.
This is the pullback preservation used for the inverse of the loop
equivalence in Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Theorem 4.2.2.

```rzk
#lang rzk-1

#section pullbacks-under-equivalences

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variable F-equiv : is-equiv A B F
#variables k x z y : A
#variable top : hom A k x
#variable left : hom A k z
#variable right : hom A x y
#variable bottom : hom A z y
#variable commutes : comp-is-segal A seg-A k x y top right =
  comp-is-segal A seg-A k z y left bottom

#def image-pullback-restriction
  uses (extext A B seg-A seg-B F k x z y top left right bottom commutes)
  ( b : B)
  : hom B b (F k) →
      pullback-hom-cones B seg-B (F x) (F z) (F y)
        (ap-hom A B F x y right) (ap-hom A B F z y bottom) b
  :=
    restrict-hom-to-pullback-cone extext B seg-B (F k) (F x) (F z) (F y)
      (ap-hom A B F k x top) (ap-hom A B F k z left)
      (ap-hom A B F x y right) (ap-hom A B F z y bottom)
      (ap-hom-square-path A B seg-A seg-B F k x z y top left right bottom commutes) b

#def iff-is-equiv-pullback-restriction-at-image
  uses (extext A B seg-A seg-B F F-equiv k x z y top left right bottom commutes)
  ( t : A)
  : iff
      (is-equiv (hom A t k) (pullback-hom-cones A seg-A x z y right bottom t)
        (restrict-hom-to-pullback-cone extext A seg-A k x z y top left right bottom commutes t))
      (is-equiv (hom B (F t) (F k)) (pullback-hom-cones-image A B seg-B F x z y right bottom t)
        (image-pullback-restriction (F t)))
  :=
    let source-hom := hom A t k in
    let target-hom := hom B (F t) (F k) in
    let source-cones := pullback-hom-cones A seg-A x z y right bottom t in
    let target-cones := pullback-hom-cones-image A B seg-B F x z y right bottom t in
    let restrict-source := restrict-hom-to-pullback-cone extext A seg-A k x z y
      top left right bottom commutes t in
    let restrict-target := image-pullback-restriction (F t) in
    let map-hom := ap-hom A B F t k in
    let map-cones := ap-pullback-hom-cones A B seg-A seg-B F x z y right bottom t in
    let map-hom-equiv := is-equiv-ap-hom-is-equiv extext A B F F-equiv t k in
    let map-cones-equiv :=
      is-equiv-ap-pullback-hom-cones-is-equiv A B seg-A seg-B F x z y right bottom extext F-equiv t in
    let after-image := comp source-hom target-hom target-cones restrict-target map-hom in
    let before-image := comp source-hom source-cones target-cones map-cones restrict-source in
    let naturality : homotopy source-hom target-cones after-image before-image :=
      \ h → first (restrict-hom-to-pullback-cone-natural
        extext A B seg-A seg-B F k x z y t top left right bottom commutes h) in
    ( (\ source-equiv →
        is-equiv-left-factor source-hom target-hom target-cones map-hom map-hom-equiv restrict-target
          (is-equiv-homotopy source-hom target-cones after-image before-image naturality
            (is-equiv-comp source-hom source-cones target-cones
              restrict-source source-equiv map-cones map-cones-equiv)))
    , (\ target-equiv →
        is-equiv-right-factor source-hom source-cones target-cones restrict-source map-cones map-cones-equiv
          (is-equiv-rev-homotopy source-hom target-cones after-image before-image naturality
            (is-equiv-comp source-hom target-hom target-cones
              map-hom map-hom-equiv restrict-target target-equiv))))

#def iff-has-pullback-hom-mapping-property-image-is-equiv
  uses (extext A B seg-A seg-B F F-equiv k x z y top left right bottom commutes)
  : iff
      (has-pullback-hom-mapping-property extext A seg-A k x z y top left right bottom commutes)
      (has-pullback-hom-mapping-property extext B seg-B (F k) (F x) (F z) (F y)
        (ap-hom A B F k x top) (ap-hom A B F k z left)
        (ap-hom A B F x y right) (ap-hom A B F z y bottom)
        (ap-hom-square-path A B seg-A seg-B F k x z y top left right bottom commutes))
  :=
    let section-F := section-is-equiv A B F F-equiv in
    let section-path := second (has-section-is-equiv A B F F-equiv) in
    let restriction-equiv-at := \ (b : B) →
      is-equiv (hom B b (F k))
        (pullback-hom-cones B seg-B (F x) (F z) (F y)
          (ap-hom A B F x y right) (ap-hom A B F z y bottom) b)
        (image-pullback-restriction b) in
    ( (\ source b →
        let t := section-F b in
        transport B restriction-equiv-at (F t) b (section-path b)
          (first (iff-is-equiv-pullback-restriction-at-image t) (source t)))
    , (\ target t →
        second (iff-is-equiv-pullback-restriction-at-image t) (target (F t))))

#end pullbacks-under-equivalences
```
