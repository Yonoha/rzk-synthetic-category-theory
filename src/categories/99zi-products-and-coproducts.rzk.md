# Products and coproducts from universal squares

Pullbacks over a final object are binary products. Pushouts under an
initial object are binary coproducts. In the representable conditions,
the common hom type is contractible, so forgetting the path between
the two composites gives an equivalence. The two remaining components
are the actual maps induced by the legs of the square. This supplies the
binary products and coproducts used in Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Lemma 4.2.17. See also Lurie, *Higher Algebra*,
Proposition 1.1.3.4.

```rzk
#lang rzk-1

#def equiv-homotopy-pullback-over-contractible
  ( P Q R : U)
  ( contr-R : is-contr R)
  ( f : P → R)
  ( g : Q → R)
  : Equiv (Σ (p : P) , Σ (q : Q) , f p = g q) (product P Q)
  :=
    let family : product P Q → U := \ (p , q) → f p = g q in
    equiv-comp
      (Σ (p : P) , Σ (q : Q) , f p = g q)
      (Σ (pq : product P Q) , family pq)
      (product P Q)
      (associative-Σ P (\ _ → Q) (\ p q → f p = g q))
      (equiv-total-type-is-contr-fiber (product P Q) family
        (\ (p , q) → is-prop-is-contr R contr-R (f p) (g q)))

#def has-binary-product-hom-mapping-property
  ( A : U)
  ( seg-A : is-segal A)
  ( x y z : A)
  ( first-leg : hom A x y)
  ( second-leg : hom A x z)
  : U
  :=
    (b : A) → is-equiv (hom A b x) (product (hom A b y) (hom A b z))
      (\ k → (comp-is-segal A seg-A b x y k first-leg , comp-is-segal A seg-A b x z k second-leg))

#def has-binary-coproduct-hom-mapping-property
  ( A : U)
  ( seg-A : is-segal A)
  ( y z t : A)
  ( first-leg : hom A y t)
  ( second-leg : hom A z t)
  : U
  :=
    (b : A) → is-equiv (hom A t b) (product (hom A y b) (hom A z b))
      (\ k → (comp-is-segal A seg-A y t b first-leg k , comp-is-segal A seg-A z t b second-leg k))

#def has-binary-product-from-pullback-over-final
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x y z t : A)
  ( final-t : is-final A t)
  ( top : hom A x y)
  ( left : hom A x z)
  ( right : hom A y t)
  ( bottom : hom A z t)
  ( h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom)
  ( universal : has-pullback-hom-mapping-property extext A seg-A x y z t top left right bottom h)
  : has-binary-product-hom-mapping-property A seg-A x y z top left
  :=
    \ b →
      let P := hom A b y in
      let Q := hom A b z in
      let R := hom A b t in
      let f : P → R := \ u → comp-is-segal A seg-A b y t u right in
      let g : Q → R := \ v → comp-is-segal A seg-A b z t v bottom in
      let cones := pullback-hom-cones A seg-A y z t right bottom b in
      let ordered-cones := Σ (u : P) , Σ (v : Q) , f u = g v in
      second
        ( equiv-comp (hom A b x) cones (product P Q)
          (restrict-hom-to-pullback-cone extext A seg-A x y z t top left right bottom h b , universal b)
          (equiv-comp cones ordered-cones (product P Q)
            (fubini-Σ Q P (\ v u → f u = g v))
            (equiv-homotopy-pullback-over-contractible P Q R (final-t b) f g)))

#def has-binary-coproduct-from-pushout-under-initial
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( x y z t : A)
  ( initial-x : is-initial A x)
  ( top : hom A x y)
  ( left : hom A x z)
  ( right : hom A y t)
  ( bottom : hom A z t)
  ( h : comp-is-segal A seg-A x y t top right = comp-is-segal A seg-A x z t left bottom)
  ( universal : has-pushout-hom-mapping-property extext A seg-A x y z t top left right bottom h)
  : has-binary-coproduct-hom-mapping-property A seg-A y z t right bottom
  :=
    \ b →
      let P := hom A y b in
      let Q := hom A z b in
      let R := hom A x b in
      let f : P → R := \ u → comp-is-segal A seg-A x y b top u in
      let g : Q → R := \ v → comp-is-segal A seg-A x z b left v in
      let cocones := pushout-hom-cocones A seg-A x y z top left b in
      second
        ( equiv-comp (hom A t b) cocones (product P Q)
          (restrict-hom-to-pushout-cocone extext A seg-A x y z t top left right bottom h b , universal b)
          (equiv-homotopy-pullback-over-contractible P Q R (initial-x b) f g))
```
