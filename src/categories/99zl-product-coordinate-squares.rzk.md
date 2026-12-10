# The product square on the two coordinate inclusions

The two coordinate inclusions of a binary product form a pullback
square with zero at the common source. For each test object, the
representable product comparison takes the maps into the product to
the two coordinate inclusions of hom types. Their homotopy pullback is
contractible. In a chosen bicartesian square structure the same square
is a pushout. This is the first square in Cnossen, *Stable Homotopy
Theory and Higher Algebra*, Lemma 4.2.17.

```rzk
#lang rzk-1

#def product-coordinate-square-is-pullback-and-stable-pushout
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( z : A)
  ( zero-z : is-zero-object A z)
  ( x y prod : A)
  ( zx : hom A z x)
  ( zy : hom A z y)
  ( in-x : hom A x prod)
  ( in-y : hom A y prod)
  ( pr-x : hom A prod x)
  ( pr-y : hom A prod y)
  ( xx : comp-is-segal A seg-A x prod x in-x pr-x = id-hom A x)
  ( xy : comp-is-segal A seg-A x prod y in-x pr-y = zero-morphism A seg-A z zero-z x y)
  ( yx : comp-is-segal A seg-A y prod x in-y pr-x = zero-morphism A seg-A z zero-z y x)
  ( yy : comp-is-segal A seg-A y prod y in-y pr-y = id-hom A y)
  ( h : comp-is-segal A seg-A z x prod zx in-x = comp-is-segal A seg-A z y prod zy in-y)
  ( universal : has-binary-product-hom-mapping-property A seg-A prod x y pr-x pr-y)
  : product
      (has-pullback-hom-mapping-property extext A seg-A z x y prod zx zy in-x in-y h)
      ( has-chosen-bicartesian-square-structure extext A seg-A →
        has-pushout-hom-mapping-property extext A seg-A z x y prod zx zy in-x in-y h)
  :=
    let pullback : has-pullback-hom-mapping-property extext A seg-A z x y prod zx zy in-x in-y h :=
      \ b →
        let P := hom A b x in
        let Q := hom A b y in
        let R := hom A b prod in
        let zero-x := zero-morphism A seg-A z zero-z b x in
        let zero-y := zero-morphism A seg-A z zero-z b y in
        let project : R → product P Q :=
          \ k → (comp-is-segal A seg-A b prod x k pr-x , comp-is-segal A seg-A b prod y k pr-y) in
        let include-x : P → R := \ u → comp-is-segal A seg-A b x prod u in-x in
        let include-y : Q → R := \ v → comp-is-segal A seg-A b y prod v in-y in
        let component-path :
          (a c : A) → (i : hom A a prod) → (pr : hom A prod c) → (w : hom A a c) →
            (comp-is-segal A seg-A a prod c i pr = w) → (u : hom A b a) →
              comp-is-segal A seg-A b prod c (comp-is-segal A seg-A b a prod u i) pr =
                comp-is-segal A seg-A b a c u w :=
          \ a c i pr w eq u →
            let add-u := \ (k : hom A a c) → comp-is-segal A seg-A b a c u k in
            concat (hom A b c)
              (comp-is-segal A seg-A b prod c (comp-is-segal A seg-A b a prod u i) pr)
              (add-u (comp-is-segal A seg-A a prod c i pr))
              (add-u w)
              (associative-is-segal extext A seg-A b a prod c u i pr)
              (ap (hom A a c) (hom A b c) (comp-is-segal A seg-A a prod c i pr) w add-u eq) in
        let coordinates-x : (u : P) → project (include-x u) = (u , zero-y) :=
          \ u →
            path-product P Q (first (project (include-x u))) u (second (project (include-x u))) zero-y
              (concat P (first (project (include-x u))) (comp-is-segal A seg-A b x x u (id-hom A x)) u
                (component-path x x in-x pr-x (id-hom A x) xx u) (comp-id-is-segal A seg-A b x u))
              (concat Q (second (project (include-x u)))
                (comp-is-segal A seg-A b x y u (zero-morphism A seg-A z zero-z x y)) zero-y
                (component-path x y in-x pr-y (zero-morphism A seg-A z zero-z x y) xy u)
                (precompose-zero-morphism extext A seg-A z zero-z b x y u)) in
        let coordinates-y : (v : Q) → project (include-y v) = (zero-x , v) :=
          \ v →
            path-product P Q (first (project (include-y v))) zero-x (second (project (include-y v))) v
              (concat P (first (project (include-y v)))
                (comp-is-segal A seg-A b y x v (zero-morphism A seg-A z zero-z y x)) zero-x
                (component-path y x in-y pr-x (zero-morphism A seg-A z zero-z y x) yx v)
                (precompose-zero-morphism extext A seg-A z zero-z b y x v))
              (concat Q (second (project (include-y v))) (comp-is-segal A seg-A b y y v (id-hom A y)) v
                (component-path y y in-y pr-y (id-hom A y) yy v) (comp-id-is-segal A seg-A b y v)) in
        let cones := pullback-hom-cones A seg-A x y prod in-x in-y b in
        let contr-cones : is-contr cones :=
          is-contr-homotopy-pullback-from-coordinate-inclusions
            P Q R zero-x zero-y (project , universal b) include-x include-y coordinates-x coordinates-y in
        let contr-zero := second zero-z b in
        is-equiv-iff-is-prop-is-prop (hom A b z) cones
          (is-prop-is-contr (hom A b z) contr-zero)
          (is-prop-is-contr cones contr-cones)
          (restrict-hom-to-pullback-cone extext A seg-A z x y prod zx zy in-x in-y h b ,
            \ _ → first contr-zero) in
    ( pullback
    , \ stable → first (second (second stable) z x y prod zx zy in-x in-y h) pullback)
```
