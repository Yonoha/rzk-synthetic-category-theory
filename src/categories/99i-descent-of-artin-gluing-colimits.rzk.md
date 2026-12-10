# Cartesian arrows and colimit descent in Artin gluing

For \(p:A\to B\), the second projection of \(\operatorname{Gl}(p)\)
is pulled back from the second projection of \(\operatorname{Gl}(\mathrm{id}_B)\).
The comparison preserves and reflects cartesian arrows. A colimit
cocone in the first gluing becomes an arrow cocone in \(B\) with
colimit projections whenever \(p\) preserves the projected colimit.
These facts transfer the colimit descent and interchange properties
of pullback squares to cartesian arrows of \(\operatorname{Gl}(p)\).
These transfers are used in
[Sattler–Wärn, Lemma 4.4](https://arxiv.org/pdf/2603.28688#page=13).

```rzk
#lang rzk-1

#def is-cartesian-arrow-iff-cartesian-after-substitution
  ( extext : ExtExt)
  ( A B : U)
  ( Q : B → U)
  ( inner-Q : is-inner-family B Q)
  ( lifts : has-cocartesian-lifts B Q)
  ( p : A → B)
  ( a a' : A)
  ( u : hom A a a')
  ( x : Q (p a))
  ( y : Q (p a'))
  ( g : dhom A a a' u (\ b → Q (p b)) x y)
  : iff
      (is-cartesian-arrow A a a' u (\ b → Q (p b)) x y g)
      (is-cartesian-arrow B (p a) (p a') (ap-hom A B p a a' u) Q x y g)
  :=
    let v := ap-hom A B p a a' u in
    ( \ cart →
        is-cartesian-arrow-from-source-fiber-tests extext B Q inner-Q lifts (p a) (p a') v x y g
          (\ z h → cart a (id-hom A a) u (\ (t , s) → u s) z h)
    , \ cart b w k T z h →
        cart (p b) (ap-hom A B p b a w) (ap-hom A B p b a' k)
          (ap-hom2 A B p b a a' w u k T) z h)

#def is-cartesian-artin-gluing-arrow
  ( A B : U)
  ( p : A → B)
  ( (b , (a , h)) (b' , (a' , h')) : artin-gluing A B p)
  ( g : hom (artin-gluing A B p) (b , (a , h)) (b' , (a' , h')))
  : U
  :=
    is-cartesian-arrow A a a' (\ t → first (second (g t))) (artin-gluing-over-domain A B p)
      (b , h) (b' , h') (\ t → (first (g t) , second (second (g t))))

#def artin-gluing-into-arrows
  ( A B : U)
  ( p : A → B)
  : artin-gluing A B p → artin-gluing B B (identity B)
  := \ (b , (a , h)) → (b , (p a , h))

#def is-cartesian-artin-gluing-arrow-iff-image-is-cartesian
  ( extext : ExtExt)
  ( A B : U)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( (b , (a , h)) (b' , (a' , h')) : artin-gluing A B p)
  ( g : hom (artin-gluing A B p) (b , (a , h)) (b' , (a' , h')))
  : let j := artin-gluing-into-arrows A B p in
    iff
      (is-cartesian-artin-gluing-arrow A B p (b , (a , h)) (b' , (a' , h')) g)
      (is-cartesian-artin-gluing-arrow B B (identity B)
        (j (b , (a , h))) (j (b' , (a' , h'))) (\ t → j (g t)))
  :=
    let Q := comma-over B B (identity B) in
    is-cartesian-arrow-iff-cartesian-after-substitution extext A B Q
      (is-inner-family-relative-comma-over extext B B seg-B seg-B (identity B))
      (has-cocartesian-lifts-relative-comma-over extext B B seg-B seg-B (identity B))
      p a a' (\ t → first (second (g t))) (b , h) (b' , h')
      (\ t → (first (g t) , second (second (g t))))

#def preserves-colimits-of-shape
  ( I X Y : U)
  ( f : X → Y)
  : U
  :=
    (F : I → X) → (c : colimit I X F) →
      is-initial (cocone I Y (\ i → f (F i)))
        (postcompose-cocone-with-map I X Y F f (first c))

#def artin-gluing-cocone-has-colimit-projections
  ( I A B : U)
  ( p : A → B)
  ( F : I → artin-gluing A B p)
  ( c : cocone I (artin-gluing A B p) F)
  : U
  :=
    let G := artin-gluing A B p in
    product
      (is-initial (cocone I B (\ i → first (F i)))
        (postcompose-cocone-with-map I G B F (\ x → first x) c))
      (is-initial (cocone I A (\ i → first (second (F i))))
        (postcompose-cocone-with-map I G A F (\ x → first (second x)) c))

#def arrow-cocone-has-colimit-projections
  ( I B : U)
  : (F : I → artin-gluing B B (identity B)) → cocone I (artin-gluing B B (identity B)) F → U
  := artin-gluing-cocone-has-colimit-projections I B B (identity B)

#def artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : I → A) → colimit I A F)
  ( colims-B : (F : I → B) → colimit I B F)
  ( preserves : preserves-colimits-of-shape I A B p)
  ( F : I → artin-gluing A B p)
  ( c : colimit I (artin-gluing A B p) F)
  : let j := artin-gluing-into-arrows A B p in
    arrow-cocone-has-colimit-projections I B (\ i → j (F i))
      (postcompose-cocone-with-map I (artin-gluing A B p) (artin-gluing B B (identity B)) F j (first c))
  :=
    let base := artin-gluing-base-projection-preserves-colimits I A B funext extext seg-A seg-B p colims-A colims-B F c in
    let domain := artin-gluing-domain-projection-preserves-colimits I A B funext extext seg-A seg-B p colims-A colims-B F c in
    let projected : colimit I A (\ i → first (second (F i))) :=
      (postcompose-cocone-with-map I (artin-gluing A B p) A F (\ z → first (second z)) (first c) , domain) in
    (base , preserves (\ i → first (second (F i))) projected)
```


## Descent for colimit cocones

In the gluing of the identity, cartesian arrows are exactly the
representable pullback squares. Descent for a shape says that if
the transition squares in a diagram of arrows are pullbacks, then
the squares from the stages to its componentwise colimit are also
pullbacks. The following formulation uses the two projected
colimit cocones as input to that property.

```rzk
#def arrow-colimit-descent
  ( I B : U)
  : U
  :=
    let G := artin-gluing B B (identity B) in
    (F : I → G) → (c : cocone I G F) →
    arrow-cocone-has-colimit-projections I B F c →
    ((i i' : I) → (u : hom I i i') →
      is-cartesian-artin-gluing-arrow B B (identity B) (F i) (F i') (ap-hom I G F i i' u)) →
    (i : I) → is-cartesian-artin-gluing-arrow B B (identity B) (F i) (first c)
      (\ t → second c t i)

#def artin-gluing-colimit-legs-are-cartesian-from-descent
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : I → A) → colimit I A F)
  ( colims-B : (F : I → B) → colimit I B F)
  ( preserves : preserves-colimits-of-shape I A B p)
  ( descent : arrow-colimit-descent I B)
  ( F : I → artin-gluing A B p)
  ( c : colimit I (artin-gluing A B p) F)
  ( transitions : (i i' : I) → (u : hom I i i') →
    is-cartesian-artin-gluing-arrow A B p (F i) (F i') (ap-hom I (artin-gluing A B p) F i i' u))
  : (i : I) → is-cartesian-artin-gluing-arrow A B p (F i) (first (first c))
      (\ t → second (first c) t i)
  :=
    let G := artin-gluing A B p in
    let Ar := artin-gluing B B (identity B) in
    let j := artin-gluing-into-arrows A B p in
    let J : I → Ar := \ i → j (F i) in
    let cocone-J := postcompose-cocone-with-map I G Ar F j (first c) in
    let projections := artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
      funext extext I A B seg-A seg-B p colims-A colims-B preserves F c in
    let transfer := is-cartesian-artin-gluing-arrow-iff-image-is-cartesian extext A B seg-B p in
    \ i → second (transfer (F i) (first (first c)) (\ t → second (first c) t i))
      (descent J cocone-J projections
        (\ k k' u → first (transfer (F k) (F k') (ap-hom I G F k k' u)) (transitions k k' u)) i)
```

## Colimits of pointwise pullback squares

A morphism of two arrow cocones is given by a natural transformation
on their diagrams and a map between their apices, together with a
square making them compatible. The interchange property says that
the apex square is a pullback when both cocones are componentwise
colimits and the squares at the stages are pullbacks.

```rzk
#def is-compatible-cocone-map
  ( I C : U)
  ( F F' : I → C)
  ( c : cocone I C F)
  ( c' : cocone I C F')
  ( e : hom (I → C) F F')
  ( k : hom C (first c) (first c'))
  : U
  :=
    arrow-square-with-boundary (I → C) F F' (constant I C (first c)) (constant I C (first c'))
      e (\ t i → k t) (second c) (second c')

#def arrow-colimit-interchange
  ( I B : U)
  : U
  :=
    let G := artin-gluing B B (identity B) in
    (F F' : I → G) → (c : cocone I G F) → (c' : cocone I G F') →
    (e : hom (I → G) F F') → (k : hom G (first c) (first c')) →
    is-compatible-cocone-map I G F F' c c' e k →
    arrow-cocone-has-colimit-projections I B F c →
    arrow-cocone-has-colimit-projections I B F' c' →
    ((i : I) → is-cartesian-artin-gluing-arrow B B (identity B) (F i) (F' i) (\ t → e t i)) →
    is-cartesian-artin-gluing-arrow B B (identity B) (first c) (first c') k

#def artin-gluing-apex-map-is-cartesian-from-interchange
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : I → A) → colimit I A F)
  ( colims-B : (F : I → B) → colimit I B F)
  ( preserves : preserves-colimits-of-shape I A B p)
  ( interchange : arrow-colimit-interchange I B)
  ( F F' : I → artin-gluing A B p)
  ( c : colimit I (artin-gluing A B p) F)
  ( c' : colimit I (artin-gluing A B p) F')
  ( e : hom (I → artin-gluing A B p) F F')
  ( k : hom (artin-gluing A B p) (first (first c)) (first (first c')))
  ( compatible : is-compatible-cocone-map I (artin-gluing A B p) F F' (first c) (first c') e k)
  ( stages : (i : I) → is-cartesian-artin-gluing-arrow A B p (F i) (F' i) (\ t → e t i))
  : is-cartesian-artin-gluing-arrow A B p (first (first c)) (first (first c')) k
  :=
    let G := artin-gluing A B p in
    let Ar := artin-gluing B B (identity B) in
    let j := artin-gluing-into-arrows A B p in
    let J : I → Ar := \ i → j (F i) in
    let J' : I → Ar := \ i → j (F' i) in
    let project := artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
      funext extext I A B seg-A seg-B p colims-A colims-B preserves in
    let transfer := is-cartesian-artin-gluing-arrow-iff-image-is-cartesian extext A B seg-B p in
    second (transfer (first (first c)) (first (first c')) k)
      (interchange J J'
        (postcompose-cocone-with-map I G Ar F j (first c))
        (postcompose-cocone-with-map I G Ar F' j (first c'))
        (\ t i → j (e t i)) (\ t → j (k t))
        (\ ts i → j (compatible ts i)) (project F c) (project F' c')
        (\ i → first (transfer (F i) (F' i) (\ t → e t i)) (stages i)))

#def artin-gluing-colimit-map-is-cartesian-from-interchange
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  ( colims-A : (F : I → A) → colimit I A F)
  ( colims-B : (F : I → B) → colimit I B F)
  ( preserves : preserves-colimits-of-shape I A B p)
  ( interchange : arrow-colimit-interchange I B)
  ( L : (I → artin-gluing A B p) → artin-gluing A B p)
  ( adj : is-transposing-adj (I → artin-gluing A B p) (artin-gluing A B p) L
      (constant I (artin-gluing A B p)))
  ( F F' : I → artin-gluing A B p)
  ( e : hom (I → artin-gluing A B p) F F')
  ( stages : (i : I) → is-cartesian-artin-gluing-arrow A B p (F i) (F' i) (\ t → e t i))
  : let G := artin-gluing A B p in
    is-cartesian-artin-gluing-arrow A B p (L F) (L F') (ap-hom (I → G) G L F F' e)
  :=
    let G := artin-gluing A B p in
    let P : B → U := comma-under A B p in
    let seg-G := is-segal-total-type-is-inner B P (is-inner-family-relative-comma-under extext A B seg-A seg-B p) in
    let choose := colimit-from-diagonal-adjunction extext I G seg-G L adj in
    let colim-unit := transposing-unit-component (I → G) G L (constant I G) adj in
    artin-gluing-apex-map-is-cartesian-from-interchange funext extext I A B seg-A seg-B p colims-A colims-B
      preserves interchange F F' (choose F) (choose F') e (ap-hom (I → G) G L F F' e)
      (\ (t , r) → colim-unit (e t) r) stages
```


## Detecting isomorphisms on the projections

For a family of discrete types over a Rezk type, a total arrow is
invertible whenever its projection is invertible. Apply this
first to arrows in a slice of \(B\), and then use the two
projections of \(\operatorname{Gl}(p)\).

```rzk
#def is-iso-total-arrow-over-iso-in-discrete-family
  ( B : U)
  ( P : B → U)
  ( rezk-B : is-rezk B)
  ( inner-P : is-inner-family B P)
  ( discrete-P : (b : B) → is-discrete (P b))
  ( (b , x) (c , y) : total-type B P)
  ( h : hom (total-type B P) (b , x) (c , y))
  ( iso-base : is-iso-arrow B (first rezk-B) b c (\ t → first (h t)))
  : is-iso-arrow (total-type B P) (is-segal-total-type-is-inner B P inner-P) (b , x) (c , y) h
  :=
    let E := total-type B P in
    let seg-E := is-segal-total-type-is-inner B P inner-P in
    let H : (c' : B) → hom B b c' → U := \ c' v →
      (y' : P c') → (g : dhom B b c' v P x y') →
        is-iso-arrow E seg-E (b , x) (c' , y') (\ t → (v t , g t)) in
    let vertical : H b (id-hom B b) := \ z g →
      second (is-iso-vertical-arrow-in-segal-total-type B P (first rezk-B) seg-E b (second inner-P b) x z g)
        (has-iso-arrows-is-segal-is-discrete (P b) (discrete-P b) (second inner-P b) x z g) in
    let i : Iso B (first rezk-B) b c := ((\ t → first (h t)) , iso-base) in
    let path := eq-iso-is-rezk B rezk-B b c i in
    let over-path := ind-path B b (\ c' eq → H c' (hom-eq B b c' eq)) vertical c path in
    transport (hom B b c) (H c) (hom-eq B b c path) (first i)
      (compute-first-iso-eq-eq-iso-is-rezk B rezk-B b c i) over-path y (\ t → second (h t))

#def is-segal-artin-gluing
  ( extext : ExtExt)
  ( A B : U)
  ( seg-A : is-segal A)
  ( seg-B : is-segal B)
  ( p : A → B)
  : is-segal (artin-gluing A B p)
  :=
    is-segal-total-type-is-inner B (comma-under A B p)
      (is-inner-family-relative-comma-under extext A B seg-A seg-B p)

#def is-iso-artin-gluing-arrow-from-projections
  ( extext : ExtExt)
  ( A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( p : A → B)
  ( x y : artin-gluing A B p)
  ( h : hom (artin-gluing A B p) x y)
  ( iso-base : is-iso-arrow B (first rezk-B) (first x) (first y) (\ t → first (h t)))
  ( iso-domain : is-iso-arrow A (first rezk-A) (first (second x)) (first (second y)) (\ t → first (second (h t))))
  : is-iso-arrow (artin-gluing A B p) (is-segal-artin-gluing extext A B (first rezk-A) (first rezk-B) p) x y h
  :=
    let P := artin-gluing-over-domain A B p in
    let E := total-type A P in
    let G := artin-gluing A B p in
    let seg-A := first rezk-A in
    let seg-B := first rezk-B in
    let inner-P := is-inner-artin-gluing-over-domain extext A B seg-A seg-B p in
    let seg-E := is-segal-total-type-is-inner A P inner-P in
    let seg-G := is-segal-artin-gluing extext A B seg-A seg-B p in
    let e := equiv-artin-gluing-total-over-domain A B p in
    let unpack : E → G := \ (a' , (b' , k)) → (b' , (a' , k)) in
    let a := first (second x) in
    let z : P a := second (first e x) in
    let a' := first (second y) in
    let H : (c : A) → hom A a c → U := \ c v →
      (w : P c) → (g : dhom A a c v P z w) →
        is-iso-arrow B seg-B (first z) (first w) (\ t → first (g t)) →
        is-iso-arrow E seg-E (a , z) (c , w) (\ t → (v t , g t)) in
    let vertical : H a (id-hom A a) := \ w g iso-g →
      let Q : B → U := \ b' → hom B b' (p a) in
      let inner-Q := is-inner-family-of-arrows-between-maps extext B B seg-B seg-B (identity B) (\ _ → p a) in
      let fiber-iso :=
        is-iso-total-arrow-over-iso-in-discrete-family B Q rezk-B inner-Q
          (\ b' → is-discrete-hom-is-segal B seg-B b' (p a)) z w g iso-g in
      second (is-iso-vertical-arrow-in-segal-total-type A P seg-A seg-E a
        (is-segal-total-type-is-inner B Q inner-Q) z w g) fiber-iso in
    let i : Iso A seg-A a a' := ((\ t → first (second (h t))) , iso-domain) in
    let path := eq-iso-is-rezk A rezk-A a a' i in
    let over-path := ind-path A a (\ c eq → H c (hom-eq A a c eq)) vertical a' path in
    let iso := transport (hom A a a') (H a') (hom-eq A a a' path) (first i)
      (compute-first-iso-eq-eq-iso-is-rezk A rezk-A a a' i) over-path
      (second (first e y)) (\ t → (first (h t) , second (second (h t)))) iso-base in
    ap-hom-is-iso-arrow E G seg-E seg-G unpack (first e x) (first e y) (\ t → first e (h t)) iso
```


## Detecting colimits on the projections

When both component types are Rezk, the two projections jointly
detect colimit cocones. Compare the chosen gluing colimit with
the proposed cocone. The comparison projects to isomorphisms of
colimit cocones and is therefore invertible at the apex. The
family of cocones over an apex is discrete, so the comparison
itself is invertible. In particular, applying \(p\) to the
second projection gives a colimit of arrows when \(p\) preserves
colimits of the indexing type.

```rzk
#def is-iso-any-arrow-between-initial-objects
  ( X : U)
  ( seg-X : is-segal X)
  ( x y : X)
  ( init-x : is-initial X x)
  ( init-y : is-initial X y)
  ( g : hom X x y)
  : is-iso-arrow X seg-X x y g
  :=
    let i := iso-initial X seg-X x y init-x init-y in
    transport (hom X x y) (is-iso-arrow X seg-X x y)
      (first i) g (second (init-x y) g) (second i)

#def artin-gluing-cocone-is-colimit-from-colimit-projections
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I A B : U)
  ( rezk-A : is-rezk A)
  ( rezk-B : is-rezk B)
  ( p : A → B)
  ( colims-A : (F : I → A) → colimit I A F)
  ( colims-B : (F : I → B) → colimit I B F)
  ( F : I → artin-gluing A B p)
  ( c : cocone I (artin-gluing A B p) F)
  ( projected : artin-gluing-cocone-has-colimit-projections I A B p F c)
  : is-initial (cocone I (artin-gluing A B p) F) c
  :=
    let G := artin-gluing A B p in
    let C := cocone I G F in
    let seg-A := first rezk-A in
    let seg-B := first rezk-B in
    let rezk-G := is-rezk-artin-gluing extext A B rezk-A rezk-B p in
    let seg-G := first rezk-G in
    let seg-C := is-segal-cocone-is-segal funext extext I G seg-G F in
    let L := chosen-artin-gluing-colimit I A B funext extext seg-A seg-B p colims-A colims-B F in
    let h := first (second L c) in
    let F-B : I → B := \ i → first (F i) in
    let C-B := cocone I B F-B in
    let seg-C-B := is-segal-cocone-is-segal funext extext I B seg-B F-B in
    let pr-B := postcompose-cocone-with-map I G B F (\ x → first x) in
    let L-B := pr-B (first L) in
    let c-B := pr-B c in
    let h-B := ap-hom C C-B pr-B (first L) c h in
    let init-L-B := artin-gluing-base-projection-preserves-colimits I A B funext extext
      seg-A seg-B p colims-A colims-B F L in
    let iso-B := is-iso-any-arrow-between-initial-objects C-B seg-C-B L-B c-B init-L-B (first projected) h-B in
    let iso-base := ap-hom-is-iso-arrow C-B B seg-C-B seg-B (\ x → first x) L-B c-B h-B iso-B in
    let F-A : I → A := \ i → first (second (F i)) in
    let C-A := cocone I A F-A in
    let seg-C-A := is-segal-cocone-is-segal funext extext I A seg-A F-A in
    let pr-A := postcompose-cocone-with-map I G A F (\ x → first (second x)) in
    let L-A := pr-A (first L) in
    let c-A := pr-A c in
    let h-A := ap-hom C C-A pr-A (first L) c h in
    let init-L-A := artin-gluing-domain-projection-preserves-colimits I A B funext extext
      seg-A seg-B p colims-A colims-B F L in
    let iso-A := is-iso-any-arrow-between-initial-objects C-A seg-C-A L-A c-A init-L-A (second projected) h-A in
    let iso-domain := ap-hom-is-iso-arrow C-A A seg-C-A seg-A (\ x → first x) L-A c-A h-A iso-A in
    let iso-apex := is-iso-artin-gluing-arrow-from-projections extext A B rezk-A rezk-B p
      (first (first L)) (first c) (\ t → first (h t)) iso-base iso-domain in
    let P := family-cocone I G F in
    let seg-diagrams := is-segal-function-type funext I (\ _ → G) (\ _ → seg-G) in
    let discrete-P : (x : G) → is-discrete (P x) :=
      \ x → is-discrete-hom-is-segal (I → G) seg-diagrams F (constant I G x) in
    let inner-P : is-inner-family G P :=
      ((seg-G , seg-C) , \ x → is-segal-is-discrete extext (P x) (discrete-P x)) in
    let iso-cocone := is-iso-total-arrow-over-iso-in-discrete-family G P rezk-G inner-P discrete-P
      (first L) c h iso-apex in
    is-initial-iso-is-initial extext C seg-C (first L) c (second L) (h , iso-cocone)

#def artin-gluing-into-arrows-preserves-colimits
  ( funext : FunExt)
  ( extext : ExtExt)
  ( I A B : U)
  ( seg-A : is-segal A)
  ( rezk-B : is-rezk B)
  ( p : A → B)
  ( colims-A : (F : I → A) → colimit I A F)
  ( colims-B : (F : I → B) → colimit I B F)
  ( preserves : preserves-colimits-of-shape I A B p)
  : preserves-colimits-of-shape I (artin-gluing A B p) (artin-gluing B B (identity B))
      (artin-gluing-into-arrows A B p)
  :=
    let j := artin-gluing-into-arrows A B p in
    \ F c → artin-gluing-cocone-is-colimit-from-colimit-projections
      funext extext I B B rezk-B rezk-B (identity B) colims-B colims-B (\ i → j (F i))
      (postcompose-cocone-with-map I (artin-gluing A B p) (artin-gluing B B (identity B)) F j (first c))
      (artin-gluing-colimit-gives-arrow-cocone-with-colimit-projections
        funext extext I A B seg-A (first rezk-B) p colims-A colims-B preserves F c)
```
