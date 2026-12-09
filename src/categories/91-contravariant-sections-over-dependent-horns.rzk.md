# Contravariant sections over dependent triangles and horns

The horizontal cocartesian lifts yield arrows from points of
the dependent triangle total to its right edge. These arrows
stay in the horn when they start there. A contravariant family
on the triangle total therefore has the same type of sections
on the triangle and on the horn: each section is determined by
its restriction to the right edge.

```rzk
#lang rzk-1

#section horizontal-lifts-and-contravariant-sections

#variable B : U
#variable P : B → U
#variable base : Δ² → B
#variable funext : FunExt
#variable extext : ExtExt
#variable inner-P : is-inner-family B P
#variable rezk-P : (b : B) → is-rezk (P b)
#variable lifts : has-cocartesian-lifts B P

#def point-of-dependent-triangle uses (B P base)
  : (p : Δ²) → P (base p) → triangle-dependent-shape-total B P base
  := shape-total-point (2 × 2) Δ² (\ p → P (base p))

#def horizontal-transport-to-right-edge uses (B P base funext extext inner-P rezk-P lifts)
  ( (t , s) : Δ²)
  ( x : P (base (t , s)))
  : P (base (1₂ , s))
  :=
    first (suffix-lifts-for-endpoint-sections funext extext B P inner-P rezk-P lifts
      (base (s , s)) (base (1₂ , s)) (horizontal-row-of-base-triangle B base s) t x)

#def horizontal-arrow-to-right-edge uses (B P base funext extext inner-P rezk-P lifts)
  ( (t , s) : Δ²)
  ( x : P (base (t , s)))
  : hom (triangle-dependent-shape-total B P base) (point-of-dependent-triangle (t , s) x)
      (point-of-dependent-triangle (1₂ , s) (horizontal-transport-to-right-edge (t , s) x))
  :=
    \ r → point-of-dependent-triangle (sup t r , s)
      (point-along-endpoint-transport funext extext B P inner-P rezk-P lifts
        (base (s , s)) (base (1₂ , s)) (horizontal-row-of-base-triangle B base s) t r x)

#variable D : triangle-dependent-shape-total B P base → U
#variable rho : 2 → TOPE

#def dependent-sections-on-horizontal-neighborhood uses (B P base D rho)
  : U
  := (p : horizontal-neighborhood rho) → (x : P (base p)) → D (point-of-dependent-triangle p x)

#def dependent-sections-on-right-edge uses (B P base D)
  : U
  := (s : Δ¹) → (x : P (base (1₂ , s))) → D (point-of-dependent-triangle (1₂ , s) x)

#def restrict-dependent-sections-to-right-edge uses (B P base D rho)
  : dependent-sections-on-horizontal-neighborhood → dependent-sections-on-right-edge
  := \ f s x → f (1₂ , s) x

#def is-equiv-restrict-contravariant-sections-to-right-edge
  uses (B P base D rho funext extext inner-P rezk-P lifts)
  ( contra-D : is-contravariant (triangle-dependent-shape-total B P base) D)
  : is-equiv dependent-sections-on-horizontal-neighborhood dependent-sections-on-right-edge
      restrict-dependent-sections-to-right-edge
  :=
    let T := triangle-dependent-shape-total B P base in
    let A := dependent-sections-on-horizontal-neighborhood in
    let C := dependent-sections-on-right-edge in
    let res : A → C := restrict-dependent-sections-to-right-edge in
    let transport-back :
        (g : C) → ((t , s) : horizontal-neighborhood rho) → (x : P (base (t , s))) →
          is-contr (dhom-to T (point-of-dependent-triangle (t , s) x)
            (point-of-dependent-triangle (1₂ , s) (horizontal-transport-to-right-edge (t , s) x))
            (horizontal-arrow-to-right-edge (t , s) x) D (g s (horizontal-transport-to-right-edge (t , s) x))) :=
      \ g (t , s) x → contra-D (point-of-dependent-triangle (t , s) x)
        (point-of-dependent-triangle (1₂ , s) (horizontal-transport-to-right-edge (t , s) x))
        (horizontal-arrow-to-right-edge (t , s) x) (g s (horizontal-transport-to-right-edge (t , s) x)) in
    let extend : C → A := \ g p x → first (first (transport-back g p x)) in
    let retr : (f : A) → extend (res f) = f := \ f →
      let F : horizontal-neighborhood rho → U := \ p → (x : P (base p)) → D (point-of-dependent-triangle p x) in
      naiveextext-extext extext (2 × 2) (horizontal-neighborhood rho) (\ _ → BOT) F (\ _ → recBOT)
        (extend (res f)) f (\ (t , s) →
          eq-htpy funext (P (base (t , s))) (\ x → D (point-of-dependent-triangle (t , s) x))
            (extend (res f) (t , s)) (f (t , s))
            (\ x →
              let k := transport-back (res f) (t , s) x in
              let source := point-of-dependent-triangle (t , s) x in
              let end-value := horizontal-transport-to-right-edge (t , s) x in
              let target := point-of-dependent-triangle (1₂ , s) end-value in
              let u := horizontal-arrow-to-right-edge (t , s) x in
              let D-lift : D source → U := \ a → dhom T source target u D a (res f s end-value) in
              let known : dhom-to T source target u D (res f s end-value) :=
                (f (t , s) x , \ r → f (sup t r , s)
                  (point-along-endpoint-transport funext extext B P inner-P rezk-P lifts
                    (base (s , s)) (base (1₂ , s)) (horizontal-row-of-base-triangle B base s) t r x)) in
              first-path-Σ (D source) D-lift (first k) known (second k known))) in
    let sect : (g : C) → res (extend g) = g := \ g →
      let F : Δ¹ → U := \ s → (x : P (base (1₂ , s))) → D (point-of-dependent-triangle (1₂ , s) x) in
      naiveextext-extext extext 2 Δ¹ (\ _ → BOT) F (\ _ → recBOT)
        (res (extend g)) g (\ s →
          eq-htpy funext (P (base (1₂ , s))) (\ x → D (point-of-dependent-triangle (1₂ , s) x))
            (res (extend g) s) (g s)
            (\ x →
              let k := transport-back g (1₂ , s) x in
              let at := point-of-dependent-triangle (1₂ , s) x in
              let known : dhom-to T at at (id-hom T at) D (g s x) := (g s x , \ _ → g s x) in
              first-path-Σ (D at) (\ a → dhom T at at (id-hom T at) D a (g s x))
                (first k) known (second k known))) in
    ((extend , retr) , (extend , sect))

#end horizontal-lifts-and-contravariant-sections
```

## Restriction of ordinary dependent functions

Induction on the realised dependent shape identifies sections
with functions of the shape point and the coefficient. In this
presentation the two right-edge restrictions have the same
composite.

```rzk
#def equiv-sections-over-dependent-shape-total
  ( funext : FunExt)
  ( I : CUBE)
  ( phi : I → TOPE)
  ( A : phi → U)
  ( D : dependent-shape-total I phi A → U)
  : Equiv ((z : dependent-shape-total I phi A) → D z)
      ((p : phi) → (x : A p) → D (shape-total-point I phi A p x))
  :=
    let Z := dependent-shape-total I phi A in
    let eval : ((z : Z) → D z) → ((p : phi) → (x : A p) → D (shape-total-point I phi A p x)) :=
      \ f p x → f (shape-total-point I phi A p x) in
    let glue := ind-dependent-shape-total I phi A D in
    let retr : (f : (z : Z) → D z) → glue (eval f) = f :=
      \ f →
        eq-htpy funext Z D (glue (eval f)) f
          (ind-dependent-shape-total I phi A (\ z → glue (eval f) z = f z) (\ _ _ → refl)) in
    (eval , ((glue , retr) , (glue , \ _ → refl)))

#def is-equiv-restrict-contravariant-sections-to-dependent-horn
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B : U)
  ( P : B → U)
  ( base : Δ² → B)
  ( inner-P : is-inner-family B P)
  ( rezk-P : (b : B) → is-rezk (P b))
  ( lifts : has-cocartesian-lifts B P)
  ( D : triangle-dependent-shape-total B P base → U)
  ( contra-D : is-contravariant (triangle-dependent-shape-total B P base) D)
  : is-equiv
      ((z : triangle-dependent-shape-total B P base) → D z)
      ((w : horn-dependent-shape-total B P base) → D (horn-to-triangle-dependent-shape-total B P base w))
      (\ f w → f (horn-to-triangle-dependent-shape-total B P base w))
  :=
    let T := triangle-dependent-shape-total B P base in
    let H := horn-dependent-shape-total B P base in
    let incl := horn-to-triangle-dependent-shape-total B P base in
    let A : U := (z : T) → D z in
    let C : U := (w : H) → D (incl w) in
    let A' := dependent-sections-on-horizontal-neighborhood B P base D (\ _ → TOP) in
    let C' := dependent-sections-on-horizontal-neighborhood B P base D (\ s → s ≡ 0₂) in
    let R := dependent-sections-on-right-edge B P base D in
    let eval-T := restrict-dependent-sections-to-right-edge B P base D (\ _ → TOP) in
    let eval-H := restrict-dependent-sections-to-right-edge B P base D (\ s → s ≡ 0₂) in
    let restrict : A' → C' := \ f p x → f p x in
    let e-T := is-equiv-restrict-contravariant-sections-to-right-edge B P base funext extext inner-P rezk-P lifts D
      (\ _ → TOP) contra-D in
    let e-H := is-equiv-restrict-contravariant-sections-to-right-edge B P base funext extext inner-P rezk-P lifts D
      (\ s → s ≡ 0₂) contra-D in
    let e := is-equiv-right-factor A' C' R restrict eval-H e-H e-T in
    let eval-A : Equiv A A' := equiv-sections-over-dependent-shape-total funext (2 × 2) Δ² (\ p → P (base p)) D in
    let eval-C : Equiv C C' := equiv-sections-over-dependent-shape-total funext (2 × 2) Λ²₁ (\ p → P (base p)) (\ w → D (incl w)) in
    is-equiv-Equiv-is-equiv A C (\ f w → f (incl w)) A' C' restrict
      (((first eval-A , first eval-C) , \ _ → refl) , (second eval-A , second eval-C)) e
```

## Applying the comparison to the covariant pushout

For a fixed Segal target, the family asserting constancy of maps
out of a comparison fiber has a section on the horn. If that
family is contravariant, the preceding theorem extends this
section to the whole triangle and the Segal mapping comparison
follows.

```rzk
#def covariant-pushout-fiber-mapping-property
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( z : triangle-dependent-shape-total B P base)
  : U
  :=
    let F := fib (covariant-triangle-pushout extext B P cov-P base)
      (triangle-dependent-shape-total B P base) (compare-covariant-triangle-pushout extext B P cov-P base) z in
    is-equiv S (F → S) (constant F S)

#def is-equiv-restrict-to-covariant-horn-if-fiber-mapping-property-is-contravariant
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( P : B → U)
  ( seg-B : is-segal B)
  ( cov-P : is-covariant B P)
  ( base : Δ² → B)
  ( seg-S : is-segal S)
  ( contra-property : is-contravariant (triangle-dependent-shape-total B P base)
    (covariant-pushout-fiber-mapping-property extext B S P cov-P base))
  : is-equiv-restrict-maps-to-horn-dependent-shape-total B S P base
  :=
    let Q := covariant-triangle-pushout extext B P cov-P base in
    let T := triangle-dependent-shape-total B P base in
    let H := horn-dependent-shape-total B P base in
    let incl := horn-to-triangle-dependent-shape-total B P base in
    let k := compare-covariant-triangle-pushout extext B P cov-P base in
    let property := covariant-pushout-fiber-mapping-property extext B S P cov-P base in
    let inner-P := is-inner-covariant-family extext B seg-B P cov-P in
    let rezk-P : (b : B) → is-rezk (P b) :=
      \ b → is-rezk-is-discrete extext (P b) (is-discrete-is-covariant B P cov-P b) in
    let lifts := has-cocartesian-lifts-covariant-family B P inner-P cov-P in
    let extend := section-is-equiv ((z : T) → property z) ((w : H) → property (incl w))
      (\ f w → f (incl w)) (is-equiv-restrict-contravariant-sections-to-dependent-horn
        funext extext B P base inner-P rezk-P lifts property contra-property) in
    let on-horn : (w : H) → property (incl w) :=
      \ w → is-equiv-constant-is-contr-domain funext (fib Q T k (incl w)) S
        (is-contr-covariant-triangle-comparison-fiber-over-horn funext extext B P cov-P base w) in
    second (iff-horn-restriction-and-covariant-pushout-comparison funext extext B P cov-P base S seg-S)
      (is-equiv-precomposition-from-constant-maps-on-fibers funext Q T S k (extend on-horn))
```
