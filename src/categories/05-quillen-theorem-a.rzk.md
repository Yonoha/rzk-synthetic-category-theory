# Quillen's theorem A

The comma type \((u\downarrow b)\) consists of pairs \((a,s)\) with
\(s:u(a)\to b\). The initiality condition uses this orientation and
covariant families. The dual finality condition uses \((b\downarrow u)\)
and contravariant families.

We use the universal property of weak contractibility against discrete
types, as in the groupoid-completion condition in
[Gratzer–Weinberger–Buchholtz, v4, §§5.2–5.3](https://arxiv.org/pdf/2501.13229v4#page=30).
Here initiality and finality are formulated using sections of covariant and
contravariant families in the current sHoTT universe. The equivalences use
Segalness of \(B\), function extensionality, and extension extensionality.
The weakly contractible comma criterion implies initiality and finality
with function extensionality alone. For the restriction results in a Segal
target, compare [Cisinski–Cnossen–Walde, Chapter 9](https://animarium.org/synthetic-category-theory/chapter/cofinality/index.html).

```rzk
#lang rzk-1

#def comma-over
  ( A B : U)
  ( u : A → B)
  ( b : B)
  : U
  := Σ (a : A) , hom B (u a) b

#def comma-over-proj
  ( A B : U)
  ( u : A → B)
  ( b : B)
  : comma-over A B u b → A
  := \ (a , _) → a

#def is-weakly-contractible-for
  ( K S : U)
  : U
  := is-equiv S (K → S) (constant K S)

#def is-weakly-contractible
  ( K : U)
  : U
  := (S : U) → is-discrete S → is-weakly-contractible-for K S

#def restrict-sections
  ( A B : U)
  ( u : A → B)
  ( P : B → U)
  ( σ : (b : B) → P b)
  : (a : A) → P (u a)
  := \ a → σ (u a)

#def is-initial-functor
  ( A B : U)
  ( u : A → B)
  : U
  :=
    (P : B → U) → is-covariant B P →
    is-equiv ((b : B) → P b) ((a : A) → P (u a))
      (restrict-sections A B u P)

#def is-final-functor
  ( A B : U)
  ( u : A → B)
  : U
  :=
    (P : B → U) → is-contravariant B P →
    is-equiv ((b : B) → P b) ((a : A) → P (u a))
      (restrict-sections A B u P)
```


## Extending sections

Transport a section on \(A\) along the comma arrows. Weak
contractibility turns that function on each comma type into a point of
the fiber over \(b\). At an object of the form \(u(a)\), the identity
arrow compares this point with the original section. The lift supplied
by a section on \(B\) verifies the other inverse law.

```rzk
#def is-equiv-restrict-sections-from-constant-equivalences
  ( funext : FunExt)
  ( A B : U)
  ( u : A → B)
  ( P K : B → U)
  ( constant-is-equiv : (b : B) → is-weakly-contractible-for (K b) (P b))
  ( at-image : (a : A) → K (u a))
  ( lift : ((a : A) → P (u a)) → (b : B) → K b → P b)
  ( lift-at-image : (ρ : (a : A) → P (u a)) → (a : A) → lift ρ (u a) (at-image a) = ρ a)
  ( lift-restriction : (σ : (b : B) → P b) → (b : B) → (k : K b) →
      lift (restrict-sections A B u P σ) b k = σ b)
  : is-equiv ((b : B) → P b) ((a : A) → P (u a))
      (restrict-sections A B u P)
  :=
    let const-equiv : (b : B) → Equiv (P b) (K b → P b) :=
      \ b → (constant (K b) (P b) , constant-is-equiv b) in
    let from-function : (b : B) → (K b → P b) → P b :=
      \ b → first (inv-equiv (P b) (K b → P b) (const-equiv b)) in
    let extend : ((a : A) → P (u a)) → (b : B) → P b :=
      \ ρ b → from-function b (lift ρ b) in
    is-equiv-has-inverse
      ((b : B) → P b) ((a : A) → P (u a)) (restrict-sections A B u P)
      ( extend
      , ( \ σ → eq-htpy funext B P (extend (restrict-sections A B u P σ)) σ
          ( \ b → concat (P b)
            ( extend (restrict-sections A B u P σ) b)
            ( from-function b (constant (K b) (P b) (σ b)))
            ( σ b)
            ( ap (K b → P b) (P b)
              ( lift (restrict-sections A B u P σ) b)
              ( constant (K b) (P b) (σ b))
              ( from-function b)
              ( eq-htpy funext (K b) (\ _ → P b)
                ( lift (restrict-sections A B u P σ) b)
                ( constant (K b) (P b) (σ b))
                ( lift-restriction σ b)))
            ( inv-equiv-cancel (P b) (K b → P b) (const-equiv b) (σ b)))
        , \ ρ → eq-htpy funext A (\ a → P (u a)) (restrict-sections A B u P (extend ρ)) ρ
          ( \ a → concat (P (u a))
            ( extend ρ (u a))
            ( lift ρ (u a) (at-image a))
            ( ρ a)
            ( ap (K (u a) → P (u a)) (P (u a))
              ( constant (K (u a)) (P (u a)) (extend ρ (u a)))
              ( lift ρ (u a))
              ( \ g → g (at-image a))
              ( inv-equiv-cancel' (P (u a)) (K (u a) → P (u a))
                (const-equiv (u a)) (lift ρ (u a))))
            ( lift-at-image ρ a))))

#def is-initial-functor-weakly-contractible-comma-over
  ( funext : FunExt)
  ( A B : U)
  ( u : A → B)
  ( weakly-contractible : (b : B) → is-weakly-contractible (comma-over A B u b))
  : is-initial-functor A B u
  :=
    \ P is-covariant-P →
    is-equiv-restrict-sections-from-constant-equivalences funext A B u P (comma-over A B u)
      ( \ b → weakly-contractible b (P b) (is-discrete-is-covariant B P is-covariant-P b))
      ( \ a → (a , id-hom B (u a)))
      ( \ ρ b (a , s) → covariant-transport B (u a) b s P is-covariant-P (ρ a))
      ( \ ρ a → id-arr-covariant-transport B (u a) P is-covariant-P (ρ a))
      ( \ σ b (a , s) →
        covariant-uniqueness-curried B (u a) b s P is-covariant-P (σ (u a)) (σ b)
          ( \ t → σ (s t)))

#def is-discrete-fiber-is-contravariant
  ( A : U)
  ( P : A → U)
  ( is-contravariant-P : is-contravariant A P)
  ( a : A)
  : is-discrete (P a)
  :=
    \ x y →
    is-equiv-fiberwise-is-equiv-total (P a)
      ( \ z → z = y)
      ( \ z → hom (P a) z y)
      ( \ z → hom-eq (P a) z y)
      ( is-equiv-are-contr
        ( Σ (z : P a) , z = y)
        ( Σ (z : P a) , hom (P a) z y)
        ( is-contr-endpoint-based-paths (P a) y)
        ( is-contravariant-P a a (id-hom A a) y)
        ( total-map (P a) (\ z → z = y) (\ z → hom (P a) z y)
          ( \ z → hom-eq (P a) z y)))
      ( x)

#def is-final-functor-weakly-contractible-comma-under
  ( funext : FunExt)
  ( A B : U)
  ( u : A → B)
  ( weakly-contractible : (b : B) → is-weakly-contractible (comma-under A B u b))
  : is-final-functor A B u
  :=
    \ P is-contravariant-P →
    is-equiv-restrict-sections-from-constant-equivalences funext A B u P (comma-under A B u)
      ( \ b → weakly-contractible b (P b) (is-discrete-fiber-is-contravariant B P is-contravariant-P b))
      ( \ a → (a , id-hom B (u a)))
      ( \ ρ b (a , s) → contravariant-transport B b (u a) s P is-contravariant-P (ρ a))
      ( \ ρ a → id-arr-contravariant-transport B (u a) P is-contravariant-P (ρ a))
      ( \ σ b (a , s) →
        contravariant-uniqueness-curried B b (u a) s P is-contravariant-P (σ (u a)) (σ b)
          ( \ t → σ (s t)))
```


## The groupoid-completion condition

A map from \(K\) to a discrete type \(L\) is a discrete reflection if
precomposition induces an equivalence on maps to every discrete type.
Weak contractibility of \(K\) is then equivalent to contractibility of
\(L\). The reflection is an input to this comparison.

```rzk
#def is-discrete-reflection
  ( K L : U)
  ( reflect : K → L)
  : U
  :=
    product (is-discrete L)
      ((S : U) → is-discrete S →
        is-equiv (L → S) (K → S) (\ f k → f (reflect k)))

#def is-equiv-constant-is-contr-domain
  ( funext : FunExt)
  ( L S : U)
  ( is-contr-L : is-contr L)
  : is-equiv S (L → S) (constant L S)
  :=
    let center : L := center-contraction L is-contr-L in
    is-equiv-has-inverse S (L → S) (constant L S)
      ( \ f → f center
      , ( \ _ → refl
        , \ f → eq-htpy funext L (\ _ → S) (constant L S (f center)) f
          (\ x → ap L S center x f (homotopy-contraction L is-contr-L x))))

#def is-contr-is-equiv-constant-into-self
  ( L : U)
  ( constant-is-equiv : is-weakly-contractible-for L L)
  : is-contr L
  :=
    let center : L := section-is-equiv L (L → L) (constant L L)
      constant-is-equiv (identity L) in
    let contract : constant L L center = identity L :=
      second (second constant-is-equiv) (identity L) in
    (center , \ x → ap (L → L) L (constant L L center) (identity L) (\ f → f x) contract)

#def is-contr-discrete-reflection-is-weakly-contractible
  ( K L : U)
  ( reflect : K → L)
  ( is-reflection : is-discrete-reflection K L reflect)
  ( weakly-contractible : is-weakly-contractible K)
  : is-contr L
  :=
    is-contr-is-equiv-constant-into-self L
      ( is-equiv-right-factor L (L → L) (K → L)
        (constant L L) (\ f k → f (reflect k))
        (second is-reflection L (first is-reflection))
        (weakly-contractible L (first is-reflection)))

#def is-weakly-contractible-is-contr-discrete-reflection
  ( funext : FunExt)
  ( K L : U)
  ( reflect : K → L)
  ( is-reflection : is-discrete-reflection K L reflect)
  ( is-contr-L : is-contr L)
  : is-weakly-contractible K
  :=
    \ S is-discrete-S →
    is-equiv-comp S (L → S) (K → S)
      ( constant L S) (is-equiv-constant-is-contr-domain funext L S is-contr-L)
      ( \ f k → f (reflect k)) (second is-reflection S is-discrete-S)
```


## Restriction of cones and cocones

Apply initiality to the covariant family \(b\mapsto\operatorname{hom}_C(c,Fb)\).
The resulting equivalence on sections is the restriction of the cone with
fixed apex \(c\). Summing over the apex gives the equivalence of cone types.
The cocone argument uses the contravariant family
\(b\mapsto\operatorname{hom}_C(Fb,c)\).

```rzk
#def equiv-restrict-cone-at-is-initial
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( initial-u : is-initial-functor A B u)
  ( c : C)
  : Equiv (family-cone B C F c) (family-cone A C (\ a → F (u a)) c)
  :=
    let P : B → U := \ b → hom C c (F b) in
    let branches : U := (a : A) → P (u a) in
    let target : U := family-cone A C (\ a → F (u a)) c in
    equiv-triple-comp
      (family-cone B C F c) ((b : B) → P b) branches target
      (equiv-components-nat-trans B (\ _ → C) (constant B C c) F)
      ( restrict-sections A B u P
      , initial-u P
        (is-covariant-substitution-is-covariant C B (hom C c)
          (is-covariant-representable-is-segal C is-segal-C c) F))
      (inv-equiv target branches
        (equiv-components-nat-trans A (\ _ → C) (constant A C c) (\ a → F (u a))))

#def equiv-restrict-cones-is-initial
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( initial-u : is-initial-functor A B u)
  : Equiv (cone B C F) (cone A C (\ a → F (u a)))
  :=
    total-equiv-family-of-equiv C
      (family-cone B C F)
      (family-cone A C (\ a → F (u a)))
      (equiv-restrict-cone-at-is-initial A B C is-segal-C u F initial-u)

#def equiv-restrict-cocone-at-is-final
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( final-u : is-final-functor A B u)
  ( c : C)
  : Equiv (family-cocone B C F c) (family-cocone A C (\ a → F (u a)) c)
  :=
    let P : B → U := \ b → hom C (F b) c in
    let branches : U := (a : A) → P (u a) in
    let target : U := family-cocone A C (\ a → F (u a)) c in
    equiv-triple-comp
      (family-cocone B C F c) ((b : B) → P b) branches target
      (equiv-components-nat-trans B (\ _ → C) F (constant B C c))
      ( restrict-sections A B u P
      , final-u P
        (is-contravariant-substitution-is-contravariant C B (\ x → hom C x c)
          (is-contravariant-representable-is-segal C is-segal-C c) F))
      (inv-equiv target branches
        (equiv-components-nat-trans A (\ _ → C) (\ a → F (u a)) (constant A C c)))

#def equiv-restrict-cocones-is-final
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( final-u : is-final-functor A B u)
  : Equiv (cocone B C F) (cocone A C (\ a → F (u a)))
  :=
    total-equiv-family-of-equiv C
      (family-cocone B C F)
      (family-cocone A C (\ a → F (u a)))
      (equiv-restrict-cocone-at-is-final A B C is-segal-C u F final-u)

#def is-final-iff-equiv-image-is-final
  ( extext : ExtExt)
  ( X Y : U)
  ( e : Equiv X Y)
  ( x : X)
  : iff (is-final X x) (is-final Y (first e x))
  :=
    ( is-final-equiv-is-final extext X Y e x
    , \ final-image →
      transport X (is-final X)
        (first (inv-equiv X Y e) (first e x)) x (inv-equiv-cancel X Y e x)
        (is-final-equiv-is-final extext Y X (inv-equiv X Y e) (first e x) final-image))

#def is-initial-iff-equiv-image-is-initial
  ( extext : ExtExt)
  ( X Y : U)
  ( e : Equiv X Y)
  ( x : X)
  : iff (is-initial X x) (is-initial Y (first e x))
  :=
    ( is-inital-equiv-is-initial extext X Y e x
    , \ initial-image →
      transport X (is-initial X)
        (first (inv-equiv X Y e) (first e x)) x (inv-equiv-cancel X Y e x)
        (is-inital-equiv-is-initial extext Y X (inv-equiv X Y e) (first e x) initial-image))

#def is-limit-iff-restrict-cone-is-limit-is-initial
  ( extext : ExtExt)
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( initial-u : is-initial-functor A B u)
  ( c : cone B C F)
  : iff (is-final (cone B C F) c)
      (is-final (cone A C (\ a → F (u a)))
        (first c , \ t a → second c t (u a)))
  :=
    is-final-iff-equiv-image-is-final extext
      (cone B C F) (cone A C (\ a → F (u a)))
      (equiv-restrict-cones-is-initial A B C is-segal-C u F initial-u) c

#def is-colimit-iff-restrict-cocone-is-colimit-is-final
  ( extext : ExtExt)
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( final-u : is-final-functor A B u)
  ( c : cocone B C F)
  : iff (is-initial (cocone B C F) c)
      (is-initial (cocone A C (\ a → F (u a)))
        (first c , \ t a → second c t (u a)))
  :=
    is-initial-iff-equiv-image-is-initial extext
      (cocone B C F) (cocone A C (\ a → F (u a)))
      (equiv-restrict-cocones-is-final A B C is-segal-C u F final-u) c
```


## Maps into a discrete type

Mapping the fibers of a contravariant family into a fixed discrete type
gives a covariant family. Along a base arrow, the meet connection
restricts the arrow to the part from its source to the chosen parameter.
Contravariant transport along that part defines an inverse to evaluation
at the source. A lift along that same part gives an arrow in the
discrete target, hence a path.

```rzk
#def is-contr-endpoint-extension-is-equiv-eval
  ( endpoint : Δ¹)
  ( P : Δ¹ → U)
  ( is-equiv-eval : is-equiv ((t : Δ¹) → P t) (P endpoint) (\ f → f endpoint))
  ( value : P endpoint)
  : is-contr ((t : Δ¹) → P t [t ≡ endpoint ↦ value])
  :=
    let Ext : P endpoint → U := \ v → (t : Δ¹) → P t [t ≡ endpoint ↦ v] in
    let extensions : U := Σ (v : P endpoint) , Ext v in
    let sections : U := (t : Δ¹) → P t in
    let forget : extensions → sections := \ (_, f) t → f t in
    contractible-fibers-is-equiv-projection (P endpoint) Ext
      ( is-equiv-comp extensions sections (P endpoint)
        ( forget)
        ( ( (\ f → (f endpoint , \ t → f t)) , \ _ → refl)
        , ( (\ f → (f endpoint , \ t → f t)) , \ _ → refl))
        ( \ f → f endpoint) is-equiv-eval)
      ( value)

#def path-from-arrow-in-discrete
  ( S : U)
  ( is-discrete-S : is-discrete S)
  ( x y : S)
  ( h : hom S x y)
  : x = y
  :=
    section-is-equiv (x = y) (hom S x y) (hom-eq S x y)
      (is-discrete-S x y) h

#def is-equiv-eval0-maps-from-contravariant-into-discrete
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( is-discrete-S : is-discrete S)
  ( Q : B → U)
  ( is-contravariant-Q : is-contravariant B Q)
  ( x y : B)
  ( f : hom B x y)
  : is-equiv ((t : Δ¹) → Q (f t) → S) (Q x → S) (\ h → h 0₂)
  :=
    let prefix : (t : Δ¹) → hom B x (f t) :=
      \ t s → meet-square-arrow B f (t , s) in
    let extend : (Q x → S) → (t : Δ¹) → Q (f t) → S :=
      \ g t q → g (contravariant-transport B x (f t) (prefix t) Q is-contravariant-Q q) in
    is-equiv-has-inverse ((t : Δ¹) → Q (f t) → S) (Q x → S) (\ h → h 0₂)
      ( extend
      , ( \ h →
          naiveextext-extext extext 2 Δ¹ (\ _ → ⊥)
            ( \ t → Q (f t) → S) (\ _ → recBOT)
            ( extend (h 0₂)) h
            ( \ t → eq-htpy funext (Q (f t)) (\ _ → S) (extend (h 0₂) t) (h t)
              ( \ q → path-from-arrow-in-discrete S is-discrete-S
                ( extend (h 0₂) t q) (h t q)
                ( \ s → recOR
                  ( s ≤ t ↦ h s (contravariant-lift B x (f t) (prefix t) Q is-contravariant-Q q s)
                  , t ≤ s ↦ h t (contravariant-lift B x (f t) (prefix t) Q is-contravariant-Q q s)))))
        , \ g → eq-htpy funext (Q x) (\ _ → S) (extend g 0₂) g
          ( \ q → ap (Q x) S
            ( contravariant-transport B x x (id-hom B x) Q is-contravariant-Q q)
            ( q) g (id-arr-contravariant-transport B x Q is-contravariant-Q q))))

#def is-covariant-maps-from-contravariant-into-discrete
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( is-discrete-S : is-discrete S)
  ( Q : B → U)
  ( is-contravariant-Q : is-contravariant B Q)
  : is-covariant B (\ b → Q b → S)
  :=
    is-covariant-has-unique-fixed-domain-lifts B (\ b → Q b → S)
      ( \ x y f →
        is-contr-endpoint-extension-is-equiv-eval 0₂ (\ t → Q (f t) → S)
          ( is-equiv-eval0-maps-from-contravariant-into-discrete
            funext extext B S is-discrete-S Q is-contravariant-Q x y f))
```


The dual construction uses the join connection and evaluation at the
target of the base arrow.

```rzk
#def is-equiv-eval1-maps-from-covariant-into-discrete
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( is-discrete-S : is-discrete S)
  ( Q : B → U)
  ( is-covariant-Q : is-covariant B Q)
  ( x y : B)
  ( f : hom B x y)
  : is-equiv ((t : Δ¹) → Q (f t) → S) (Q y → S) (\ h → h 1₂)
  :=
    let suffix : (t : Δ¹) → hom B (f t) y :=
      \ t s → join-square-arrow B f (t , s) in
    let extend : (Q y → S) → (t : Δ¹) → Q (f t) → S :=
      \ g t q → g (covariant-transport B (f t) y (suffix t) Q is-covariant-Q q) in
    is-equiv-has-inverse ((t : Δ¹) → Q (f t) → S) (Q y → S) (\ h → h 1₂)
      ( extend
      , ( \ h →
          naiveextext-extext extext 2 Δ¹ (\ _ → ⊥)
            ( \ t → Q (f t) → S) (\ _ → recBOT)
            ( extend (h 1₂)) h
            ( \ t → eq-htpy funext (Q (f t)) (\ _ → S) (extend (h 1₂) t) (h t)
              ( \ q → rev S (h t q) (extend (h 1₂) t q)
                ( path-from-arrow-in-discrete S is-discrete-S
                  ( h t q) (extend (h 1₂) t q)
                  ( \ s → recOR
                    ( s ≤ t ↦ h t (covariant-lift B (f t) y (suffix t) Q is-covariant-Q q s)
                    , t ≤ s ↦ h s (covariant-lift B (f t) y (suffix t) Q is-covariant-Q q s))))))
        , \ g → eq-htpy funext (Q y) (\ _ → S) (extend g 1₂) g
          ( \ q → ap (Q y) S
            ( covariant-transport B y y (id-hom B y) Q is-covariant-Q q)
            ( q) g (id-arr-covariant-transport B y Q is-covariant-Q q))))

#def is-contravariant-maps-from-covariant-into-discrete
  ( funext : FunExt)
  ( extext : ExtExt)
  ( B S : U)
  ( is-discrete-S : is-discrete S)
  ( Q : B → U)
  ( is-covariant-Q : is-covariant B Q)
  : is-contravariant B (\ b → Q b → S)
  :=
    is-contravariant-has-unique-fixed-codomain-lifts B (\ b → Q b → S)
      ( \ x y f →
        is-contr-endpoint-extension-is-equiv-eval 1₂ (\ t → Q (f t) → S)
          ( is-equiv-eval1-maps-from-covariant-into-discrete
            funext extext B S is-discrete-S Q is-covariant-Q x y f))

#def is-covariant-constant-is-discrete
  ( B S : U)
  ( is-discrete-S : is-discrete S)
  : is-covariant B (\ _ → S)
  :=
    is-covariant-has-unique-fixed-domain-lifts B (\ _ → S)
      ( \ x y f v → has-unique-extensions-is-local-type
        2 Δ¹ (\ t → t ≡ 0₂) S
        ( is-left-local-is-Δ¹-local S (is-Δ¹-local-is-discrete S is-discrete-S))
        ( \ _ → v))

#def is-contravariant-constant-is-discrete
  ( B S : U)
  ( is-discrete-S : is-discrete S)
  : is-contravariant B (\ _ → S)
  :=
    is-contravariant-has-unique-fixed-codomain-lifts B (\ _ → S)
      ( \ x y f v → has-unique-extensions-is-local-type
        2 Δ¹ (\ t → t ≡ 1₂) S
        ( is-right-local-is-Δ¹-local S (is-Δ¹-local-is-discrete S is-discrete-S))
        ( \ _ → v))
```

## The converse and the two forms of Theorem A

For an initial functor, apply section restriction to the covariant
family \(x\mapsto(\operatorname{hom}_B(x,b)\to S)\), where \(S\) is
discrete. Evaluation at the identity of \(b\) is an equivalence by
contravariant Yoneda. After restricting and uncurrying, the map from
\(S\) is the constant map into the function type out of \((u\downarrow b)\).
The final version uses covariant Yoneda and \((b\downarrow u)\).

```rzk
#def is-weakly-contractible-total-of-equiv-restriction-and-evaluation
  ( A B S : U)
  ( u : A → B)
  ( Q : B → U)
  ( b : B)
  ( q : Q b)
  ( evaluation-is-equiv : is-equiv ((x : B) → Q x → S) S (\ f → f b q))
  ( restriction-is-equiv : is-equiv ((x : B) → Q x → S) ((a : A) → Q (u a) → S)
    (restrict-sections A B u (\ x → Q x → S)))
  : is-weakly-contractible-for (Σ (a : A) , Q (u a)) S
  :=
    let sections : U := (x : B) → Q x → S in
    let restricted : U := (a : A) → Q (u a) → S in
    let maps : U := (Σ (a : A) , Q (u a)) → S in
    second
      ( equiv-triple-comp S sections restricted maps
        ( ( \ v _ _ → v)
        , is-equiv-right-factor S sections S (\ v _ _ → v) (\ f → f b q)
          evaluation-is-equiv (is-equiv-identity S))
        ( restrict-sections A B u (\ x → Q x → S) , restriction-is-equiv)
        ( inv-equiv maps restricted (equiv-dependent-curry A (\ a → Q (u a)) (\ _ _ → S))))

#def is-weakly-contractible-comma-over-is-initial-functor
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( is-segal-B : is-segal B)
  ( u : A → B)
  ( initial-u : is-initial-functor A B u)
  ( b : B)
  : is-weakly-contractible (comma-over A B u b)
  :=
    \ S is-discrete-S →
    is-weakly-contractible-total-of-equiv-restriction-and-evaluation
      A B S u (\ x → hom B x b) b (id-hom B b)
      ( contra-yoneda-lemma funext B is-segal-B b (\ _ → S)
        (is-contravariant-constant-is-discrete B S is-discrete-S))
      ( initial-u (\ x → hom B x b → S)
        ( is-covariant-maps-from-contravariant-into-discrete
          funext extext B S is-discrete-S (\ x → hom B x b)
          ( is-contravariant-representable-is-segal B is-segal-B b)))

#def is-weakly-contractible-comma-under-is-final-functor
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( is-segal-B : is-segal B)
  ( u : A → B)
  ( final-u : is-final-functor A B u)
  ( b : B)
  : is-weakly-contractible (comma-under A B u b)
  :=
    \ S is-discrete-S →
    is-weakly-contractible-total-of-equiv-restriction-and-evaluation
      A B S u (hom B b) b (id-hom B b)
      ( yoneda-lemma funext B is-segal-B b (\ _ → S)
        (is-covariant-constant-is-discrete B S is-discrete-S))
      ( final-u (\ x → hom B b x → S)
        ( is-contravariant-maps-from-covariant-into-discrete
          funext extext B S is-discrete-S (hom B b)
          ( is-covariant-representable-is-segal B is-segal-B b)))

#def quillen-theorem-A-initial
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( is-segal-B : is-segal B)
  ( u : A → B)
  : iff (is-initial-functor A B u) ((b : B) → is-weakly-contractible (comma-over A B u b))
  :=
    ( \ initial-u b S is-discrete-S →
      is-weakly-contractible-comma-over-is-initial-functor funext extext A B is-segal-B u
        initial-u b S is-discrete-S
    , \ weakly-contractible P is-covariant-P →
      is-initial-functor-weakly-contractible-comma-over funext A B u
        weakly-contractible P is-covariant-P)

#def quillen-theorem-A-final
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A B : U)
  ( is-segal-B : is-segal B)
  ( u : A → B)
  : iff (is-final-functor A B u) ((b : B) → is-weakly-contractible (comma-under A B u b))
  :=
    ( \ final-u b S is-discrete-S →
      is-weakly-contractible-comma-under-is-final-functor funext extext A B is-segal-B u
        final-u b S is-discrete-S
    , \ weakly-contractible P is-contravariant-P →
      is-final-functor-weakly-contractible-comma-under funext A B u
        weakly-contractible P is-contravariant-P)
```


## Limits and colimits along the two classes of functors

The equivalences of cone types transport both existence and universality.
In the forward direction the cone has the same apex, and each of its
legs is the restriction of the original leg. In the reverse direction
the inverse equivalence gives back a cone with the same apex.

```rzk
#def limit-restriction-is-initial
  ( extext : ExtExt)
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( initial-u : is-initial-functor A B u)
  ( lim-F : limit B C F)
  : limit A C (\ a → F (u a))
  :=
    let c : cone B C F := first lim-F in
    ( (first c , \ t a → second c t (u a))
    , first (is-limit-iff-restrict-cone-is-limit-is-initial
        extext A B C is-segal-C u F initial-u c) (second lim-F))

#def limit-from-restriction-is-initial
  ( extext : ExtExt)
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( initial-u : is-initial-functor A B u)
  ( lim-restriction : limit A C (\ a → F (u a)))
  : limit B C F
  :=
    let restricted : U := cone A C (\ a → F (u a)) in
    let extend : Equiv restricted (cone B C F) :=
      inv-equiv (cone B C F) restricted
        (equiv-restrict-cones-is-initial A B C is-segal-C u F initial-u) in
    ( first extend (first lim-restriction)
    , is-final-equiv-is-final extext restricted (cone B C F)
      extend (first lim-restriction) (second lim-restriction))

#def colimit-restriction-is-final
  ( extext : ExtExt)
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( final-u : is-final-functor A B u)
  ( colim-F : colimit B C F)
  : colimit A C (\ a → F (u a))
  :=
    let c : cocone B C F := first colim-F in
    ( (first c , \ t a → second c t (u a))
    , first (is-colimit-iff-restrict-cocone-is-colimit-is-final
        extext A B C is-segal-C u F final-u c) (second colim-F))

#def colimit-from-restriction-is-final
  ( extext : ExtExt)
  ( A B C : U)
  ( is-segal-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( final-u : is-final-functor A B u)
  ( colim-restriction : colimit A C (\ a → F (u a)))
  : colimit B C F
  :=
    let restricted : U := cocone A C (\ a → F (u a)) in
    let extend : Equiv restricted (cocone B C F) :=
      inv-equiv (cocone B C F) restricted
        (equiv-restrict-cocones-is-final A B C is-segal-C u F final-u) in
    ( first extend (first colim-restriction)
    , is-inital-equiv-is-initial extext restricted (cocone B C F)
      extend (first colim-restriction) (second colim-restriction))

#def cone-of-extended-limit-restricts-to-original
  ( extext : ExtExt)
  ( A B C : U)
  ( seg-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( initial-u : is-initial-functor A B u)
  ( given : limit A C (\ a → F (u a)))
  : (\ t a → second (first (limit-from-restriction-is-initial extext A B C seg-C u F initial-u given)) t (u a))
    =_{family-cone A C (\ a → F (u a)) (first (first given))} second (first given)
  :=
    let c : C := first (first given) in
    inv-equiv-cancel'
      (family-cone B C F c) (family-cone A C (\ a → F (u a)) c)
      (equiv-restrict-cone-at-is-initial A B C seg-C u F initial-u c) (second (first given))

#def cocone-of-extended-colimit-restricts-to-original
  ( extext : ExtExt)
  ( A B C : U)
  ( seg-C : is-segal C)
  ( u : A → B)
  ( F : B → C)
  ( final-u : is-final-functor A B u)
  ( given : colimit A C (\ a → F (u a)))
  : (\ t a → second (first (colimit-from-restriction-is-final extext A B C seg-C u F final-u given)) t (u a))
    =_{family-cocone A C (\ a → F (u a)) (first (first given))} second (first given)
  :=
    let c : C := first (first given) in
    inv-equiv-cancel'
      (family-cocone B C F c) (family-cocone A C (\ a → F (u a)) c)
      (equiv-restrict-cocone-at-is-final A B C seg-C u F final-u c) (second (first given))
```

## Direction checks

The inclusion of an initial object from the terminal type is initial.
The inclusion of a final object is final. Their relevant comma types
are equivalent to the corresponding hom types.

```rzk
#def is-initial-functor-point-is-initial
  ( funext : FunExt)
  ( B : U)
  ( b0 : B)
  ( is-initial-b0 : is-initial B b0)
  : is-initial-functor Unit B (constant Unit B b0)
  :=
    is-initial-functor-weakly-contractible-comma-over funext Unit B (constant Unit B b0)
      ( \ b S _ →
        is-equiv-constant-is-contr-domain funext (comma-over Unit B (constant Unit B b0) b) S
          ( is-contr-equiv-is-contr'
            ( comma-over Unit B (constant Unit B b0) b) (hom B b0 b)
            ( equiv-center-fiber-total-type-is-contr-base Unit is-contr-Unit (\ _ → hom B b0 b))
            ( is-initial-b0 b)))

#def is-final-functor-point-is-final
  ( funext : FunExt)
  ( B : U)
  ( b1 : B)
  ( is-final-b1 : is-final B b1)
  : is-final-functor Unit B (constant Unit B b1)
  :=
    is-final-functor-weakly-contractible-comma-under funext Unit B (constant Unit B b1)
      ( \ b S _ →
        is-equiv-constant-is-contr-domain funext (comma-under Unit B (constant Unit B b1) b) S
          ( is-contr-equiv-is-contr'
            ( comma-under Unit B (constant Unit B b1) b) (hom B b b1)
            ( equiv-center-fiber-total-type-is-contr-base Unit is-contr-Unit (\ _ → hom B b b1))
            ( is-final-b1 b)))
```
