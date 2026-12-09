# Moving cone factors across a tetrahedron

For a fixed dependent tetrahedron in the base, fix the boundary arrows
and one face. To describe factorizations by the other faces, one may
restrict an edge and its triangle to prescribed data. The maps
`edge-left`, `edge-right`, and `bridge-triangle` forget those
restrictions. This accommodates constant diagram arrows coming from a
single vertex arrow, including triangles required to come from a
triangle at the vertex.

The two descriptions have equivalent contractibility when the bridge
data have contractible choices over each of the two edges. Filling
either inner horn gives a retract that keeps the desired edge and
triangle exactly.

```rzk
#lang rzk-1

#section dependent-source-triangle-pasting

#variable B : U
#variable P : B → U
#variable base : Δ³ → B
#variable extext : ExtExt
#variable inner-P : is-inner-family B P

#def source-vertex-0 : B := base ((0₂ , 0₂) , 0₂)
#def source-vertex-1 : B := base ((1₂ , 0₂) , 0₂)
#def source-vertex-2 : B := base ((1₂ , 1₂) , 0₂)
#def source-vertex-3 : B := base ((1₂ , 1₂) , 1₂)

#def source-edge-01 : hom B source-vertex-0 source-vertex-1 := \ t → base ((t , 0₂) , 0₂)
#def source-edge-02 : hom B source-vertex-0 source-vertex-2 := \ t → base ((t , t) , 0₂)
#def source-edge-03 : hom B source-vertex-0 source-vertex-3 := \ t → base ((t , t) , t)
#def source-edge-12 : hom B source-vertex-1 source-vertex-2 := \ t → base ((1₂ , t) , 0₂)
#def source-edge-13 : hom B source-vertex-1 source-vertex-3 := \ t → base ((1₂ , t) , t)
#def source-edge-23 : hom B source-vertex-2 source-vertex-3 := \ t → base ((1₂ , 1₂) , t)

#def source-base-face-123 : hom2 B source-vertex-1 source-vertex-2 source-vertex-3 source-edge-12 source-edge-23 source-edge-13
  := \ (t , s) → base ((1₂ , t) , s)
#def source-base-face-012 : hom2 B source-vertex-0 source-vertex-1 source-vertex-2 source-edge-01 source-edge-12 source-edge-02
  := \ (t , s) → base ((t , s) , 0₂)
#def source-base-face-013 : hom2 B source-vertex-0 source-vertex-1 source-vertex-3 source-edge-01 source-edge-13 source-edge-03
  := \ (t , s) → base ((t , s) , s)
#def source-base-face-023 : hom2 B source-vertex-0 source-vertex-2 source-vertex-3 source-edge-02 source-edge-23 source-edge-03
  := \ (t , s) → base ((t , t) , s)

#variable x0 : P source-vertex-0
#variable x1 : P source-vertex-1
#variable x2 : P source-vertex-2
#variable x3 : P source-vertex-3
#variable lift-03 : dhom B source-vertex-0 source-vertex-3 source-edge-03 P x0 x3
#variable lift-12 : dhom B source-vertex-1 source-vertex-2 source-edge-12 P x1 x2
#variable lift-13 : dhom B source-vertex-1 source-vertex-3 source-edge-13 P x1 x3
#variable lift-23 : dhom B source-vertex-2 source-vertex-3 source-edge-23 P x2 x3
#variable fixed-face : dhom2 B source-vertex-1 source-vertex-2 source-vertex-3
      source-edge-12 source-edge-23 source-edge-13 source-base-face-123 P x1 x2 x3 lift-12 lift-23 lift-13
#variables L R : U
#variable edge-left : L → dhom B source-vertex-0 source-vertex-1 source-edge-01 P x0 x1
#variable edge-right : R → dhom B source-vertex-0 source-vertex-2 source-edge-02 P x0 x2
#variable bridge-data : L → R → U
#variable bridge-triangle : (l : L) → (r : R) → bridge-data l r →
  dhom2 B source-vertex-0 source-vertex-1 source-vertex-2
      source-edge-01 source-edge-12 source-edge-02 source-base-face-012 P x0 x1 x2 (edge-left l) lift-12 (edge-right r)

#def source-left-face-type
  uses (B P base x0 x1 x3 lift-03 lift-13 L edge-left)
  ( l : L)
  : U
  := dhom2 B source-vertex-0 source-vertex-1 source-vertex-3
      source-edge-01 source-edge-13 source-edge-03 source-base-face-013 P x0 x1 x3 (edge-left l) lift-13 lift-03

#def source-right-face-type
  uses (B P base x0 x2 x3 lift-03 lift-23 R edge-right)
  ( r : R)
  : U
  := dhom2 B source-vertex-0 source-vertex-2 source-vertex-3
      source-edge-02 source-edge-23 source-edge-03 source-base-face-023 P x0 x2 x3 (edge-right r) lift-23 lift-03

#def source-left-factorization
  uses (B P base x0 x1 x3 lift-03 lift-13 L edge-left)
  : U := Σ (l : L) , source-left-face-type l

#def source-right-factorization
  uses (B P base x0 x2 x3 lift-03 lift-23 R edge-right)
  : U := Σ (r : R) , source-right-face-type r

#def source-pasting-left-horn
  uses (B P base x0 x1 x2 x3 lift-03 lift-12 lift-13 lift-23 fixed-face L R edge-left edge-right bridge-data bridge-triangle)
  ( l : L)
  ( r : R)
  ( k : bridge-data l r)
  ( T : source-left-face-type l)
  : (p : Λ³₁) → P (base p)
  := \ ((t , s) , h) → recOR (h ≡ 0₂ ↦ bridge-triangle l r k (t , s), s ≡ h ↦ T (t , s), t ≡ 1₂ ↦ fixed-face (s , h))

#def source-pasting-right-horn
  uses (B P base x0 x1 x2 x3 lift-03 lift-12 lift-13 lift-23 fixed-face L R edge-left edge-right bridge-data bridge-triangle)
  ( l : L)
  ( r : R)
  ( k : bridge-data l r)
  ( T : source-right-face-type r)
  : (p : Λ³₂) → P (base p)
  := \ ((t , s) , h) → recOR (h ≡ 0₂ ↦ bridge-triangle l r k (t , s), t ≡ s ↦ T (t , h), t ≡ 1₂ ↦ fixed-face (s , h))

#def is-contr-source-pasting-from-left
  uses (B P base x0 x1 x2 x3 lift-03 lift-12 lift-13 lift-23 fixed-face L R edge-left edge-right extext inner-P bridge-data bridge-triangle)
  ( over-left : (l : L) → is-contr (Σ (r : R) , bridge-data l r))
  ( over-right : (r : R) → is-contr (Σ (l : L) , bridge-data l r))
  ( source-contr : is-contr source-left-factorization)
  : is-contr source-right-factorization
  :=
    let completions : source-left-factorization → U := \ (l , T) →
      Σ ((r , k) : Σ (r : R) , bridge-data l r) ,
        (p : Δ³) → P (base p)[Λ³₁ p ↦ source-pasting-left-horn l r k T p] in
    let all : U := Σ (a : source-left-factorization) , completions a in
    let forget : all → source-right-factorization :=
      \ (_ , ((r , _) , full)) → (r , \ (t , s) → full ((t , t) , s)) in
    let extend : source-right-factorization → all := \ (r , other-face) →
      let (l , k) := first (over-right r) in
      let full : (p : Δ³) → P (base p)[Λ³₂ p ↦ source-pasting-right-horn l r k other-face p] :=
        first (is-contr-fill-dependent-second-inner-horn extext B P inner-P base
          (source-pasting-right-horn l r k other-face)) in
      ( (l , \ (t , s) → full ((t , s) , s))
      , ((r , k) , \ p → full p)) in
    is-contr-is-retract-of-is-contr source-right-factorization all (extend , (forget , \ _ → refl))
      (is-contr-sum-of-contractible-fibers source-left-factorization completions source-contr
        (\ (l , T) →
          is-contr-sum-of-contractible-fibers (Σ (r : R) , bridge-data l r)
            (\ (r , k) → (p : Δ³) → P (base p)[Λ³₁ p ↦ source-pasting-left-horn l r k T p])
            (over-left l)
            (\ (r , k) → is-contr-fill-dependent-first-inner-horn extext B P inner-P base
              (source-pasting-left-horn l r k T))))

#def is-contr-source-pasting-from-right
  uses (B P base x0 x1 x2 x3 lift-03 lift-12 lift-13 lift-23 fixed-face L R edge-left edge-right extext inner-P bridge-data bridge-triangle)
  ( over-left : (l : L) → is-contr (Σ (r : R) , bridge-data l r))
  ( over-right : (r : R) → is-contr (Σ (l : L) , bridge-data l r))
  ( source-contr : is-contr source-right-factorization)
  : is-contr source-left-factorization
  :=
    let completions : source-right-factorization → U := \ (r , T) →
      Σ ((l , k) : Σ (l : L) , bridge-data l r) ,
        (p : Δ³) → P (base p)[Λ³₂ p ↦ source-pasting-right-horn l r k T p] in
    let all : U := Σ (a : source-right-factorization) , completions a in
    let forget : all → source-left-factorization :=
      \ (_ , ((l , _) , full)) → (l , \ (t , s) → full ((t , s) , s)) in
    let extend : source-left-factorization → all := \ (l , other-face) →
      let (r , k) := first (over-left l) in
      let full : (p : Δ³) → P (base p)[Λ³₁ p ↦ source-pasting-left-horn l r k other-face p] :=
        first (is-contr-fill-dependent-first-inner-horn extext B P inner-P base
          (source-pasting-left-horn l r k other-face)) in
      ( (r , \ (t , s) → full ((t , t) , s))
      , ((l , k) , \ p → full p)) in
    is-contr-is-retract-of-is-contr source-left-factorization all (extend , (forget , \ _ → refl))
      (is-contr-sum-of-contractible-fibers source-right-factorization completions source-contr
        (\ (r , T) →
          is-contr-sum-of-contractible-fibers (Σ (l : L) , bridge-data l r)
            (\ (l , k) → (p : Δ³) → P (base p)[Λ³₂ p ↦ source-pasting-right-horn l r k T p])
            (over-right r)
            (\ (l , k) → is-contr-fill-dependent-second-inner-horn extext B P inner-P base
              (source-pasting-right-horn l r k T))))

#end dependent-source-triangle-pasting

#section dependent-target-triangle-pasting

#variable B : U
#variable P : B → U
#variable base : Δ³ → B
#variable extext : ExtExt
#variable inner-P : is-inner-family B P

#def target-vertex-0 : B := base ((0₂ , 0₂) , 0₂)
#def target-vertex-1 : B := base ((1₂ , 0₂) , 0₂)
#def target-vertex-2 : B := base ((1₂ , 1₂) , 0₂)
#def target-vertex-3 : B := base ((1₂ , 1₂) , 1₂)

#def target-edge-01 : hom B target-vertex-0 target-vertex-1 := \ t → base ((t , 0₂) , 0₂)
#def target-edge-02 : hom B target-vertex-0 target-vertex-2 := \ t → base ((t , t) , 0₂)
#def target-edge-03 : hom B target-vertex-0 target-vertex-3 := \ t → base ((t , t) , t)
#def target-edge-12 : hom B target-vertex-1 target-vertex-2 := \ t → base ((1₂ , t) , 0₂)
#def target-edge-13 : hom B target-vertex-1 target-vertex-3 := \ t → base ((1₂ , t) , t)
#def target-edge-23 : hom B target-vertex-2 target-vertex-3 := \ t → base ((1₂ , 1₂) , t)

#def target-base-face-123 : hom2 B target-vertex-1 target-vertex-2 target-vertex-3 target-edge-12 target-edge-23 target-edge-13
  := \ (t , s) → base ((1₂ , t) , s)
#def target-base-face-012 : hom2 B target-vertex-0 target-vertex-1 target-vertex-2 target-edge-01 target-edge-12 target-edge-02
  := \ (t , s) → base ((t , s) , 0₂)
#def target-base-face-013 : hom2 B target-vertex-0 target-vertex-1 target-vertex-3 target-edge-01 target-edge-13 target-edge-03
  := \ (t , s) → base ((t , s) , s)
#def target-base-face-023 : hom2 B target-vertex-0 target-vertex-2 target-vertex-3 target-edge-02 target-edge-23 target-edge-03
  := \ (t , s) → base ((t , t) , s)

#variable x0 : P target-vertex-0
#variable x1 : P target-vertex-1
#variable x2 : P target-vertex-2
#variable x3 : P target-vertex-3
#variable lift-01 : dhom B target-vertex-0 target-vertex-1 target-edge-01 P x0 x1
#variable lift-02 : dhom B target-vertex-0 target-vertex-2 target-edge-02 P x0 x2
#variable lift-03 : dhom B target-vertex-0 target-vertex-3 target-edge-03 P x0 x3
#variable lift-12 : dhom B target-vertex-1 target-vertex-2 target-edge-12 P x1 x2
#variable fixed-face : dhom2 B target-vertex-0 target-vertex-1 target-vertex-2
      target-edge-01 target-edge-12 target-edge-02 target-base-face-012 P x0 x1 x2 lift-01 lift-12 lift-02
#variables L R : U
#variable edge-left : L → dhom B target-vertex-1 target-vertex-3 target-edge-13 P x1 x3
#variable edge-right : R → dhom B target-vertex-2 target-vertex-3 target-edge-23 P x2 x3
#variable bridge-data : L → R → U
#variable bridge-triangle : (l : L) → (r : R) → bridge-data l r →
  dhom2 B target-vertex-1 target-vertex-2 target-vertex-3
      target-edge-12 target-edge-23 target-edge-13 target-base-face-123 P x1 x2 x3 lift-12 (edge-right r) (edge-left l)

#def target-left-face-type
  uses (B P base x0 x1 x3 lift-01 lift-03 L edge-left)
  ( l : L)
  : U
  := dhom2 B target-vertex-0 target-vertex-1 target-vertex-3
      target-edge-01 target-edge-13 target-edge-03 target-base-face-013 P x0 x1 x3 lift-01 (edge-left l) lift-03

#def target-right-face-type
  uses (B P base x0 x2 x3 lift-02 lift-03 R edge-right)
  ( r : R)
  : U
  := dhom2 B target-vertex-0 target-vertex-2 target-vertex-3
      target-edge-02 target-edge-23 target-edge-03 target-base-face-023 P x0 x2 x3 lift-02 (edge-right r) lift-03

#def target-left-factorization
  uses (B P base x0 x1 x3 lift-01 lift-03 L edge-left)
  : U := Σ (l : L) , target-left-face-type l

#def target-right-factorization
  uses (B P base x0 x2 x3 lift-02 lift-03 R edge-right)
  : U := Σ (r : R) , target-right-face-type r

#def target-pasting-left-horn
  uses (B P base x0 x1 x2 x3 lift-01 lift-02 lift-03 lift-12 fixed-face L R edge-left edge-right bridge-data bridge-triangle)
  ( l : L)
  ( r : R)
  ( k : bridge-data l r)
  ( T : target-left-face-type l)
  : (p : Λ³₁) → P (base p)
  := \ ((t , s) , h) → recOR (h ≡ 0₂ ↦ fixed-face (t , s), s ≡ h ↦ T (t , s), t ≡ 1₂ ↦ bridge-triangle l r k (s , h))

#def target-pasting-right-horn
  uses (B P base x0 x1 x2 x3 lift-01 lift-02 lift-03 lift-12 fixed-face L R edge-left edge-right bridge-data bridge-triangle)
  ( l : L)
  ( r : R)
  ( k : bridge-data l r)
  ( T : target-right-face-type r)
  : (p : Λ³₂) → P (base p)
  := \ ((t , s) , h) → recOR (h ≡ 0₂ ↦ fixed-face (t , s), t ≡ s ↦ T (t , h), t ≡ 1₂ ↦ bridge-triangle l r k (s , h))

#def is-contr-target-pasting-from-left
  uses (B P base x0 x1 x2 x3 lift-01 lift-02 lift-03 lift-12 fixed-face L R edge-left edge-right extext inner-P bridge-data bridge-triangle)
  ( over-left : (l : L) → is-contr (Σ (r : R) , bridge-data l r))
  ( over-right : (r : R) → is-contr (Σ (l : L) , bridge-data l r))
  ( source-contr : is-contr target-left-factorization)
  : is-contr target-right-factorization
  :=
    let completions : target-left-factorization → U := \ (l , T) →
      Σ ((r , k) : Σ (r : R) , bridge-data l r) ,
        (p : Δ³) → P (base p)[Λ³₁ p ↦ target-pasting-left-horn l r k T p] in
    let all : U := Σ (a : target-left-factorization) , completions a in
    let forget : all → target-right-factorization :=
      \ (_ , ((r , _) , full)) → (r , \ (t , s) → full ((t , t) , s)) in
    let extend : target-right-factorization → all := \ (r , other-face) →
      let (l , k) := first (over-right r) in
      let full : (p : Δ³) → P (base p)[Λ³₂ p ↦ target-pasting-right-horn l r k other-face p] :=
        first (is-contr-fill-dependent-second-inner-horn extext B P inner-P base
          (target-pasting-right-horn l r k other-face)) in
      ( (l , \ (t , s) → full ((t , s) , s))
      , ((r , k) , \ p → full p)) in
    is-contr-is-retract-of-is-contr target-right-factorization all (extend , (forget , \ _ → refl))
      (is-contr-sum-of-contractible-fibers target-left-factorization completions source-contr
        (\ (l , T) →
          is-contr-sum-of-contractible-fibers (Σ (r : R) , bridge-data l r)
            (\ (r , k) → (p : Δ³) → P (base p)[Λ³₁ p ↦ target-pasting-left-horn l r k T p])
            (over-left l)
            (\ (r , k) → is-contr-fill-dependent-first-inner-horn extext B P inner-P base
              (target-pasting-left-horn l r k T))))

#def is-contr-target-pasting-from-right
  uses (B P base x0 x1 x2 x3 lift-01 lift-02 lift-03 lift-12 fixed-face L R edge-left edge-right extext inner-P bridge-data bridge-triangle)
  ( over-left : (l : L) → is-contr (Σ (r : R) , bridge-data l r))
  ( over-right : (r : R) → is-contr (Σ (l : L) , bridge-data l r))
  ( source-contr : is-contr target-right-factorization)
  : is-contr target-left-factorization
  :=
    let completions : target-right-factorization → U := \ (r , T) →
      Σ ((l , k) : Σ (l : L) , bridge-data l r) ,
        (p : Δ³) → P (base p)[Λ³₂ p ↦ target-pasting-right-horn l r k T p] in
    let all : U := Σ (a : target-right-factorization) , completions a in
    let forget : all → target-left-factorization :=
      \ (_ , ((l , _) , full)) → (l , \ (t , s) → full ((t , s) , s)) in
    let extend : target-left-factorization → all := \ (l , other-face) →
      let (r , k) := first (over-left l) in
      let full : (p : Δ³) → P (base p)[Λ³₁ p ↦ target-pasting-left-horn l r k other-face p] :=
        first (is-contr-fill-dependent-first-inner-horn extext B P inner-P base
          (target-pasting-left-horn l r k other-face)) in
      ( (r , \ (t , s) → full ((t , t) , s))
      , ((l , k) , \ p → full p)) in
    is-contr-is-retract-of-is-contr target-left-factorization all (extend , (forget , \ _ → refl))
      (is-contr-sum-of-contractible-fibers target-right-factorization completions source-contr
        (\ (r , T) →
          is-contr-sum-of-contractible-fibers (Σ (l : L) , bridge-data l r)
            (\ (l , k) → (p : Δ³) → P (base p)[Λ³₂ p ↦ target-pasting-right-horn l r k T p])
            (over-right r)
            (\ (l , k) → is-contr-fill-dependent-second-inner-horn extext B P inner-P base
              (target-pasting-right-horn l r k T))))

#end dependent-target-triangle-pasting

```
