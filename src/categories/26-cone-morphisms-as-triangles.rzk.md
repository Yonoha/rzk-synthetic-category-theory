# Triangular presentation of morphisms of cones

A morphism of cones consists of an arrow between the vertices and a
square of natural transformations. Splitting that square along its
diagonal gives the triangle expressing commutation with the cones and
a second triangle with an identity side. The choices of the diagonal
and the latter triangle are contractible. The dual statement presents
morphisms of cocones as triangles.

```rzk
#lang rzk-1

#def equiv-hom-cone-to-triangles
  ( funext : FunExt)
  ( I B : U)
  ( seg-B : is-segal B)
  ( F : I → B)
  ( x y : B)
  ( p : family-cone I B F x)
  ( q : family-cone I B F y)
  : Equiv
      (hom (cone I B F) (x , p) (y , q))
      (Σ (u : hom B x y) , hom2 (I → B) (constant I B x) (constant I B y) F (constant-nat-trans I B x y u) q p)
  :=
    let X : U := I → B in
    let seg-X : is-segal X := is-segal-function-type funext I (\ _ → B) (\ _ → seg-B) in
    let x' : X := constant I B x in
    let y' : X := constant I B y in
    let H : U := hom B x y in
    let over : H → U := \ u → dhom B x y u (family-cone I B F) p q in
    let triangles : H → U := \ u →
      hom2 X x' y' F (constant-nat-trans I B x y u) q p in
    let split : Equiv (hom (cone I B F) (x , p) (y , q)) (Σ (u : H) , over u) :=
      ( \ k → (\ t → first (k t) , \ t → second (k t))
      , ((\ (u , a) t → (u t , a t) , \ _ → refl)
        , (\ (u , a) t → (u t , a t) , \ _ → refl))) in
    equiv-comp (hom (cone I B F) (x , p) (y , q)) (Σ (u : H) , over u) (Σ (u : H) , triangles u)
      split
      (total-equiv-family-of-equiv H over triangles
        (\ u →
          let v : hom X x' y' := constant-nat-trans I B x y u in
          let diag : U := hom X x' F in
          let identity-triangle : diag → U := \ d →
            hom2 X x' F F p (id-hom X F) d in
          let actual-triangle : diag → U := \ d →
            hom2 X x' y' F v q d in
          let decorated : U := Σ (d : diag) , product (identity-triangle d) (actual-triangle d) in
          let fillers : U := Σ (d : diag) , identity-triangle d in
          let other : fillers → U := \ (d , _) → actual-triangle d in
          let filler-contr : is-contr fillers := seg-X x' F F p (id-hom X F) in
          let switch : Equiv decorated (Σ (i : fillers) , other i) :=
            (\ (d , (i , T)) → ((d , i) , T)
            , ((\ ((d , i) , T) → (d , (i , T)) , \ _ → refl)
              , (\ ((d , i) , T) → (d , (i , T)) , \ _ → refl))) in
          let square : U :=
            ((t , s) : Δ¹×Δ¹) → X
              [(t ≡ 0₂) ∧ Δ¹ s ↦ p s
              , (t ≡ 1₂) ∧ Δ¹ s ↦ q s
              , Δ¹ t ∧ (s ≡ 0₂) ↦ v t
              , Δ¹ t ∧ (s ≡ 1₂) ↦ F] in
          let uncurried : Equiv (over u) square :=
            uncurried-dhom-contra-representable X F x' y' v p q in
          let unpack : Equiv square decorated :=
            equiv-square-hom2-pushout X x' F y' F p (id-hom X F) v q in
          equiv-triple-comp (over u) square decorated (triangles u)
            uncurried unpack
            (equiv-comp decorated (Σ (i : fillers) , other i) (triangles u)
              switch
              (transport-equiv-center-fiber-total-type-is-contr-base fillers filler-contr other
                (p , comp-id-witness X x' F p)))))

#def equiv-hom-cocone-to-triangles
  ( funext : FunExt)
  ( I B : U)
  ( seg-B : is-segal B)
  ( F : I → B)
  ( x y : B)
  ( p : family-cocone I B F x)
  ( q : family-cocone I B F y)
  : Equiv
      (hom (cocone I B F) (x , p) (y , q))
      (Σ (u : hom B x y) , hom2 (I → B) F (constant I B x) (constant I B y) p (constant-nat-trans I B x y u) q)
  :=
    let X : U := I → B in
    let seg-X : is-segal X := is-segal-function-type funext I (\ _ → B) (\ _ → seg-B) in
    let x' : X := constant I B x in
    let y' : X := constant I B y in
    let H : U := hom B x y in
    let over : H → U := \ u → dhom B x y u (family-cocone I B F) p q in
    let triangles : H → U := \ u →
      hom2 X F x' y' p (constant-nat-trans I B x y u) q in
    let split : Equiv (hom (cocone I B F) (x , p) (y , q)) (Σ (u : H) , over u) :=
      ( \ k → (\ t → first (k t) , \ t → second (k t))
      , ((\ (u , a) t → (u t , a t) , \ _ → refl)
        , (\ (u , a) t → (u t , a t) , \ _ → refl))) in
    equiv-comp (hom (cocone I B F) (x , p) (y , q)) (Σ (u : H) , over u) (Σ (u : H) , triangles u)
      split
      (total-equiv-family-of-equiv H over triangles
        (\ u →
          let v : hom X x' y' := constant-nat-trans I B x y u in
          let diag : U := hom X F y' in
          let identity-triangle : diag → U := \ d →
            hom2 X F F y' (id-hom X F) q d in
          let actual-triangle : diag → U := \ d →
            hom2 X F x' y' p v d in
          let decorated : U := Σ (d : diag) , product (identity-triangle d) (actual-triangle d) in
          let fillers : U := Σ (d : diag) , identity-triangle d in
          let other : fillers → U := \ (d , _) → actual-triangle d in
          let filler-contr : is-contr fillers := seg-X F F y' (id-hom X F) q in
          let switch : Equiv decorated (Σ (i : fillers) , other i) :=
            (\ (d , (i , T)) → ((d , i) , T)
            , ((\ ((d , i) , T) → (d , (i , T)) , \ _ → refl)
              , (\ ((d , i) , T) → (d , (i , T)) , \ _ → refl))) in
          let square : U :=
            ((t , s) : Δ¹×Δ¹) → X
              [(t ≡ 0₂) ∧ Δ¹ s ↦ p s
              , (t ≡ 1₂) ∧ Δ¹ s ↦ q s
              , Δ¹ t ∧ (s ≡ 0₂) ↦ F
              , Δ¹ t ∧ (s ≡ 1₂) ↦ v t] in
          let uncurried : Equiv (over u) square :=
            uncurried-dhom-representable X F x' y' v p q in
          let unpack : Equiv square decorated :=
            let ordered : U := Σ (d : diag) , product (actual-triangle d) (identity-triangle d) in
            equiv-comp square ordered decorated
              (equiv-square-hom2-pushout X F x' F y' p v (id-hom X F) q)
              (total-equiv-family-of-equiv diag
                (\ d → product (actual-triangle d) (identity-triangle d))
                (\ d → product (identity-triangle d) (actual-triangle d))
                (\ d → sym-product (actual-triangle d) (identity-triangle d))) in
          equiv-triple-comp (over u) square decorated (triangles u)
            uncurried unpack
            (equiv-comp decorated (Σ (i : fillers) , other i) (triangles u)
              switch
              (transport-equiv-center-fiber-total-type-is-contr-base fillers filler-contr other
                (q , id-comp-witness X F y' q)))))

```
