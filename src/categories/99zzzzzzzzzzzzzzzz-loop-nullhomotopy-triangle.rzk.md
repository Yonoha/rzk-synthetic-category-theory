# Chosen loop nullhomotopies on a triangle

The actual family of nullhomotopies over a witnessed triangle restricts
to the chosen family on each of its edges. This permits applying a
prism-pasting equality to these same nullhomotopies in the proof of
Cnossen, Definitions 1.3.13 and 4.1.6 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section paths-of-shape-sections

#variable I : CUBE
#variable phi : I → TOPE
#variable D : phi → U
#variable extext : ExtExt

#def chosen-path-of-nullhomotopy-family uses (extext I phi D)
  ( f : (i : phi) → D i)
  ( p : (i : phi) → f i = f i)
  : f = f
  :=
    let (_ , (s , _)) := extext I phi (\ _ → ⊥) D (\ _ → recBOT) f f in
    s p

#def chosen-path-of-nullhomotopy-family-computation uses (extext I phi D)
  ( f : (i : phi) → D i)
  ( p : (i : phi) → f i = f i)
  : ext-htpy-eq I phi (\ _ → ⊥) D (\ _ → recBOT) f f
      (chosen-path-of-nullhomotopy-family f p) = p
  :=
    let (_ , (_ , computes)) := extext I phi (\ _ → ⊥) D (\ _ → recBOT) f f in
    computes p

#end paths-of-shape-sections

#section loop-nullhomotopy-prism

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable T : Δ² → A

#def loop-nullhomotopy-triangle-family uses (extext A seg-A z zero-z fibers T)
  ( j : 2 × 2 | Δ² j)
  : U
  :=
    let O := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j)) in
    hom A O (T j)

#def zero-of-loop-nullhomotopy-triangle-family uses (extext A seg-A z zero-z fibers T)
  ( j : 2 × 2 | Δ² j)
  : loop-nullhomotopy-triangle-family j
  :=
    let O := first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j)) in
    zero-morphism A seg-A z zero-z O (T j)

#def chosen-loop-nullhomotopies-on-triangle uses (extext A seg-A z zero-z fibers T)
  : zero-of-loop-nullhomotopy-triangle-family = zero-of-loop-nullhomotopy-triangle-family
  :=
    chosen-path-of-nullhomotopy-family (2 × 2) (\ j → Δ² j)
      loop-nullhomotopy-triangle-family extext zero-of-loop-nullhomotopy-triangle-family
      (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j))))


#def loop-nullhomotopy-triangle-edge-01 uses (extext A seg-A z zero-z fibers T)
  : ((j : Δ²) → loop-nullhomotopy-triangle-family j) →
    (t : Δ¹) → loop-nullhomotopy-triangle-family (t , 0₂)
  := \ h t → h (t , 0₂)

#def actual-restriction-01-of-loop-nullhomotopies-on-triangle uses (extext A seg-A z zero-z fibers T)
  : let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , 0₂) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-01 in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , 0₂)))) in
    ap E F u u restrict chosen-loop-nullhomotopies-on-triangle =
      chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v
  :=
    let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , 0₂) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-01 in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , 0₂)))) in
    let U0 := (j : Δ²) → u j = u j in
    let U1 := (t : Δ¹) → restrict u t = restrict u t in
    let H := \ (coordinates : U0) (t : Δ¹) → coordinates (t , 0₂) in
    let unfold0 := ext-htpy-eq (2 × 2) (\ j → Δ² j) (\ _ → ⊥) D (\ _ → recBOT) u u in
    let unfold1 := ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u) in
    let coherence := ind-path E u
      (\ u' p' →
        ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u')
          (ap E F u u' restrict p') =
        (\ (t : Δ¹) → ext-htpy-eq (2 × 2) (\ j → Δ² j) (\ _ → ⊥)
          D (\ _ → recBOT) u u' p' (t , 0₂)))
      refl u chosen-loop-nullhomotopies-on-triangle in
    let q := ap E F u u restrict chosen-loop-nullhomotopies-on-triangle in
    let q' := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    let equiv := extext 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u) in
    inv-ap-is-emb (restrict u = restrict u) U1 unfold1
      (is-emb-is-equiv (restrict u = restrict u) U1 unfold1 equiv) q q'
      (triple-concat U1 (unfold1 q) (H (unfold0 chosen-loop-nullhomotopies-on-triangle)) v (unfold1 q')
        coherence
        (ap U0 U1 (unfold0 chosen-loop-nullhomotopies-on-triangle)
          (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j)))) H
          (chosen-path-of-nullhomotopy-family-computation (2 × 2) (\ j → Δ² j) D extext u
            (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j))))))
        (rev U1 (unfold1 q') v
          (chosen-path-of-nullhomotopy-family-computation 2 (\ t → Δ¹ t) D' extext (restrict u) v)))


#def loop-nullhomotopy-triangle-edge-12 uses (extext A seg-A z zero-z fibers T)
  : ((j : Δ²) → loop-nullhomotopy-triangle-family j) →
    (t : Δ¹) → loop-nullhomotopy-triangle-family (1₂ , t)
  := \ h t → h (1₂ , t)

#def actual-restriction-12-of-loop-nullhomotopies-on-triangle uses (extext A seg-A z zero-z fibers T)
  : let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (1₂ , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-12 in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (1₂ , t)))) in
    ap E F u u restrict chosen-loop-nullhomotopies-on-triangle =
      chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v
  :=
    let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (1₂ , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-12 in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (1₂ , t)))) in
    let U0 := (j : Δ²) → u j = u j in
    let U1 := (t : Δ¹) → restrict u t = restrict u t in
    let H := \ (coordinates : U0) (t : Δ¹) → coordinates (1₂ , t) in
    let unfold0 := ext-htpy-eq (2 × 2) (\ j → Δ² j) (\ _ → ⊥) D (\ _ → recBOT) u u in
    let unfold1 := ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u) in
    let coherence := ind-path E u
      (\ u' p' →
        ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u')
          (ap E F u u' restrict p') =
        (\ (t : Δ¹) → ext-htpy-eq (2 × 2) (\ j → Δ² j) (\ _ → ⊥)
          D (\ _ → recBOT) u u' p' (1₂ , t)))
      refl u chosen-loop-nullhomotopies-on-triangle in
    let q := ap E F u u restrict chosen-loop-nullhomotopies-on-triangle in
    let q' := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    let equiv := extext 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u) in
    inv-ap-is-emb (restrict u = restrict u) U1 unfold1
      (is-emb-is-equiv (restrict u = restrict u) U1 unfold1 equiv) q q'
      (triple-concat U1 (unfold1 q) (H (unfold0 chosen-loop-nullhomotopies-on-triangle)) v (unfold1 q')
        coherence
        (ap U0 U1 (unfold0 chosen-loop-nullhomotopies-on-triangle)
          (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j)))) H
          (chosen-path-of-nullhomotopy-family-computation (2 × 2) (\ j → Δ² j) D extext u
            (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j))))))
        (rev U1 (unfold1 q') v
          (chosen-path-of-nullhomotopy-family-computation 2 (\ t → Δ¹ t) D' extext (restrict u) v)))


#def loop-nullhomotopy-triangle-edge-02 uses (extext A seg-A z zero-z fibers T)
  : ((j : Δ²) → loop-nullhomotopy-triangle-family j) →
    (t : Δ¹) → loop-nullhomotopy-triangle-family (t , t)
  := \ h t → h (t , t)

#def actual-restriction-02-of-loop-nullhomotopies-on-triangle uses (extext A seg-A z zero-z fibers T)
  : let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-02 in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , t)))) in
    ap E F u u restrict chosen-loop-nullhomotopies-on-triangle =
      chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v
  :=
    let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-02 in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , t)))) in
    let U0 := (j : Δ²) → u j = u j in
    let U1 := (t : Δ¹) → restrict u t = restrict u t in
    let H := \ (coordinates : U0) (t : Δ¹) → coordinates (t , t) in
    let unfold0 := ext-htpy-eq (2 × 2) (\ j → Δ² j) (\ _ → ⊥) D (\ _ → recBOT) u u in
    let unfold1 := ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u) in
    let coherence := ind-path E u
      (\ u' p' →
        ext-htpy-eq 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u')
          (ap E F u u' restrict p') =
        (\ (t : Δ¹) → ext-htpy-eq (2 × 2) (\ j → Δ² j) (\ _ → ⊥)
          D (\ _ → recBOT) u u' p' (t , t)))
      refl u chosen-loop-nullhomotopies-on-triangle in
    let q := ap E F u u restrict chosen-loop-nullhomotopies-on-triangle in
    let q' := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    let equiv := extext 2 (\ t → Δ¹ t) (\ _ → ⊥) D' (\ _ → recBOT) (restrict u) (restrict u) in
    inv-ap-is-emb (restrict u = restrict u) U1 unfold1
      (is-emb-is-equiv (restrict u = restrict u) U1 unfold1 equiv) q q'
      (triple-concat U1 (unfold1 q) (H (unfold0 chosen-loop-nullhomotopies-on-triangle)) v (unfold1 q')
        coherence
        (ap U0 U1 (unfold0 chosen-loop-nullhomotopies-on-triangle)
          (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j)))) H
          (chosen-path-of-nullhomotopy-family-computation (2 × 2) (\ j → Δ² j) D extext u
            (\ j → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T j))))))
        (rev U1 (unfold1 q') v
          (chosen-path-of-nullhomotopy-family-computation 2 (\ t → Δ¹ t) D' extext (restrict u) v)))


#def loop-face-induced-by-edge-section
  ( B : U)
  ( seg-B : is-segal B)
  ( F G : Δ¹ → B)
  ( h : (t : Δ¹) → hom B (F t) (G t))
  : let W := hom B (F 0₂) (G 1₂) in
    Σ (a : W) , Σ (b : W) , a = b
  :=
    let Q : Δ¹×Δ¹ → B := \ (s , t) → h s t in
    (lhs B seg-B Q , (rhs B seg-B Q , comp-eq-square-is-segal B seg-B Q))


#def loop-nullhomotopy-prism-face-01-action uses (extext A seg-A z zero-z fibers T)
  : let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , 0₂) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-01 in
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let V := hom A (O (T (0₂ , 0₂))) (T (1₂ , 0₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let face := loop-face-induced-by-edge-section A seg-A (\ t → O (T (t , 0₂))) (\ t → T (t , 0₂)) in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , 0₂)))) in
    let p := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    ap E C u u (\ h → face (restrict h)) chosen-loop-nullhomotopies-on-triangle =
      ap F C (restrict u) (restrict u) face p
  :=
    let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , 0₂) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-01 in
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let V := hom A (O (T (0₂ , 0₂))) (T (1₂ , 0₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let face := loop-face-induced-by-edge-section A seg-A (\ t → O (T (t , 0₂))) (\ t → T (t , 0₂)) in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , 0₂)))) in
    let q := chosen-loop-nullhomotopies-on-triangle in
    let from := ap E F u u restrict q in
    let dest := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    let lift := ap F C (restrict u) (restrict u) face in
    concat (face (restrict u) = face (restrict u)) (ap E C u u (\ h → face (restrict h)) q) (lift from) (lift dest)
      (ap-comp E F C u u restrict face q)
      (ap (restrict u = restrict u) (face (restrict u) = face (restrict u)) from dest lift
        actual-restriction-01-of-loop-nullhomotopies-on-triangle)


#def loop-nullhomotopy-prism-face-12-action uses (extext A seg-A z zero-z fibers T)
  : let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (1₂ , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-12 in
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let V := hom A (O (T (1₂ , 0₂))) (T (1₂ , 1₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let face := loop-face-induced-by-edge-section A seg-A (\ t → O (T (1₂ , t))) (\ t → T (1₂ , t)) in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (1₂ , t)))) in
    let p := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    ap E C u u (\ h → face (restrict h)) chosen-loop-nullhomotopies-on-triangle =
      ap F C (restrict u) (restrict u) face p
  :=
    let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (1₂ , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-12 in
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let V := hom A (O (T (1₂ , 0₂))) (T (1₂ , 1₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let face := loop-face-induced-by-edge-section A seg-A (\ t → O (T (1₂ , t))) (\ t → T (1₂ , t)) in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (1₂ , t)))) in
    let q := chosen-loop-nullhomotopies-on-triangle in
    let from := ap E F u u restrict q in
    let dest := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    let lift := ap F C (restrict u) (restrict u) face in
    concat (face (restrict u) = face (restrict u)) (ap E C u u (\ h → face (restrict h)) q) (lift from) (lift dest)
      (ap-comp E F C u u restrict face q)
      (ap (restrict u = restrict u) (face (restrict u) = face (restrict u)) from dest lift
        actual-restriction-12-of-loop-nullhomotopies-on-triangle)


#def loop-nullhomotopy-prism-face-02-action uses (extext A seg-A z zero-z fibers T)
  : let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-02 in
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let V := hom A (O (T (0₂ , 0₂))) (T (1₂ , 1₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let face := loop-face-induced-by-edge-section A seg-A (\ t → O (T (t , t))) (\ t → T (t , t)) in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , t)))) in
    let p := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    ap E C u u (\ h → face (restrict h)) chosen-loop-nullhomotopies-on-triangle =
      ap F C (restrict u) (restrict u) face p
  :=
    let D := loop-nullhomotopy-triangle-family in
    let E := (j : Δ²) → D j in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let D' := \ (t : Δ¹) → D (t , t) in
    let F := (t : Δ¹) → D' t in
    let restrict := loop-nullhomotopy-triangle-edge-02 in
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let V := hom A (O (T (0₂ , 0₂))) (T (1₂ , 1₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let face := loop-face-induced-by-edge-section A seg-A (\ t → O (T (t , t))) (\ t → T (t , t)) in
    let v := \ (t : Δ¹) → first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (t , t)))) in
    let q := chosen-loop-nullhomotopies-on-triangle in
    let from := ap E F u u restrict q in
    let dest := chosen-path-of-nullhomotopy-family 2 (\ t → Δ¹ t) D' extext (restrict u) v in
    let lift := ap F C (restrict u) (restrict u) face in
    concat (face (restrict u) = face (restrict u)) (ap E C u u (\ h → face (restrict h)) q) (lift from) (lift dest)
      (ap-comp E F C u u restrict face q)
      (ap (restrict u = restrict u) (face (restrict u) = face (restrict u)) from dest lift
        actual-restriction-02-of-loop-nullhomotopies-on-triangle)

#def loop-nullhomotopy-prism-face uses (extext A seg-A z zero-z fibers T)
  ( h : (j : Δ²) → loop-nullhomotopy-triangle-family j)
  : let V := hom A
      (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (0₂ , 0₂)))) (T (1₂ , 1₂)) in
    Σ (a : V) , Σ (b : V) , a = b
  :=
    let P : Δ²×Δ¹ → A := \ (j , t) → h j t in
    (comp-is-segal A seg-A (prism-start-0 A P) (prism-end-0 A P) (prism-end-2 A P)
      (prism-transverse-0 A P) (prism-end-edge-02 A P) ,
     (comp-is-segal A seg-A (prism-start-0 A P) (prism-start-2 A P) (prism-end-2 A P)
      (prism-start-edge-02 A P) (prism-transverse-2 A P) ,
      prism-square-path-02 A seg-A P))

#def loop-nullhomotopy-prism-pasted-face uses (extext A seg-A z zero-z fibers T)
  ( h : (j : Δ²) → loop-nullhomotopy-triangle-family j)
  : let V := hom A
      (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (0₂ , 0₂)))) (T (1₂ , 1₂)) in
    Σ (a : V) , Σ (b : V) , a = b
  :=
    let P : Δ²×Δ¹ → A := \ (j , t) → h j t in
    (comp-is-segal A seg-A (prism-start-0 A P) (prism-end-0 A P) (prism-end-2 A P)
      (prism-transverse-0 A P) (prism-end-edge-02 A P) ,
     (comp-is-segal A seg-A (prism-start-0 A P) (prism-start-2 A P) (prism-end-2 A P)
      (prism-start-edge-02 A P) (prism-transverse-2 A P) ,
      prism-pasting-path extext A seg-A P))

#def loop-nullhomotopy-prism-face-agrees-with-pasting uses (extext A seg-A z zero-z fibers T)
  ( h : (j : Δ²) → loop-nullhomotopy-triangle-family j)
  : loop-nullhomotopy-prism-pasted-face h = loop-nullhomotopy-prism-face h
  :=
    let P : Δ²×Δ¹ → A := \ (j , t) → h j t in
    let V := hom A (prism-start-0 A P) (prism-end-2 A P) in
    let L := comp-is-segal A seg-A (prism-start-0 A P) (prism-end-0 A P) (prism-end-2 A P)
      (prism-transverse-0 A P) (prism-end-edge-02 A P) in
    let R := comp-is-segal A seg-A (prism-start-0 A P) (prism-start-2 A P) (prism-end-2 A P)
      (prism-start-edge-02 A P) (prism-transverse-2 A P) in
    ap (L = R) (Σ (a : V) , Σ (b : V) , a = b)
      (prism-pasting-path extext A seg-A P) (prism-square-path-02 A seg-A P)
      (\ q → (L , (R , q))) (prism-square-path-agrees-with-pasting extext A seg-A P)

#def chosen-loop-nullhomotopy-prism-pasting-on-paths uses (extext A seg-A z zero-z fibers T)
  : let E := (j : Δ²) → loop-nullhomotopy-triangle-family j in
    let V := hom A
      (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (0₂ , 0₂)))) (T (1₂ , 1₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let L := loop-nullhomotopy-prism-pasted-face in
    let R := loop-nullhomotopy-prism-face in
    let p := loop-nullhomotopy-prism-face-agrees-with-pasting u in
    let q := chosen-loop-nullhomotopies-on-triangle in
    ap E C u u L q =
      conjugate-loop-along-path C (L u) (R u) p (ap E C u u R q)
  :=
    let E := (j : Δ²) → loop-nullhomotopy-triangle-family j in
    let V := hom A
      (first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers (T (0₂ , 0₂)))) (T (1₂ , 1₂)) in
    let C := Σ (a : V) , Σ (b : V) , a = b in
    let u := zero-of-loop-nullhomotopy-triangle-family in
    let L := loop-nullhomotopy-prism-pasted-face in
    let R := loop-nullhomotopy-prism-face in
    let agrees := loop-nullhomotopy-prism-face-agrees-with-pasting in
    let q := chosen-loop-nullhomotopies-on-triangle in
    conjugate-loop-commuting-path C (L u) (R u) (agrees u) (ap E C u u L q) (ap E C u u R q)
      (nat-htpy E C L R agrees u u q)

#end loop-nullhomotopy-prism


#def square-path-of-transposed-square
  ( A : U)
  ( seg-A : is-segal A)
  ( Q : Δ¹×Δ¹ → A)
  : let W := hom A (α00 A Q) (α11 A Q) in
    let a : W := \ t → lhs A seg-A Q t in
    let b : W := \ t → rhs A seg-A Q t in
    comp-eq-square-is-segal A seg-A (\ (s , t) → Q (t , s)) =
      rev W a b (comp-eq-square-is-segal A seg-A Q)
  :=
    let W := hom A (α00 A Q) (α11 A Q) in
    let a : W := \ t → lhs A seg-A Q t in
    let b : W := \ t → rhs A seg-A Q t in
    let d : W := \ t → α-diag A Q t in
    let p := uniqueness-comp-is-segal A seg-A (α00 A Q) (α01 A Q) (α11 A Q)
      (α0* A Q) (α*1 A Q) d (lower-triangle-square A Q) in
    let q := uniqueness-comp-is-segal A seg-A (α00 A Q) (α10 A Q) (α11 A Q)
      (α*0 A Q) (α1* A Q) d (upper-triangle-square A Q) in
    rev (b = a) (rev W a b (zig-zag-concat W a d b p q)) (zig-zag-concat W b d a q p)
      (rev-zig-zag-concat W a b d p q)

#section chosen-loop-prism-on-witnessed-composite

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y v : A
#variable f : hom A x y
#variable g : hom A y v

#def zero-prism-on-chosen-composite uses (extext A seg-A z zero-z fibers x y v f g)
  : Δ²×Δ¹ → A
  :=
    let T := witness-comp-is-segal A seg-A x y v f g in
    let u := zero-of-loop-nullhomotopy-triangle-family extext A seg-A z zero-z fibers T in
    \ (j , k) → u j k

#def zero-prism-start-path-is-loop-comparison uses (extext A seg-A z zero-z fibers x y v f g)
  : let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    prism-start-triangle-path A seg-A zero-prism-on-chosen-composite =
      ap-hom-pullback-cone-composition A A seg-A seg-A O x y v f g
  := refl

#def zero-prism-end-path-is-reflexivity uses (extext A seg-A z zero-z fibers x y v f g)
  : prism-end-triangle-path A seg-A zero-prism-on-chosen-composite =
      refl_{comp-is-segal A seg-A x y v f g}
  := uniqueness-comp-is-segal-chosen-is-refl A seg-A x y v f g


#def zero-prism-face-01-is-reverse-loop-zero-naturality uses (extext A seg-A z zero-z fibers x y v f g)
  : let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let Q : Δ¹×Δ¹ → A := \ (s , t) → zero-morphism A seg-A z zero-z (O (f t)) (f t) s in
    prism-square-path-01 A seg-A zero-prism-on-chosen-composite =
      rev (hom A (O x) y) (\ t → lhs A seg-A Q t) (\ t → rhs A seg-A Q t)
        (chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f)
  :=
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    square-path-of-transposed-square A seg-A
      (\ (s , t) → zero-morphism A seg-A z zero-z (O (f t)) (f t) s)

#def zero-prism-face-12-is-reverse-loop-zero-naturality uses (extext A seg-A z zero-z fibers x y v f g)
  : let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let Q : Δ¹×Δ¹ → A := \ (s , t) → zero-morphism A seg-A z zero-z (O (g t)) (g t) s in
    prism-square-path-12 A seg-A zero-prism-on-chosen-composite =
      rev (hom A (O y) v) (\ t → lhs A seg-A Q t) (\ t → rhs A seg-A Q t)
        (chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers y v g)
  :=
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    square-path-of-transposed-square A seg-A
      (\ (s , t) → zero-morphism A seg-A z zero-z (O (g t)) (g t) s)

#def zero-prism-face-02-is-reverse-loop-zero-naturality uses (extext A seg-A z zero-z fibers x y v f g)
  : let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let k := comp-is-segal A seg-A x y v f g in
    let Q : Δ¹×Δ¹ → A := \ (s , t) → zero-morphism A seg-A z zero-z (O (k t)) (k t) s in
    prism-square-path-02 A seg-A zero-prism-on-chosen-composite =
      rev (hom A (O x) v) (\ t → lhs A seg-A Q t) (\ t → rhs A seg-A Q t)
        (chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x v k)
  :=
    let O := \ (a : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers a) in
    let k := comp-is-segal A seg-A x y v f g in
    square-path-of-transposed-square A seg-A
      (\ (s , t) → zero-morphism A seg-A z zero-z (O (k t)) (k t) s)

#end chosen-loop-prism-on-witnessed-composite
```
