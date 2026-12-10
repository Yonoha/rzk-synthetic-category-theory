# Homotopy pullbacks of coordinate inclusions

The homotopy pullback of the two coordinate inclusions into a product
of pointed types is contractible. A product path has an equality in
each coordinate, so the pullback reduces to two based path spaces.
The same conclusion holds after identifying the target with the product
by an equivalence and specifying the resulting coordinate maps.
This is the representable type calculation for the product square in
Cnossen, *Stable Homotopy Theory and Higher Algebra*, Lemma 4.2.17.

```rzk
#lang rzk-1

#def is-contr-homotopy-pullback-of-coordinate-inclusions
  ( P Q : U)
  ( p0 : P)
  ( q0 : Q)
  : is-contr (Σ (q : Q) , Σ (p : P) , (p , q0) =_{product P Q} (p0 , q))
  :=
    let Paths : Q → P → U := \ q p → (p , q0) =_{product P Q} (p0 , q) in
    let Cones : Q → U := \ q → Σ (p : P) , Paths q p in
    let fiber-equiv : (q : Q) → Equiv (Cones q) (q0 = q) :=
      \ q →
        let Split : P → U := \ p → Σ (h : p = p0) , q0 = q in
        let split-path : (p : P) → Equiv (Paths q p) (Split p) :=
          \ p →
            let Transported : (p = p0) → U :=
              \ h → transport P (\ _ → Q) p p0 h q0 = q in
            let trivialize : (h : p = p0) → Equiv (Transported h) (q0 = q) :=
              ind-path P p
                (\ p' h → Equiv (transport P (\ _ → Q) p p' h q0 = q) (q0 = q))
                (equiv-identity (q0 = q)) p0 in
            equiv-comp (Paths q p) (Σ (h : p = p0) , Transported h) (Split p)
              (extensionality-Σ P (\ _ → Q) (p , q0) (p0 , q))
              (total-equiv-family-of-equiv (p = p0) Transported (\ _ → q0 = q) trivialize) in
        let Based := Σ (p : P) , p = p0 in
        let Reassociated := Σ (_ : Based) , q0 = q in
        equiv-comp (Cones q) (Σ (p : P) , Split p) (q0 = q)
          (total-equiv-family-of-equiv P (Paths q) Split split-path)
          (equiv-comp (Σ (p : P) , Split p) Reassociated (q0 = q)
            (associative-Σ P (\ p → p = p0) (\ _ _ → q0 = q))
            (equiv-center-fiber-total-type-is-contr-base
              Based (is-contr-endpoint-based-paths P p0) (\ _ → q0 = q))) in
    is-contr-equiv-is-contr'
      (Σ (q : Q) , Cones q) (Σ (q : Q) , q0 = q)
      (total-equiv-family-of-equiv Q Cones (\ q → q0 = q) fiber-equiv)
      (is-contr-based-paths Q q0)

#def is-contr-homotopy-pullback-from-coordinate-inclusions
  ( P Q R : U)
  ( p0 : P)
  ( q0 : Q)
  ( e : Equiv R (product P Q))
  ( f : P → R)
  ( g : Q → R)
  ( f-coordinates : (p : P) → first e (f p) = (p , q0))
  ( g-coordinates : (q : Q) → first e (g q) = (p0 , q))
  : is-contr (Σ (q : Q) , Σ (p : P) , f p = g q)
  :=
    let PQ := product P Q in
    let Actual : Q → P → U := \ q p → f p = g q in
    let Coordinates : Q → P → U := \ q p → (p , q0) =_{PQ} (p0 , q) in
    let path-equiv : (q : Q) → (p : P) → Equiv (Actual q p) (Coordinates q p) :=
      \ q p →
        let fp := first e (f p) in
        let gq := first e (g q) in
        equiv-comp (f p = g q) (fp = gq) (Coordinates q p)
          ( ap R PQ (f p) (g q) (first e)
          , is-emb-is-equiv R PQ (first e) (second e) (f p) (g q))
          ( equiv-comp (fp = gq) ((p , q0) =_{PQ} gq) (Coordinates q p)
            (equiv-preconcat PQ (p , q0) fp gq (rev PQ fp (p , q0) (f-coordinates p)))
            (equiv-postconcat PQ (p , q0) gq (p0 , q) (g-coordinates q))) in
    is-contr-equiv-is-contr'
      (Σ (q : Q) , Σ (p : P) , Actual q p)
      (Σ (q : Q) , Σ (p : P) , Coordinates q p)
      (total-equiv-family-of-equiv Q
        (\ q → Σ (p : P) , Actual q p)
        (\ q → Σ (p : P) , Coordinates q p)
        (\ q → total-equiv-family-of-equiv P (Actual q) (Coordinates q) (path-equiv q)))
      (is-contr-homotopy-pullback-of-coordinate-inclusions P Q p0 q0)
```
