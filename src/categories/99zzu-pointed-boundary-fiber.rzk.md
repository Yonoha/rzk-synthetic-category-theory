# The second homotopy fiber of a pointed boundary map

For a map with a specified basepoint path, the boundary of a loop at
its target is the pair consisting of the source point and the given
basepoint path followed by the loop. The fiber of this boundary over
that given pair is the loop type of the source. The inverse comparison
has the actual image loop conjugated by the original basepoint path.
This is a type-level calculation used with the representable pullbacks
in Cnossen, Definition 1.3.13 and the proof of Theorem 4.2.2. See also
the description of paths in dependent sums in HoTT Book §2.7.

```rzk
#lang rzk-1

#section pointed-boundary-fiber

#variables A B : U
#variable f : A → B
#variable a : A
#variable b : B
#variable p : f a = b

#def pointed-fiber-boundary uses (A B f a b p)
  ( q : b = b)
  : fib A B f b
  := (a , concat B (f a) b b p q)

#def pointed-fiber-boundary-source-loop-transport uses (A B f a b p)
  ( a' : A)
  ( r : a = a')
  ( p' : f a' = b)
  : let q := triple-concat B b (f a) (f a') b (rev B (f a) b p) (ap A B a a' f r) p' in
    transport A (\ u → f u = b) a a' r (concat B (f a) b b p q) = p'
  :=
    ind-path A a
      (\ a'' r' → (p'' : f a'' = b) →
        let q := triple-concat B b (f a) (f a'') b (rev B (f a) b p) (ap A B a a'' f r') p'' in
        transport A (\ u → f u = b) a a'' r' (concat B (f a) b b p q) = p'')
      (\ p'' →
        let p-with-unit := concat B (f a) (f a) b refl p'' in
        let add := \ (e : f a = b) → concat B (f a) b b p (concat B b (f a) b (rev B (f a) b p) e) in
        concat (f a = b) (add p-with-unit) (add p'') p''
          (ap (f a = b) (f a = b) p-with-unit p'' add (left-unit-concat B (f a) b p''))
          (section-preconcat B (f a) b b p p'')) a' r p'

#def equiv-pointed-fiber-boundary-to-source-loops uses (A B f a b p)
  : Equiv (fib (b = b) (fib A B f b) pointed-fiber-boundary (a , p)) (a = a)
  :=
    let E := \ (u : A) → f u = b in
    let R := a = a in
    let Q := b = b in
    let Fiber := fib A B f b in
    let Start := fib Q Fiber pointed-fiber-boundary (a , p) in
    let Path := \ (q : Q) (r : R) →
      transport A E a a r (concat B (f a) b b p q) = p in
    let Sum := Σ (q : Q) , Σ (r : R) , Path q r in
    let Twisted := Σ (r : R) , Σ (q : Q) , Path q r in
    let paths := total-equiv-family-of-equiv Q
      (\ q → pointed-fiber-boundary q =_{Fiber} (a , p))
      (\ q → Σ (r : R) , Path q r)
      (\ q → extensionality-Σ A E (pointed-fiber-boundary q) (a , p)) in
    let contract := \ (r : R) →
      let e := equiv-comp Q (E a) (E a)
        (equiv-preconcat B (f a) b b p) (equiv-transport A E a a r) in
      is-contr-map-is-equiv Q (E a) (first e) (second e) p in
    equiv-comp Start Sum R paths
      (equiv-comp Sum Twisted R (fubini-Σ Q R Path)
        (equiv-total-type-is-contr-fiber R (\ r → Σ (q : Q) , Path q r) contract))

#def source-loop-to-pointed-fiber-boundary-fiber uses (A B f a b p)
  ( r : a = a)
  : fib (b = b) (fib A B f b) pointed-fiber-boundary (a , p)
  :=
    let E := \ (u : A) → f u = b in
    let Fiber := fib A B f b in
    let q := triple-concat B b (f a) (f a) b (rev B (f a) b p) (ap A B a a f r) p in
    let directed-path := \ (q' : b = b) → Σ (r' : a = a) ,
      transport A E a a r' (concat B (f a) b b p q') = p in
    let ext := extensionality-Σ A E (pointed-fiber-boundary q) (a , p) in
    let witness := pointed-fiber-boundary-source-loop-transport a r p in
    (q , first (inv-equiv (pointed-fiber-boundary q =_{Fiber} (a , p)) (directed-path q) ext) (r , witness))

#def equiv-pointed-fiber-boundary-recovers-source-loop uses (A B f a b p)
  ( r : a = a)
  : first equiv-pointed-fiber-boundary-to-source-loops (source-loop-to-pointed-fiber-boundary-fiber r) = r
  :=
    let E := \ (u : A) → f u = b in
    let Fiber := fib A B f b in
    let q := triple-concat B b (f a) (f a) b (rev B (f a) b p) (ap A B a a f r) p in
    let Domain := pointed-fiber-boundary q =_{Fiber} (a , p) in
    let Target := Σ (r' : a = a) , transport A E a a r' (concat B (f a) b b p q) = p in
    let ext := extensionality-Σ A E (pointed-fiber-boundary q) (a , p) in
    let witness := pointed-fiber-boundary-source-loop-transport a r p in
    let bdy-path := first (inv-equiv Domain Target ext) (r , witness) in
    ap Target (a = a) (first ext bdy-path) (r , witness) (\ data → first data)
      (inv-equiv-cancel' Domain Target ext (r , witness))

#def is-equiv-source-loop-to-pointed-fiber-boundary-fiber uses (A B f a b p)
  : is-equiv (a = a) (fib (b = b) (fib A B f b) pointed-fiber-boundary (a , p))
      source-loop-to-pointed-fiber-boundary-fiber
  :=
    let R := a = a in
    let Out := fib (b = b) (fib A B f b) pointed-fiber-boundary (a , p) in
    let E := equiv-pointed-fiber-boundary-to-source-loops in
    let encode := source-loop-to-pointed-fiber-boundary-fiber in
    let round-trip := comp R Out R (first E) encode in
    is-equiv-right-factor R Out R encode (first E) (second E)
      (is-equiv-homotopy R R round-trip (identity R) equiv-pointed-fiber-boundary-recovers-source-loop
        (is-equiv-identity R))

#end pointed-boundary-fiber
```
