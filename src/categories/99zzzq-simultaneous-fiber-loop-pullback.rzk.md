# A two-coordinate loop pullback in a simultaneous fiber

In a simultaneous homotopy fiber, the two loop boundaries change
different null paths. Their equality is a path of source points
with one transport equation for each coordinate. For each source
loop, the two transported equations determine the individual
target loops uniquely, with opposite signs on the two boundaries.
See HoTT Book §§2.7 and 4.7, and the representable calculation in
Cnossen, Definition 1.3.13 and the proof of Theorem 4.2.2.

```rzk
#lang rzk-1

#def equiv-component-paths-of-product
  ( E F : U)
  ( a a' : E)
  ( b b' : F)
  : Equiv ((a , b) =_{product E F} (a' , b')) (product (a = a') (b = b'))
  :=
    let P := product E F in
    let components := \ (u : P) (p : (a , b) =_{P} u) →
      (first-path-product E F (a , b) u p , second-path-product E F (a , b) u p) in
    let join := \ (u : P) (p : product (a = first u) (b = second u)) →
      path-product E F a (first u) b (second u) (first p) (second p) in
    let D := \ (u : P) (p : (a , b) =_{P} u) → join u (components u p) = p in
    let undo := ind-path P (a , b) D refl (a' , b') in
    let redo := ind-path E a
      (\ x p → (y : F) → (q : b = y) → components (x , y) (join (x , y) (p , q)) = (p , q))
      (\ y q → ind-path F b
        (\ yy qq → components (a , yy) (join (a , yy) (refl , qq)) = (refl , qq))
        refl y q) a' in
    (components (a' , b') ,
      ((join (a' , b') , undo) ,
       (join (a' , b') , \ (p : product (a = a') (b = b')) → redo (first p) b' (second p))))

#def equiv-transport-component-paths-of-product
  ( A : U)
  ( E F : A → U)
  ( x y : A)
  ( p : x = y)
  ( u : E x)
  ( v : F x)
  ( u' : E y)
  ( v' : F y)
  : Equiv (transport A (\ d → product (E d) (F d)) x y p (u , v) = (u' , v'))
      (product (transport A E x y p u = u') (transport A F x y p v = v'))
  :=
    ind-path A x
      (\ y' p' → (i : E y') → (j : F y') →
        Equiv (transport A (\ d → product (E d) (F d)) x y' p' (u , v) = (i , j))
          (product (transport A E x y' p' u = i) (transport A F x y' p' v = j)))
      (\ i j → equiv-component-paths-of-product (E x) (F x) u i v j) y p u' v'

#def transport-fiber-source-with-trailing-loop
  ( A C : U)
  ( g : A → C)
  ( x x' : A)
  ( z : C)
  ( l : x = x')
  ( b : g x = z)
  ( q : z = z)
  : let E := \ (d : A) → g d = z in
    transport A E x x' l (concat C (g x) z z b q) =
    concat C (g x') z z (transport A E x x' l b) q
  :=
    let E := \ (d : A) → g d = z in
    ind-path A x
      (\ x'' l' → transport A E x x'' l' (concat C (g x) z z b q) =
        concat C (g x'') z z (transport A E x x'' l' b) q) refl x' l

#section simultaneous-loop-pullback

#variables A B C : U
#variable f : A → B
#variable g : A → C
#variable x : A
#variable y : B
#variable z : C
#variable a : f x = y
#variable b : g x = z

#def simultaneous-pointed-fiber uses (A B C f g y z)
  : U
  := Σ (d : A) , product (f d = y) (g d = z)

#def first-simultaneous-loop-boundary uses (A B C f g x y z a b)
  ( q : y = y)
  : simultaneous-pointed-fiber
  := (x , (concat B (f x) y y a q , b))

#def second-simultaneous-loop-boundary uses (A B C f g x y z a b)
  ( r : z = z)
  : simultaneous-pointed-fiber
  := (x , (a , concat C (g x) z z b (rev C z z r)))

#def simultaneous-loop-boundary-cones uses (A B C f g x y z a b)
  : U
  :=
    Σ (r : z = z) ,
      fib (y = y) simultaneous-pointed-fiber first-simultaneous-loop-boundary (second-simultaneous-loop-boundary r)

#def simultaneous-loop-first-coordinate uses (A B f x y a)
  ( l : x = x)
  ( q : y = y)
  : U
  := transport A (\ d → f d = y) x x l (concat B (f x) y y a q) = a

#def simultaneous-loop-second-coordinate uses (A C g x z b)
  ( l : x = x)
  ( r : z = z)
  : U
  := transport A (\ d → g d = z) x x l b = concat C (g x) z z b (rev C z z r)

#def equiv-simultaneous-boundary-path-to-coordinates uses (A B C f g x y z a b)
  ( q : y = y)
  ( r : z = z)
  : Equiv (first-simultaneous-loop-boundary q = second-simultaneous-loop-boundary r)
      (Σ (l : x = x) , product (simultaneous-loop-first-coordinate l q) (simultaneous-loop-second-coordinate l r))
  :=
    let E := \ (d : A) → f d = y in
    let F := \ (d : A) → g d = z in
    let P := \ (d : A) → product (E d) (F d) in
    let start := first-simultaneous-loop-boundary q in
    let finish := second-simultaneous-loop-boundary r in
    let p := concat B (f x) y y a q in
    let s := concat C (g x) z z b (rev C z z r) in
    let L := x = x in
    let Path := \ (l : L) → transport A P x x l (p , b) = (a , s) in
    let Coords := \ (l : L) →
      product (simultaneous-loop-first-coordinate l q) (simultaneous-loop-second-coordinate l r) in
    equiv-comp (start = finish) (Σ (l : L) , Path l) (Σ (l : L) , Coords l)
      (extensionality-Σ A P start finish)
      (total-equiv-family-of-equiv L Path Coords
        (\ l → equiv-transport-component-paths-of-product A E F x x l p b a s))

#def equiv-simultaneous-loop-boundary-cones-to-loops uses (A B C f g x y z a b)
  : Equiv simultaneous-loop-boundary-cones (x = x)
  :=
    let L := x = x in
    let Q := y = y in
    let R := z = z in
    let W := simultaneous-pointed-fiber in
    let E := \ (d : A) → f d = y in
    let F := \ (d : A) → g d = z in
    let Paths := \ (r : R) (q : Q) → first-simultaneous-loop-boundary q =_{W} second-simultaneous-loop-boundary r in
    let Data := \ (r : R) (q : Q) (l : L) →
      product (simultaneous-loop-first-coordinate l q) (simultaneous-loop-second-coordinate l r) in
    let Paths2 := \ (r : R) → Σ (q : Q) , Σ (l : L) , Data r q l in
    let Paths3 := \ (r : R) → Σ (l : L) , Σ (q : Q) , Data r q l in
    let Witness := \ (l : L) → Σ (r : R) , Σ (q : Q) , Data r q l in
    let expand := total-equiv-family-of-equiv R (\ r → Σ (q : Q) , Paths r q) Paths2
      (\ r → total-equiv-family-of-equiv Q (Paths r) (\ q → Σ (l : L) , Data r q l)
        (\ q → equiv-simultaneous-boundary-path-to-coordinates q r)) in
    let reorder := total-equiv-family-of-equiv R Paths2 Paths3
      (\ r → fubini-Σ Q L (\ q l → Data r q l)) in
    let swap := fubini-Σ R L (\ r l → Σ (q : Q) , Data r q l) in
    let contractible := \ (l : L) →
      let C1 := Σ (q : Q) , simultaneous-loop-first-coordinate l q in
      let C2 := Σ (r : R) , simultaneous-loop-second-coordinate l r in
      let e1 := equiv-comp Q (E x) (E x)
        (equiv-preconcat B (f x) y y a) (equiv-transport A E x x l) in
      let e2 := equiv-comp R R (F x) (equiv-rev C z z) (equiv-preconcat C (g x) z z b) in
      let contr1 := is-contr-map-is-equiv Q (E x) (first e1) (second e1) a in
      let reverse-fiber := total-equiv-family-of-equiv R
        (\ r → transport A F x x l b = first e2 r)
        (\ r → first e2 r = transport A F x x l b)
        (\ r → equiv-rev (F x) (transport A F x x l b) (first e2 r)) in
      let C2' := fib R (F x) (first e2) (transport A F x x l b) in
      let C2-contr := is-contr-equiv-is-contr' C2 C2' reverse-fiber
        (is-contr-map-is-equiv R (F x) (first e2) (second e2) (transport A F x x l b)) in
      let pair : Equiv (Witness l) (product C1 C2) :=
        ((\ (r , (q , (h , k))) → ((q , h) , (r , k))) ,
          (((\ ((q , h) , (r , k)) → (r , (q , (h , k)))) , \ _ → refl) ,
           ((\ ((q , h) , (r , k)) → (r , (q , (h , k)))) , \ _ → refl))) in
      is-contr-equiv-is-contr' (Witness l) (product C1 C2) pair
        (is-contr-product C1 C2 contr1 C2-contr) in
    let collapse := equiv-total-type-is-contr-fiber L Witness contractible in
    equiv-comp simultaneous-loop-boundary-cones (Σ (r : R) , Paths2 r) L expand
      (equiv-comp (Σ (r : R) , Paths2 r) (Σ (r : R) , Paths3 r) L reorder
        (equiv-comp (Σ (r : R) , Paths3 r) (Σ (l : L) , Witness l) L swap collapse))


#def simultaneous-boundary-cone-decoder-is-source-projection uses (A B C f g x y z a b)
  ( c : simultaneous-loop-boundary-cones)
  : first equiv-simultaneous-loop-boundary-cones-to-loops c =
    ap simultaneous-pointed-fiber A
      (first-simultaneous-loop-boundary (first (second c)))
      (second-simultaneous-loop-boundary (first c))
      (\ p → first p) (second (second c))
  := refl

#def simultaneous-source-loop-coordinate-data uses (A B C f g x y z a b)
  ( l : x = x)
  : let q := conjugate-loop-along-path B y (f x) (rev B (f x) y a) (ap A B x x f l) in
    let r := conjugate-loop-along-path C z (g x) (rev C (g x) z b) (ap A C x x g l) in
    product (simultaneous-loop-first-coordinate l q) (simultaneous-loop-second-coordinate l r)
  :=
    let q := conjugate-loop-along-path B y (f x) (rev B (f x) y a) (ap A B x x f l) in
    let r := conjugate-loop-along-path C z (g x) (rev C (g x) z b) (ap A C x x g l) in
    let aa := rev B y (f x) (rev B (f x) y a) in
    let bb := rev C z (g x) (rev C (g x) z b) in
    let tq := transport A (\ d → f d = y) x x l (concat B (f x) y y a q) in
    let p := concat (f x = y) tq aa a
      (pointed-fiber-boundary-source-loop-transport A B f x y a x l aa)
      (rev-rev B (f x) y a) in
    let t := transport A (\ d → g d = z) x x l b in
    let br := concat C (g x) z z b r in
    let tr := concat C (g x) z z t r in
    let tr' := transport A (\ d → g d = z) x x l br in
    let h := transport-fiber-source-with-trailing-loop A C g x x z l b r in
    let second-solve := triple-concat (g x = z) tr tr' bb b (rev (g x = z) tr' tr h)
      (pointed-fiber-boundary-source-loop-transport A C g x z b x l bb)
      (rev-rev C (g x) z b) in
    let append-inverse := \ (path : g x = z) → concat C (g x) z z path (rev C z z r) in
    let k := concat (g x = z) t (append-inverse tr) (append-inverse b)
      (rev (g x = z) (append-inverse tr) t (retraction-postconcat C (g x) z z r t))
      (ap (g x = z) (g x = z) tr b append-inverse second-solve) in
    (p , k)

#def source-loop-to-simultaneous-boundary-cone uses (A B C f g x y z a b)
  ( l : x = x)
  : simultaneous-loop-boundary-cones
  :=
    let q := conjugate-loop-along-path B y (f x) (rev B (f x) y a) (ap A B x x f l) in
    let r := conjugate-loop-along-path C z (g x) (rev C (g x) z b) (ap A C x x g l) in
    let e := equiv-simultaneous-boundary-path-to-coordinates q r in
    let Domain := first-simultaneous-loop-boundary q = second-simultaneous-loop-boundary r in
    let Codomain := Σ (l' : x = x) ,
      product (simultaneous-loop-first-coordinate l' q) (simultaneous-loop-second-coordinate l' r) in
    (r , (q , first (inv-equiv Domain Codomain e) (l , simultaneous-source-loop-coordinate-data l)))

#def simultaneous-boundary-cone-source-loop-roundtrip uses (A B C f g x y z a b)
  ( l : x = x)
  : first equiv-simultaneous-loop-boundary-cones-to-loops (source-loop-to-simultaneous-boundary-cone l) = l
  :=
    let cone := source-loop-to-simultaneous-boundary-cone l in
    let r := first cone in
    let q := first (second cone) in
    let e := equiv-simultaneous-boundary-path-to-coordinates q r in
    let Domain := first-simultaneous-loop-boundary q = second-simultaneous-loop-boundary r in
    let Codomain := Σ (l' : x = x) ,
      product (simultaneous-loop-first-coordinate l' q) (simultaneous-loop-second-coordinate l' r) in
    let coords : Codomain := (l , simultaneous-source-loop-coordinate-data l) in
    let whole := inv-equiv-cancel' Domain Codomain e coords in
    ap Codomain (x = x) (first e (second (second cone))) coords (\ pair → first pair) whole

#def is-equiv-source-loop-to-simultaneous-boundary-cone uses (A B C f g x y z a b)
  : is-equiv (x = x) simultaneous-loop-boundary-cones source-loop-to-simultaneous-boundary-cone
  :=
    let L := x = x in
    let Out := simultaneous-loop-boundary-cones in
    let E := equiv-simultaneous-loop-boundary-cones-to-loops in
    let enc := source-loop-to-simultaneous-boundary-cone in
    let composite := comp L Out L (first E) enc in
    is-equiv-right-factor L Out L enc (first E) (second E)
      (is-equiv-homotopy L L composite (identity L) simultaneous-boundary-cone-source-loop-roundtrip
        (is-equiv-identity L))

#end simultaneous-loop-pullback
```
