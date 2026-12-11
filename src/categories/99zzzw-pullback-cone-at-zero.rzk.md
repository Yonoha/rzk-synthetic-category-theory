# The actual pullback cone at the zero arrow

The restriction of the canonical zero arrow into the corner of a specified
Segal square is the cone formed by the canonical zero arrows into the two
adjacent objects. Its path is the absorption along the right leg followed by
the inverse absorption along the bottom leg. The calculation keeps the
specified commutativity path and both actual Segal associators.

See Cnossen, Definitions 1.3.13 and 4.1.1 and Theorem 4.2.2,
Riehl–Shulman, Proposition 5.9, and HoTT Book §§2.1–2.2 and 2.7.

```rzk
#lang rzk-1

#def concat-zig-zag-with-right-leg
  ( W : U)
  ( x y z : W)
  ( p : x = z)
  ( q : y = z)
  : concat W x y z (zig-zag-concat W x z y p q) q = p
  :=
    ind-path W y
      (\ z' q' → (p' : x = z') → concat W x y z' (zig-zag-concat W x z' y p' q') q' = p')
      (\ p' → refl) z q p

#def compare-cone-path-along-zero-absorptions
  ( W : U)
  ( x y u v c d z : W)
  ( a : x = c)
  ( p : c = d)
  ( b : y = d)
  ( alpha : x = u)
  ( beta : y = v)
  ( r : u = z)
  ( s : v = z)
  ( c-zero : c = z)
  ( d-zero : d = z)
  ( right-absorption : concat W x u z alpha r = concat W x c z a c-zero)
  ( bottom-absorption : concat W y v z beta s = concat W y d z b d-zero)
  ( square-absorption : concat W c d z p d-zero = c-zero)
  : let raw := triple-concat W x c d y a p (rev W y d b) in
    let zero-path := zig-zag-concat W u z v r s in
    concat W x y v raw beta = concat W x u v alpha zero-path
  :=
    let raw := triple-concat W x c d y a p (rev W y d b) in
    let zero-path := zig-zag-concat W u z v r s in
    let lhs := concat W x y v raw beta in
    let rhs := concat W x u v alpha zero-path in
    let a-p := concat W x c d a p in
    let raw-b := concat W x y d raw b in
    let raw-b-normal := quadruple-concat W x c d y d a p (rev W y d b) b in
    let normalize-raw-b := concat (x = d) raw-b raw-b-normal a-p
      (reassociate-triple-with-tail W x c d y d a p (rev W y d b) b)
      (ap (d = d) (x = d) (concat W d y d (rev W y d b) b) refl
        (triple-concat W x c d d a p) (left-inverse-concat W y d b)) in
    let y-zero := concat W y v z beta s in
    let y-zero-normal := concat W y d z b d-zero in
    let lhs-with-tail := concat W x v z lhs s in
    let lhs-reassociate := concat W x y z raw y-zero in
    let lhs-normalize := concat W x y z raw y-zero-normal in
    let lhs-group := concat W x d z raw-b d-zero in
    let lhs-cancel := concat W x d z a-p d-zero in
    let lhs-paste := triple-concat W x c d z a p d-zero in
    let lhs-zero := concat W x c z a c-zero in
    let lhs-first := quintuple-concat (x = z) lhs-with-tail lhs-reassociate lhs-normalize
      lhs-group lhs-cancel lhs-paste
      (associative-concat W x y v z raw beta s)
      (concat-eq-right W x y z raw y-zero y-zero-normal bottom-absorption)
      (rev-associative-concat W x y d z raw b d-zero)
      (concat-eq-left W x d z raw-b a-p normalize-raw-b d-zero)
      (associative-concat W x c d z a p d-zero) in
    let lhs-proof := concat (x = z) lhs-with-tail lhs-paste lhs-zero lhs-first
      (concat-eq-right W x c z a (concat W c d z p d-zero) c-zero square-absorption) in
    let rhs-with-tail := concat W x v z rhs s in
    let rhs-group := concat W x u z alpha (concat W u v z zero-path s) in
    let rhs-zero := concat W x u z alpha r in
    let rhs-proof := concat (x = z) rhs-with-tail rhs-group rhs-zero
      (associative-concat W x u v z alpha zero-path s)
      (concat-eq-right W x u z alpha (concat W u v z zero-path s) r
        (concat-zig-zag-with-right-leg W u v z r s)) in
    right-cancel-concat W x v z lhs rhs s
      (triple-concat (x = z) lhs-with-tail lhs-zero rhs-zero rhs-with-tail
        lhs-proof (rev (x = z) rhs-zero lhs-zero right-absorption)
        (rev (x = z) rhs-with-tail rhs-zero rhs-proof))

#section pullback-zeros

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variables k x y w : A
#variable top : hom A k x
#variable left : hom A k y
#variable right : hom A x w
#variable bottom : hom A y w
#variable square : comp-is-segal A seg-A k x w top right = comp-is-segal A seg-A k y w left bottom

#def restrict-hom-to-pullback-cone-at-zero-commutes
  uses (extext A seg-A z zero-z k x y w top left right bottom square)
  ( t : A)
  : let zero := zero-morphism A seg-A z zero-z t in
    let R := postcomp-is-segal A seg-A x w right t in
    let S := postcomp-is-segal A seg-A y w bottom t in
    let (v , (u , raw)) := restrict-hom-to-pullback-cone extext A seg-A k x y w top left right bottom square t (zero k) in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let top-path := ap (hom A t x) (hom A t w) u (zero x) R (absorb k x top) in
    let left-path := ap (hom A t y) (hom A t w) v (zero y) S (absorb k y left) in
    let normal := zig-zag-concat (hom A t w) (R (zero x)) (zero w) (S (zero y)) (absorb x w right) (absorb y w bottom) in
    concat (hom A t w) (R u) (S v) (S (zero y)) raw left-path =
      concat (hom A t w) (R u) (R (zero x)) (S (zero y)) top-path normal
  :=
    let D := hom A t x in
    let S := hom A t y in
    let W := hom A t w in
    let zero := zero-morphism A seg-A z zero-z t in
    let r := postcomp-is-segal A seg-A x w right t in
    let s := postcomp-is-segal A seg-A y w bottom t in
    let u := comp-is-segal A seg-A t k x (zero k) top in
    let v := comp-is-segal A seg-A t k y (zero k) left in
    let top-right := comp-is-segal A seg-A k x w top right in
    let left-bottom := comp-is-segal A seg-A k y w left bottom in
    let post-zero := comp-is-segal A seg-A t k w (zero k) in
    let a := associative-is-segal extext A seg-A t k x w (zero k) top right in
    let m := ap (hom A k w) W top-right left-bottom post-zero square in
    let b := associative-is-segal extext A seg-A t k y w (zero k) left bottom in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let top-zero := absorb k x top in
    let left-zero := absorb k y left in
    let right-zero := absorb x w right in
    let bottom-zero := absorb y w bottom in
    compare-cone-path-along-zero-absorptions W (r u) (s v) (r (zero x)) (s (zero y))
        (post-zero top-right) (post-zero left-bottom) (zero w) a m b
        (ap D W u (zero x) r top-zero) (ap S W v (zero y) s left-zero)
        right-zero bottom-zero (absorb k w top-right) (absorb k w left-bottom)
        (postcompose-zero-morphism-composite extext A seg-A z zero-z t k x w top right)
        (postcompose-zero-morphism-composite extext A seg-A z zero-z t k y w left bottom)
        (postcompose-zero-morphism-path-naturality extext A seg-A z zero-z t k w top-right left-bottom square)

#def restrict-hom-to-pullback-cone-at-zero uses (extext A seg-A z zero-z k x y w top left right bottom square)
  ( t : A)
  : let zero := zero-morphism A seg-A z zero-z t in
    let r := postcomp-is-segal A seg-A x w right t in
    let s := postcomp-is-segal A seg-A y w bottom t in
    let p := postcompose-zero-morphism extext A seg-A z zero-z t x w right in
    let q := postcompose-zero-morphism extext A seg-A z zero-z t y w bottom in
    restrict-hom-to-pullback-cone extext A seg-A k x y w top left right bottom square t (zero k) =
      (zero y , (zero x , zig-zag-concat (hom A t w) (r (zero x)) (zero w) (s (zero y)) p q))
  :=
    let zero := zero-morphism A seg-A z zero-z t in
    let r := postcomp-is-segal A seg-A x w right t in
    let s := postcomp-is-segal A seg-A y w bottom t in
    let (v , (u , raw)) := restrict-hom-to-pullback-cone extext A seg-A k x y w top left right bottom square t (zero k) in
    let absorb := postcompose-zero-morphism extext A seg-A z zero-z t in
    let normal := zig-zag-concat (hom A t w) (r (zero x)) (zero w) (s (zero y)) (absorb x w right) (absorb y w bottom) in
    path-in-homotopy-pullback-from-leg-paths (hom A t x) (hom A t y) (hom A t w) r s
      u (zero x) v (zero y) (absorb k x top) (absorb k y left) raw normal
      (restrict-hom-to-pullback-cone-at-zero-commutes t)

#end pullback-zeros
```
