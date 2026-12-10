# Naturality of the Segal associator

The image of a tetrahedron on a fixed spine still has that image
spine. Its two inner face paths are computed using naturality of the
composition comparison for an actual triangle. Reassociating those
paths identifies the actual target associator with the two bracketing
comparisons and the image of the source associator. This is the
associativity coherence for the representable restriction comparison
in Cnossen, *Stable Homotopy Theory and Higher Algebra*, Exercise
1.3.11 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def ap-zig-zag-concat
  ( H K : U)
  ( a b c : H)
  ( F : H → K)
  ( p : a = b)
  ( q : c = b)
  : ap H K a c F (zig-zag-concat H a b c p q) =
      zig-zag-concat K (F a) (F b) (F c) (ap H K a b F p) (ap H K c b F q)
  :=
    let image-p := ap H K a b F p in
    let reverse-image-q := ap H K b c F (rev H c b q) in
    concat (F a = F c)
      (ap H K a c F (zig-zag-concat H a b c p q))
      (concat K (F a) (F b) (F c) image-p reverse-image-q)
      (zig-zag-concat K (F a) (F b) (F c) image-p (ap H K c b F q))
      (ap-concat H K a b c F p (rev H c b q))
      (ap (F b = F c) (F a = F c) reverse-image-q (rev K (F c) (F b) (ap H K c b F q))
        (concat K (F a) (F b) (F c) image-p)
        (ap-rev H K c b F q))

#def zig-zag-concat-with-input-comparisons
  ( H : U)
  ( a b c d e : H)
  ( l : a = b)
  ( p : b = c)
  ( q : d = c)
  ( r : e = d)
  : zig-zag-concat H a c e (concat H a b c l p) (concat H e d c r q) =
      triple-concat H a b d e l (zig-zag-concat H b c d p q) (rev H e d r)
  :=
    let lp := concat H a b c l p in
    let reverse-q := rev H d c q in
    let reverse-r := rev H e d r in
    let reverse-rq := rev H e c (concat H e d c r q) in
    let reversed := concat H c d e reverse-q reverse-r in
    triple-concat (a = e)
      (concat H a c e lp reverse-rq)
      (concat H a c e lp reversed)
      (concat H a b e l (concat H b c e p reversed))
      (triple-concat H a b d e l (zig-zag-concat H b c d p q) reverse-r)
      (ap (c = e) (a = e) reverse-rq reversed (concat H a c e lp) (rev-concat H e d c r q))
      (associative-concat H a b c e l p reversed)
      (ap (b = e) (a = e)
        (concat H b c e p reversed)
        (concat H b d e (zig-zag-concat H b c d p q) reverse-r)
        (concat H a b e l)
        (rev-associative-concat H b c d e p reverse-q reverse-r))

#def reassociate-whiskered-triple-concat
  ( H : U)
  ( a b c d e f : H)
  ( p : a = b)
  ( q : b = c)
  ( r : c = d)
  ( s : d = e)
  ( t : e = f)
  : triple-concat H a b e f p (triple-concat H b c d e q r s) t =
      triple-concat H a c d f (concat H a b c p q) r (concat H d e f s t)
  :=
    let rs := concat H c d e r s in
    let st := concat H d e f s t in
    let rst := concat H c d f r st in
    triple-concat (a = f)
      (concat H a b f p (concat H b e f (concat H b c e q rs) t))
      (concat H a b f p (concat H b c f q (concat H c e f rs t)))
      (concat H a b f p (concat H b c f q rst))
      (concat H a c f (concat H a b c p q) rst)
      (ap (b = f) (a = f)
        (concat H b e f (concat H b c e q rs) t)
        (concat H b c f q (concat H c e f rs t))
        (concat H a b f p)
        (associative-concat H b c e f q rs t))
      (ap (c = f) (a = f) (concat H c e f rs t) rst
        (\ u → concat H a b f p (concat H b c f q u))
        (associative-concat H c d e f r s t))
      (rev-associative-concat H a b c f p q rst)

#def whiskered-zig-zag-comparison
  ( H : U)
  ( a b c d e f g : H)
  ( l0 : a = b)
  ( l1 : b = c)
  ( l2 : c = d)
  ( r2 : e = d)
  ( r1 : f = e)
  ( r0 : g = f)
  : triple-concat H a b f g l0
      (zig-zag-concat H b d f (concat H b c d l1 l2) (concat H f e d r1 r2))
      (rev H g f r0) =
    triple-concat H a c e g (concat H a b c l0 l1)
      (zig-zag-concat H c d e l2 r2) (rev H g e (concat H g f e r0 r1))
  :=
    let raw := zig-zag-concat H b d f (concat H b c d l1 l2) (concat H f e d r1 r2) in
    let middle := zig-zag-concat H c d e l2 r2 in
    let s := rev H f e r1 in
    let t := rev H g f r0 in
    let simplified := triple-concat H b c e f l1 middle s in
    let left := concat H a b c l0 l1 in
    let reverse-right := rev H g e (concat H g f e r0 r1) in
    triple-concat (a = g)
      (triple-concat H a b f g l0 raw t)
      (triple-concat H a b f g l0 simplified t)
      (triple-concat H a c e g left middle (concat H e f g s t))
      (triple-concat H a c e g left middle reverse-right)
      (ap (b = f) (a = g) raw simplified (\ u → triple-concat H a b f g l0 u t)
        (zig-zag-concat-with-input-comparisons H b c d e f l1 l2 r2 r1))
      (reassociate-whiskered-triple-concat H a b c e f g l0 l1 middle s t)
      (ap (e = g) (a = g) (concat H e f g s t) reverse-right
        (triple-concat H a c e g left middle)
        (rev (e = g) reverse-right (concat H e f g s t) (rev-concat H g f e r0 r1)))

#section segal-associator-naturality

#variable extext : ExtExt
#variables A B : U
#variable seg-A : is-segal A
#variable seg-B : is-segal B
#variable F : A → B
#variables w x y z : A
#variable f : hom A w x
#variable g : hom A x y
#variable h : hom A y z

#def segal-associator-naturality
  uses (extext A B seg-A seg-B F w x y z f g h)
  : let image-f := ap-hom A B F w x f in
    let image-g := ap-hom A B F x y g in
    let image-h := ap-hom A B F y z h in
    let fg := comp-is-segal A seg-A w x y f g in
    let gh := comp-is-segal A seg-A x y z g h in
    let left := spine-left-bracketing A seg-A w x y z f g h in
    let right := spine-right-bracketing A seg-A w x y z f g h in
    let image := ap-hom A B F w z in
    let H := hom B (F w) (F z) in
    let target-fg := comp-is-segal B seg-B (F w) (F x) (F y) image-f image-g in
    let target-gh := comp-is-segal B seg-B (F x) (F y) (F z) image-g image-h in
    let target-left := comp-is-segal B seg-B (F w) (F y) (F z) target-fg image-h in
    let target-right := comp-is-segal B seg-B (F w) (F x) (F z) image-f target-gh in
    let middle-left := comp-is-segal B seg-B (F w) (F y) (F z) (ap-hom A B F w y fg) image-h in
    let middle-right := comp-is-segal B seg-B (F w) (F x) (F z) image-f (ap-hom A B F x z gh) in
    let left-comparison := concat H target-left middle-left (image left)
      (ap (hom B (F w) (F y)) H target-fg (ap-hom A B F w y fg)
        (\ u → comp-is-segal B seg-B (F w) (F y) (F z) u image-h)
        (ap-hom-pullback-cone-composition A B seg-A seg-B F w x y f g))
      (ap-hom-pullback-cone-composition A B seg-A seg-B F w y z fg h) in
    let right-comparison := concat H target-right middle-right (image right)
      (ap (hom B (F x) (F z)) H target-gh (ap-hom A B F x z gh)
        (\ v → comp-is-segal B seg-B (F w) (F x) (F z) image-f v)
        (ap-hom-pullback-cone-composition A B seg-A seg-B F x y z g h))
      (ap-hom-pullback-cone-composition A B seg-A seg-B F w x z f gh) in
    associative-is-segal extext B seg-B (F w) (F x) (F y) (F z) image-f image-g image-h =
      triple-concat H target-left (image left) (image right) target-right
        left-comparison (ap (hom A w z) H left right image (associative-is-segal extext A seg-A w x y z f g h))
        (rev H target-right (image right) right-comparison)
  :=
    let Fw := F w in
    let Fx := F x in
    let Fy := F y in
    let Fz := F z in
    let image-f := ap-hom A B F w x f in
    let image-g := ap-hom A B F x y g in
    let image-h := ap-hom A B F y z h in
    let fg := comp-is-segal A seg-A w x y f g in
    let gh := comp-is-segal A seg-A x y z g h in
    let source := hom A w z in
    let H := hom B Fw Fz in
    let image := ap-hom A B F w z in
    let left := spine-left-bracketing A seg-A w x y z f g h in
    let right := spine-right-bracketing A seg-A w x y z f g h in
    let long := triple-comp-is-segal extext A seg-A w x y z f g h in
    let T := tetrahedron-associative-is-segal extext A seg-A w x y z f g h in
    let image-T : tetrahedra-on-spine B Fw Fx Fy Fz image-f image-g image-h := \ p → F (T p) in
    let p-left := left-associative-is-segal extext A seg-A w x y z f g h in
    let p-right := right-associative-is-segal extext A seg-A w x y z f g h in
    let target-fg := comp-is-segal B seg-B Fw Fx Fy image-f image-g in
    let target-gh := comp-is-segal B seg-B Fx Fy Fz image-g image-h in
    let image-fg := ap-hom A B F w y fg in
    let image-gh := ap-hom A B F x z gh in
    let post := \ (u : hom B Fw Fy) → comp-is-segal B seg-B Fw Fy Fz u image-h in
    let pre := \ (v : hom B Fx Fz) → comp-is-segal B seg-B Fw Fx Fz image-f v in
    let a := post target-fg in
    let b := post image-fg in
    let c := image left in
    let d := image long in
    let e := image right in
    let s := pre image-gh in
    let t := pre target-gh in
    let left-loop := ap-hom-pullback-cone-composition A B seg-A seg-B F w x y f g in
    let right-loop := ap-hom-pullback-cone-composition A B seg-A seg-B F x y z g h in
    let l0 := ap (hom B Fw Fy) H target-fg image-fg post left-loop in
    let r0 := ap (hom B Fx Fz) H target-gh image-gh pre right-loop in
    let l1 := ap-hom-pullback-cone-composition A B seg-A seg-B F w y z fg h in
    let r1 := ap-hom-pullback-cone-composition A B seg-A seg-B F w x z f gh in
    let l2 := ap source H left long image p-left in
    let r2 := ap source H right long image p-right in
    let target-left-face := uniqueness-comp-is-segal B seg-B Fw Fy Fz image-fg image-h d
      (\ (p , q) → image-T ((p , p) , q)) in
    let target-right-face := uniqueness-comp-is-segal B seg-B Fw Fx Fz image-f image-gh d
      (\ (p , q) → image-T ((p , q) , q)) in
    let reverse-r0 := ap (hom B Fx Fz) H image-gh target-gh pre
      (rev (hom B Fx Fz) target-gh image-gh right-loop) in
    let target-path := associative-is-segal extext B seg-B Fw Fx Fy Fz image-f image-g image-h in
    let from-faces := associativity-path-from-tetrahedron B seg-B Fw Fx Fy Fz image-f image-g image-h image-T in
    let middle : (b = d) → (s = d) → (b = s) := \ left-face right-face →
      zig-zag-concat H b d s left-face right-face in
    let assemble : (b = d) → (s = d) → (s = t) → (a = t) := \ left-face right-face end-path →
      triple-concat H a b s t l0 (middle left-face right-face) end-path in
    let left-face-naturality := naturality-uniqueness-comp-is-segal A B seg-A seg-B F w y z fg h long
      (left-witness-associative-is-segal extext A seg-A w x y z f g h) in
    let right-face-naturality := naturality-uniqueness-comp-is-segal A B seg-A seg-B F w x z f gh long
      (right-witness-associative-is-segal extext A seg-A w x y z f g h) in
    let left-face := concat H b c d l1 l2 in
    let right-face := concat H s e d r1 r2 in
    let right-end := rev H t s r0 in
    let reassigned := assemble left-face right-face right-end in
    let P := a = t in
    let reassign-faces :=
      triple-concat P from-faces (assemble left-face target-right-face reverse-r0)
        (assemble left-face right-face reverse-r0) reassigned
        (ap (b = d) P target-left-face left-face (\ q → assemble q target-right-face reverse-r0)
          left-face-naturality)
        (ap (s = d) P target-right-face right-face (\ q → assemble left-face q reverse-r0)
          right-face-naturality)
        (ap (s = t) P reverse-r0 right-end (assemble left-face right-face)
          (ap-rev (hom B Fx Fz) H target-gh image-gh pre right-loop)) in
    let left-comparison := concat H a b c l0 l1 in
    let right-comparison := concat H t s e r0 r1 in
    let middle-image := zig-zag-concat H c d e l2 r2 in
    let source-assoc-image := ap source H left right image (associative-is-segal extext A seg-A w x y z f g h) in
    quadruple-concat P target-path from-faces reassigned
      (triple-concat H a c e t left-comparison middle-image (rev H t e right-comparison))
      (triple-concat H a c e t left-comparison source-assoc-image (rev H t e right-comparison))
      (rev P from-faces target-path
        (eq-associativity-path-from-tetrahedron B seg-B Fw Fx Fy Fz image-f image-g image-h extext image-T))
      reassign-faces
      (whiskered-zig-zag-comparison H a b c d e s t l0 l1 l2 r2 r1 r0)
      (ap (c = e) P middle-image source-assoc-image
        (\ q → triple-concat H a c e t left-comparison q (rev H t e right-comparison))
        (rev (c = e) source-assoc-image middle-image
          (ap-zig-zag-concat source H left long right image p-left p-right)))

#end segal-associator-naturality
```
