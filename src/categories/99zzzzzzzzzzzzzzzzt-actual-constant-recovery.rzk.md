# Computing forward recovery on the reflexive square

The decoder comparison acts on the simultaneous test before the two
boundary equations are applied. The common factor on the diagonal
computes the image of the source path. Its two endpoint computations
give exactly the specified marks.

```rzk
#lang rzk-1

#section actual-constant-recovery

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable x : A

#def forward-recovered-square-at-constant uses (funext extext A seg-A z zero-z fibers x)
  : forward-recovered-square-comparison-family funext extext A seg-A z zero-z fibers x
      (directed-square-constant-at-source A x)
  :=
    let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
    let I := id-hom A x in
    let h := id-hom A t in
    let X := hom A t x in
    let o := zero-morphism A seg-A z zero-z t x in
    let P := o = o in
    let F := postcomp-is-segal A seg-A x x I t in
    let c := postcompose-zero-morphism extext A seg-A z zero-z t x x I in
    let b := rev X (F o) o c in
    let T := simultaneous-pointed-fiber X X X F F o o in
    let L := first-simultaneous-loop-boundary X X X F F o o o c c in
    let R := second-simultaneous-loop-boundary X X X F F o o o c c in
    let D := forward-recovered-loop-of-simultaneous-test extext A seg-A z zero-z x x x x I I I I refl t in
    let inv := rev X (F o) (F o) in
    let conj := conjugate-loop-along-path X o (F o) b in
    let N := \ (l : P) → conj (inv (ap X X o o F l)) in
    let B := equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x in
    let e := first B h in
    let K := source-loop-to-simultaneous-boundary-cone X X X F F o o o c c e in
    let d := first K in
    let norm := forward-recovered-loop-of-zero-leg-loops extext A seg-A z zero-z x x x x I I I I refl t in
    let r0 := conj refl in
    let cancel := conjugate-reflexive-loop X o (F o) b in
    let m := \ (l : P) →
      concat P (D (L l)) (concat X o o o (N l) r0) (N l)
        (norm l refl) (concat-eq-right X o o o (N l) r0 refl cancel) in
    let n := \ (l : P) →
      let j := ap X X o o F (rev X o o l) in
      let k := inv (ap X X o o F l) in
      let p := conj j in
      quadruple-concat P (D (R l)) (concat X o o o r0 p) (concat X o o o refl p) p (N l)
        (norm refl (rev X o o l))
        (concat-eq-left X o o o r0 refl cancel p) (left-unit-concat X o o p)
        (ap (F o = F o) P j k conj (ap-rev X X o o F l)) in
    let sq := comp-is-segal A seg-A x x x I I in
    let G := postcomp-is-segal A seg-A x x sq t in
    let g := \ (i : X) → associative-is-segal extext A seg-A t x x x i I I in
    let E := \ (i : X) → diagonal-evaluation X X F (F i) o o (G i) o o (g i) c c in
    let old := \ (i : X) (u v : F i = o) → D (i , (u , v)) in
    let rest := restrict-hom-to-pullback-cone extext A seg-A x x x x I I I I refl t in
    let close := \ (k : F o = F o) → concat X o (F o) o (concat X o (F o) (F o) b k) c in
    let compare := \ (i : X) (u v : F i = o) →
      let w := simultaneous-zero-test-to-cocone-path X X X X F F F F o o rest
        (\ _ → refl) (\ _ → refl) (i , (u , v)) in
      let w' := change-cone-path-endpoints X (F (F i)) (F (F i)) (F o) (F o)
        (diagonal-raw X (F (F i)) (G i) (g i)) (ap X X (F i) o F u) (ap X X (F i) o F v) in
      ap (F o = F o) P w w' close
        (forward-simultaneous-fiber-to-base-path-computation X X X X F F rest i o o u v) in
    let factor := rev X o o d in
    let add := \ (i : X) (u : F i = o) → concat X (F i) o o u factor in
    let diag := \ (i : X) (u : F i = o) →
      diagonal-evaluation-at-factor X X F (F i) o o (G i) o o (g i) c c u d in
    let H := \ (i : X) (u : F i = o) →
      concat P (old i u (add i u)) (E i u (add i u)) (N d) (compare i u (add i u)) (diag i u) in
    let j := postcompose-zero-morphism extext A seg-A z zero-z t x x sq in
    let absorption := postcompose-zero-morphism-composite extext A seg-A z zero-z t x x x I I in
    let both := both-marks-after-diagonal-absorption X X F o d (F o) c (G o) o (g o) c j absorption in
    let raw := diagonal-raw X (F (F o)) (G o) (g o) in
    let i := ap X X (F o) o F c in
    let abs := restrict-hom-to-pullback-cone-at-zero-commutes extext A seg-A z zero-z x x x x I I I I refl t in
    let base := normalized-cone-path-from-absorption-square X (F (F o)) (F (F o)) (F o) (F o) o raw i i c c abs in
    let arm := normalized-cone-loop-after-leg-loops X X X F F (F o) o (F o) o o c c c c raw base in
    let u := concat X (F o) o o c d in
    let v := add o u in
    let q := rev (F o = o) v c (retraction-postconcat X (F o) o o d c) in
    let img := ap X X o o F factor in
    let p := conj img in
    let left := transfer-first-boundary (F o = o) P (old o u) (E o u) (compare o u)
      c v q (concat X o o o (N d) r0) (N d) (diag o u) (arm d refl)
      (concat-eq-right X o o o (N d) r0 refl cancel) (first both) in
    let right := transfer-second-boundary P (D (R d)) (E o c (add o c)) (concat X o o o r0 p) (N d)
      (compare o c (add o c)) (diag o c) (arm refl factor)
      (triple-concat P (concat X o o o r0 p) (concat X o o o refl p) p (N d)
        (concat-eq-left X o o o r0 refl cancel p) (left-unit-concat X o o p)
        (ap (F o = F o) P img (inv (ap X X o o F d)) conj (ap-rev X X o o F d))) (second both) in
    let via := decoded-source-loop-via-diagonal X X F o o c e P D (N d) H in
    let w := concat P (D (L d)) (old o u v) (N d) (ap (F o = o) P c v (old o u) q) (H o u) in
    let eq := decoded-path-from-boundary-computations P (D (L d)) (D (R d)) (N d)
      (ap T P (L d) (R d) D (second (second K))) (H o c) (n d) (m d) w via right left in
    constant-test-by-reflexive-commutation funext extext A seg-A z zero-z fibers x
      (constant-square-from-decoded-source-loop funext extext A seg-A z zero-z fibers x eq)

#end actual-constant-recovery
```
