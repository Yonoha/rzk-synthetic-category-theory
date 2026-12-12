# The constant square from the action of the decoded source loop

The two evaluations of the identity have the same comparison path.
Change their labels together and then use the actual marking function
on both sides. This argument keeps the decoder and its two specified
boundary computations.

```rzk
#lang rzk-1

#section constant-square-using-encoded-slide

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable x : A

#def constant-square-from-decoded-source-loop uses (funext extext A seg-A z zero-z fibers x)
  : let t := looped-object-of-recovery extext A seg-A z zero-z fibers x in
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
    let data := forward-recovered-square-data funext extext A seg-A z zero-z fibers x x x x I I I I refl in
    (concat P (D (L d)) (D (R d)) (N d) (ap T P (L d) (R d) D (second (second K))) (n d) = m d) →
    first (second (second data)) = refl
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
    let a := looped-span-apex-of-recovery extext A seg-A z zero-z fibers x x x I I in
    let Y := hom A t a in
    let W := hom A t t in
    let κ := forward-looped-recovery-comparison extext A seg-A z zero-z fibers x x x x I I I I refl in
    let post := postcomp-is-segal A seg-A a t κ t in
    let E := first (equiv-hom-mixed-span-fiber-to-simultaneous-tests extext A seg-A z zero-z fibers x x x I I t) in
    let (i , fi) := realized-first-mixed-span-boundary extext A seg-A z zero-z fibers x x x I I in
    let (j , fj) := realized-second-mixed-span-boundary extext A seg-A z zero-z fibers x x x I I in
    let q := first (actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x x x I I funext) in
    let pre := comp-is-segal A seg-A t t a h in
    let u := id-comp-is-segal A seg-A t a in
    let hh := comp-is-segal A seg-A t t t h h in
    let ν := concat P d (first B hh) e
      (rev P (first B hh) d (represented-path-of-chosen-loop-map-at-test extext A seg-A z zero-z fibers t x x I h))
      (ap W P hh h (first B) (id-comp-is-segal A seg-A t t h)) in
    let pure := first (equiv-actual-loop-span-test-to-simultaneous-boundary-cones extext A seg-A z zero-z fibers
      x x x I I t) (h , (h , q)) in
    let marked := change-cone-path-endpoints T (L d) (R d) (L e) (R e) (second (second K))
      (ap P T d e L ν) (ap P T d e R ν) in
    let read := \ (p : L e = R e) → concat P (D (L e)) (D (R e)) (N e) (ap T P (L e) (R e) D p) (n e) in
    let mark := forward-loop-recovery-agrees-with-leg-at-identity
      extext A seg-A z zero-z fibers x x x x I I I I refl x I in
    let marks := forward-looped-recovery-on-legs extext A seg-A z zero-z fibers x x x x I I I I refl in
    \ input →
      let ok := concat (D (L e) = N e) (read (second (second pure))) (read marked) (m e)
        (ap (L e = R e) (D (L e) = N e) (second (second pure)) marked read
          (chosen-loop-square-path-from-actual-identity-cone funext extext A seg-A z zero-z fibers x x x I I))
        (slide-decoded-path-comparison P T P L R D N m n d e (second (second K)) ν input) in
      constant-square-from-unit-corrected-path extext A seg-A t a i j κ q (first marks) (second marks)
        (compare-corrected-marks Y W T P post E D h (N e) mark
          (pre i) (pre j) q i j (u i) (u j) (L e) (R e) (fi t h) (fj t h) (m e) (n e) ok)

#end constant-square-using-encoded-slide
```
