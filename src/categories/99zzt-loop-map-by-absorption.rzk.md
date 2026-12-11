# The zero absorption comparison for the chosen loop map

For a specified arrow, the basepoint path in the represented loop
comparison is the inverse of the actual postcomposition absorption
path. The precomposition absorption and its comparison in the
terminal hom type cancel. This computes the loop map of Cnossen,
Definition 4.1.6 and Lemma 4.1.7, in the fixed zero-morphism model.

```rzk
#lang rzk-1

#section chosen-loop-map-zero-absorption

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variables x y : A
#variable f : hom A x y

#def chosen-loop-map-zero-comparison-is-reverse-absorption uses (extext A seg-A z zero-z fibers x y f)
  : let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let ox := O x in
    let base := zero-morphism A seg-A z zero-z ox y in
    let post-zero := comp-is-segal A seg-A ox x y (zero-morphism A seg-A z zero-z ox x) f in
    chosen-loop-map-zero-comparison extext A seg-A z zero-z fibers x y f =
      rev (hom A ox y) post-zero base (postcompose-zero-morphism extext A seg-A z zero-z ox x y f)
  :=
    let O := \ (v : A) → first (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers v) in
    let ox := O x in
    let oy := O y in
    let h := ap-hom A A O x y f in
    let terminal := second zero-z ox in
    let initial := first zero-z y in
    let u := first terminal in
    let v := first initial in
    let top := first (second zero-z oy) in
    let D := hom A ox z in
    let E := hom A z y in
    let W := hom A ox y in
    let H := postcomp-is-segal A seg-A z y v ox in
    let pre := comp-is-segal A seg-A ox z y u in
    let base := H u in
    let hc := comp-is-segal A seg-A ox oy z h top in
    let c := H hc in
    let lhs := comp-is-segal A seg-A ox oy y h (zero-morphism A seg-A z zero-z oy y) in
    let rhs := comp-is-segal A seg-A ox x y (zero-morphism A seg-A z zero-z ox x) f in
    let p := second terminal hc in
    let q := ap D W u hc H p in
    let a := associative-is-segal extext A seg-A ox oy z y h top v in
    let n := chosen-loop-zero-naturality-path extext A seg-A z zero-z fibers x y f in
    let pre-zero := precompose-zero-morphism extext A seg-A z zero-z ox oy y h in
    let post-zero := postcompose-zero-morphism extext A seg-A z zero-z ox x y f in
    let backward := rev W rhs base post-zero in
    let factor := zero-morphism-factorization A seg-A z zero-z ox y hc v in
    let paste := triple-concat W base c lhs rhs q a in
    let naturality-normalized := zig-zag-concat W lhs base rhs pre-zero post-zero in
    let back := all-elements-equal-is-contr D terminal hc u in
    let self := all-elements-equal-is-contr E initial v v in
    let ap-back := ap D W hc u H back in
    let ap-self := ap E W v v pre self in
    let factor-reduced := ap (base = base) (c = base) ap-self refl (concat W c base base ap-back)
      (ap (v = v) (base = base) self refl (ap E W v v pre)
        (all-paths-equal-is-contr E initial v v self refl)) in
    let shorten-factor := concat (base = base) (concat W base c base q factor)
      (concat W base c base q ap-back) refl
      (ap (c = base) (base = base) factor ap-back (concat W base c base q) factor-reduced)
      (rev (base = base) refl (concat W base c base q ap-back)
        (ap-of-path-in-contractible-type-composite D W terminal H u hc u refl p back)) in
    let tail := concat W c base rhs factor backward in
    let grouped := concat W base c rhs q (concat W c lhs rhs a (concat W lhs c rhs (rev W c lhs a) tail)) in
    let cancelled := concat W base c rhs q tail in
    let split := concat W base base rhs (concat W base c base q factor) backward in
    let nat-compare := zero-naturality-path-agrees-with-absorption extext A seg-A z zero-z O (identity A) x y f in
    let align := quadruple-concat (base = rhs) (paste n) (paste naturality-normalized) grouped cancelled split
      (ap (lhs = rhs) (base = rhs) n naturality-normalized paste nat-compare)
      (ap (lhs = rhs) (base = rhs) naturality-normalized (concat W lhs c rhs (rev W c lhs a) tail)
        paste (associative-concat W lhs c base rhs (rev W c lhs a) factor backward))
      (ap (c = rhs) (base = rhs) (concat W c lhs rhs a (concat W lhs c rhs (rev W c lhs a) tail)) tail
        (concat W base c rhs q) (section-preconcat W c lhs rhs a tail))
      (rev-associative-concat W base c base rhs q factor backward) in
    triple-concat (base = rhs) (paste n) split (concat W base base rhs refl backward) backward
      align
      (ap (base = base) (base = rhs) (concat W base c base q factor) refl
        (\ p' → concat W base base rhs p' backward) shorten-factor)
      (left-unit-concat W base rhs backward)

#def represented-path-of-chosen-loop-map-via-absorption uses (extext A seg-A z zero-z fibers x y f)
  : let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let W := hom A ox y in
    let base := zero-morphism A seg-A z zero-z ox y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let post := postcomp-is-segal A seg-A x y f ox in
    let post-path := ap (hom A ox x) W zx zx post (first (second (loop-square x))) in
    let absorb := rev W (post zx) base (postcompose-zero-morphism extext A seg-A z zero-z ox x y f) in
    represented-path-in-loop-square extext A seg-A z zero-z ox y oy (first (second (loop-square y)))
      (ap-hom A A O x y f) = conjugate-loop-along-path W base (post zx) absorb post-path
  :=
    let loop-square := chosen-loop-square-from-fibers extext A seg-A z zero-z fibers in
    let O := \ (v : A) → first (loop-square v) in
    let ox := O x in
    let oy := O y in
    let W := hom A ox y in
    let base := zero-morphism A seg-A z zero-z ox y in
    let zx := zero-morphism A seg-A z zero-z ox x in
    let post := postcomp-is-segal A seg-A x y f ox in
    let post-path := ap (hom A ox x) W zx zx post (first (second (loop-square x))) in
    let absorb := rev W (post zx) base (postcompose-zero-morphism extext A seg-A z zero-z ox x y f) in
    let compare := chosen-loop-map-zero-comparison extext A seg-A z zero-z fibers x y f in
    let represented := represented-path-in-loop-square extext A seg-A z zero-z ox y oy
      (first (second (loop-square y))) (ap-hom A A O x y f) in
    let conjugate := \ (p : base = post zx) → conjugate-loop-along-path W base (post zx) p post-path in
    concat (base = base) represented (conjugate compare) (conjugate absorb)
      (represented-path-of-chosen-loop-map extext A seg-A z zero-z fibers x y f)
      (ap (base = post zx) (base = base) compare absorb conjugate
        chosen-loop-map-zero-comparison-is-reverse-absorption)

#end chosen-loop-map-zero-absorption
```
