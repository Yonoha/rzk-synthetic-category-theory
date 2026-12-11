# Coherence of actual conjugation under three point changes

```rzk
#lang rzk-1

#section ordered-conjugation-coherence

#variables W : U
#variables a b c d : W
#variable p : a = b
#variable q : b = c
#variable r : c = d
#variable ell : d = d

#def left-associated-three-conjugations uses (W a b c d p q r ell)
  : let x := conjugate-loop-along-path W c d r ell in
    let y := conjugate-loop-along-path W b c q x in
    let all := triple-concat W a b c d p q r in
    conjugate-loop-along-path W a b p y = conjugate-loop-along-path W a d all ell
  :=
    let u := concat W a b c p q in
    let v := concat W a c d u r in
    let all := triple-concat W a b c d p q r in
    let x := conjugate-loop-along-path W c d r ell in
    let y := conjugate-loop-along-path W b c q x in
    let C := a = a in
    let middle := conjugate-loop-along-path W a c u x in
    let action := \ (e : a = d) → conjugate-loop-along-path W a d e ell in
    triple-concat C (conjugate-loop-along-path W a b p y) middle (action v) (action all)
      (conjugate-loop-along-concatenation W a b c p q x)
      (conjugate-loop-along-concatenation W a c d u r ell)
      (ap (a = d) C v all action (associative-concat W a b c d p q r))

#def right-associated-three-conjugations uses (W a b c d p q r ell)
  : let x := conjugate-loop-along-path W c d r ell in
    let y := conjugate-loop-along-path W b c q x in
    let all := triple-concat W a b c d p q r in
    conjugate-loop-along-path W a b p y = conjugate-loop-along-path W a d all ell
  :=
    let u := concat W b c d q r in
    let x := conjugate-loop-along-path W c d r ell in
    let y := conjugate-loop-along-path W b c q x in
    let v := conjugate-loop-along-path W b d u ell in
    let K := conjugate-loop-along-path W a b p in
    concat (a = a) (K y) (K v) (conjugate-loop-along-path W a d (concat W a b d p u) ell)
      (ap (b = b) (a = a) y v K (conjugate-loop-along-concatenation W b c d q r ell))
      (conjugate-loop-along-concatenation W a b d p u ell)

#end ordered-conjugation-coherence

#def left-unit-simplicial-conjugation-square
  ( W : U)
  ( x y : W)
  ( w : x = y)
  : let P := x = y in
    let S := concat W x x y refl in
    let u := left-unit-concat W x y in
    let s := u (S w) in
    let t := ap P P (S w) w S (u w) in
    s = t
  :=
    ind-path W x
      (\ y' w' → let P := x = y' in let S := concat W x x y' refl in
        let u := left-unit-concat W x y' in
        u (S w') = ap P P (S w') w' S (u w'))
      refl y w

#def three-conjugations-at-unit
  ( W : U)
  ( x : W)
  ( ell : x = x)
  : left-associated-three-conjugations W x x x x refl refl refl ell =
    right-associated-three-conjugations W x x x x refl refl refl ell
  :=
    let P := x = x in
    let S := concat W x x x refl in
    let u := left-unit-concat W x x in
    let v := ap P P (S ell) ell S (u ell) in
    let K := \ (t : S (S ell) = S ell) →
      concat P (S (S (S ell))) (S (S ell)) (S ell)
        (ap P P (S (S ell)) (S ell) S t) v in
    ap (S (S ell) = S ell) (S (S (S ell)) = S ell) (u (S ell)) v K
      (left-unit-simplicial-conjugation-square W x x ell)

#def three-conjugations-cohere
  ( W : U)
  ( a b c d : W)
  ( p : a = b)
  ( q : b = c)
  ( r : c = d)
  ( ell : d = d)
  : left-associated-three-conjugations W a b c d p q r ell =
    right-associated-three-conjugations W a b c d p q r ell
  :=
    let coherence := \ (b' c' d' : W) (p' : a = b') (q' : b' = c') (r' : c' = d') (e : d' = d') →
      left-associated-three-conjugations W a b' c' d' p' q' r' e =
        right-associated-three-conjugations W a b' c' d' p' q' r' e in
    ind-path W a
      (\ b' p' → (c' d' : W) → (q' : b' = c') → (r' : c' = d') → (e : d' = d') →
        coherence b' c' d' p' q' r' e)
      (\ c' d' q' r' e → ind-path W a
        (\ c'' q'' → (d'' : W) → (r'' : c'' = d'') → (e' : d'' = d'') →
          coherence a c'' d'' refl q'' r'' e')
        (\ d'' r'' e' → ind-path W a
          (\ d''' r''' → (e'' : d''' = d''') → coherence a a d''' refl refl r''' e'')
          (three-conjugations-at-unit W a) d'' r'' e')
        c' q' d' r' e)
      b p c d q r ell
```
