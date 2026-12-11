# Reassociation of the actual represented-loop comparison

```rzk
#lang rzk-1

#section sandwiched-loop-comparison

#variable W : U
#variables a b c d : W
#variable p : a = b
#variable q : b = c
#variable r : c = d
#variable l : c = c
#variable e : d = d
#variable commute : concat W c c d l r = concat W c d d r e

#def sandwiched-loop-comparison
  uses (W a b c d p q r l e commute)
  : let T := \ (s : c = c) → conjugate-loop-along-path W a b p (conjugate-loop-along-path W b c q s) in
    T l = conjugate-loop-along-path W a d (triple-concat W a b c d p q r) e
  :=
    let T := \ (s : c = c) → conjugate-loop-along-path W a b p (conjugate-loop-along-path W b c q s) in
    let v := conjugate-loop-along-path W c d r e in
    let C := a = a in
    let goal := conjugate-loop-along-path W a d (triple-concat W a b c d p q r) e in
    concat C (T l) (T v) goal
      (ap (c = c) C l v T (conjugate-loop-commuting-path W c d r l e commute))
      (right-associated-three-conjugations W a b c d p q r e)

#def sandwiched-comparison-reassociates
  uses (W a b c d p q r l e commute)
  : let span := concat W a b c p q in
    let all := triple-concat W a b c d p q r in
    let T := \ (s : c = c) → conjugate-loop-along-path W a b p (conjugate-loop-along-path W b c q s) in
    let G := conjugate-loop-along-path W a c span in
    let K := conjugate-loop-along-path W a d all in
    sandwiched-loop-comparison =
      concat (a = a) (T l) (G l) (K e)
        (conjugate-loop-along-concatenation W a b c p q l)
        (conjugated-action-from-naturality-equation W a c d l e r span all
          (associative-concat W a b c d p q r) commute)
  :=
    let C := a = a in
    let D := c = c in
    let span := concat W a b c p q in
    let near := concat W a c d span r in
    let all := triple-concat W a b c d p q r in
    let v := conjugate-loop-along-path W c d r e in
    let T := \ (s : D) → conjugate-loop-along-path W a b p (conjugate-loop-along-path W b c q s) in
    let G := conjugate-loop-along-path W a c span in
    let K := \ (t : a = d) → conjugate-loop-along-path W a d t e in
    let eta := conjugate-loop-along-concatenation W a b c p q in
    let edge := conjugate-loop-commuting-path W c d r l e commute in
    let f := ap D C l v T edge in
    let g := ap D C l v G edge in
    let h := conjugate-loop-along-concatenation W a c d span r e in
    let j := ap (a = d) C near all K (associative-concat W a b c d p q r) in
    let right := right-associated-three-conjugations W a b c d p q r e in
    let left := left-associated-three-conjugations W a b c d p q r e in
    let tail := concat C (G v) (K near) (K all) h j in
    let norm0 := concat C (T l) (T v) (K all) f right in
    let norm1 := concat C (T l) (T v) (K all) f left in
    let norm2 := concat C (T l) (G v) (K all)
      (concat C (T l) (T v) (G v) f (eta v)) tail in
    let norm3 := concat C (T l) (G v) (K all)
      (concat C (T l) (G l) (G v) (eta l) g) tail in
    let norm4 := concat C (T l) (G l) (K all) (eta l)
      (conjugated-action-from-naturality-equation W a c d l e r span all
        (associative-concat W a b c d p q r) commute) in
    quadruple-concat (T l = K all) norm0 norm1 norm2 norm3 norm4
      (ap (T v = K all) (T l = K all) right left (concat C (T l) (T v) (K all) f)
        (rev (T v = K all) left right (three-conjugations-cohere W a b c d p q r e)))
      (rev-associative-concat C (T l) (T v) (G v) (K all) f (eta v) tail)
      (ap (T l = G v) (T l = K all)
        (concat C (T l) (T v) (G v) f (eta v))
        (concat C (T l) (G l) (G v) (eta l) g)
        (\ k → concat C (T l) (G v) (K all) k tail)
        (nat-htpy D C T G eta l v edge))
      (associative-concat C (T l) (G l) (G v) (K all) (eta l) g tail)

#end sandwiched-loop-comparison
```
