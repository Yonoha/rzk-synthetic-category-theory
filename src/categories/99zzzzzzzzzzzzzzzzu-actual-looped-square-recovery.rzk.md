# Recovering the supplied pullback completion from the actual loop equivalence

Fix a span and a pullback cocone on it. The first theorem compares
the specified normalized commutation path with the chosen mixed-fiber
path after both boundary transports. The second applies reflection to
identify the completions, including the apex, both legs, the square
and the mapping-property witness.

This is the recovery step for Cnossen, Theorem 4.2.2 (3) ⇒ (1),
with Definitions 1.3.13 and 4.1.6. The model here uses a pointed Rezk
type, chosen fibers and an equivalence of the actual loop function.
See also Lurie, Higher Algebra, §1.1.3, Proposition 1.1.3.4.

```rzk
#lang rzk-1

#section recover-actual-pullback

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable rezk-A : is-rezk A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A (first rezk-A) z zero-z
#variable loop-equiv : is-equiv A A
  (\ (u : A) → first (chosen-loop-square-from-fibers extext A (first rezk-A) z zero-z fibers u))
#variables x y w v : A
#variable f : hom A x y
#variable g : hom A x w
#variable r : hom A y v
#variable s : hom A w v
#variable p : comp-is-segal A (first rezk-A) x y v f r =
  comp-is-segal A (first rezk-A) x w v g s
#variable universal : has-pullback-hom-mapping-property extext A (first rezk-A) x y w v f g r s p

#def normalized-supplied-looped-square-equals-chosen
  uses (funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  : let seg-A := first rezk-A in
    let chosen := actual-chosen-loop-span-pullback extext A seg-A z zero-z fibers x y w f g funext in
    let norm := normalized-supplied-looped-pullback-cocone
      extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal in
    first norm = first chosen
  :=
    normalized-square-equality-from-constant
      funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal
      (forward-recovered-square-at-constant funext extext A (first rezk-A) z zero-z fibers x)

#def chosen-pullback-completion-equals-supplied
  uses (funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal)
  : let seg-A := first rezk-A in
    let (v0 , (_ , (c0 , (_ , proof0)))) :=
      chosen-span-pullback-completion-from-loop-equivalence funext extext A seg-A z zero-z fibers loop-equiv x y w f g in
    (v0 , (c0 , proof0)) =_{actual-pullback-completion-type A seg-A extext x y w f g}
      (v , ((s , (r , p)) , universal))
  :=
    eq-actual-completions-from-normalized-looped-square-path
      funext extext A rezk-A z zero-z fibers loop-equiv x y w v f g r s p universal
      normalized-supplied-looped-square-equals-chosen

#end recover-actual-pullback
```
