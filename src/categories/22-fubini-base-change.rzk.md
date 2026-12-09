# Reindexing the Fubini comparison

For $g:B'\to B$, use the pullback family $b'\mapsto P(g(b'))$.
Its total type maps to the original by $(b',z)\mapsto(g(b'),z)$,
and the square of projections commutes strictly. The second square
maps both bases to the terminal type, with identity on the terminal type.

The cartesian statement compares the two maps from the iterated limit
over the original base to the direct limit of the pulled-back diagram.
The cocartesian statement compares the maps from the iterated colimit
of the pulled-back diagram to the direct colimit over the original
total type. In each case the upper square gives a Beck–Chevalley
isomorphism. The lower square supplies the map on (co)limits induced
by $g$. It is defined for an arbitrary $g$.

Chosen (co)limits of diagrams on each base and total type provide
choices on the corresponding terminal comma types. Inserting identity
arrows on the terminal point gives an initial and final map. Choices
for fiber diagrams provide the choices for the projection comma
types, using cartesian or cocartesian lifts. Thus the endpoints of the
two pastings compute to the indicated iterated and direct (co)limits.

```rzk
#lang rzk-1

#def terminal-comma-limit
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A C : U)
  ( seg-C : is-segal C)
  ( chosen : (F : A → C) → limit A C F)
  ( F : A → C)
  ( b : Unit)
  : limit (comma-under A Unit (to-unit A) b) C (right-kan-comma-diagram A Unit C (to-unit A) F b)
  :=
    ind-unit
      (\ u → limit (comma-under A Unit (to-unit A) u) C
        (right-kan-comma-diagram A Unit C (to-unit A) F u))
      (limit-from-restriction-is-initial extext A (comma-under A Unit (to-unit A) unit) C seg-C
        (\ a → (a , id-hom Unit unit)) (right-kan-comma-diagram A Unit C (to-unit A) F unit)
        (\ D _ → is-equiv-restrict-to-unit-comma-identities funext extext A D) (chosen F))
      b

#def terminal-comma-colimit
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A C : U)
  ( seg-C : is-segal C)
  ( chosen : (F : A → C) → colimit A C F)
  ( F : A → C)
  ( b : Unit)
  : colimit (comma-over A Unit (to-unit A) b) C (left-kan-comma-diagram A Unit C (to-unit A) F b)
  :=
    ind-unit
      (\ u → colimit (comma-over A Unit (to-unit A) u) C
        (left-kan-comma-diagram A Unit C (to-unit A) F u))
      (colimit-from-restriction-is-final extext A (comma-over A Unit (to-unit A) unit) C seg-C
        (\ a → (a , id-hom Unit unit)) (left-kan-comma-diagram A Unit C (to-unit A) F unit)
        (\ D _ → is-equiv-restrict-to-unit-comma-identities funext extext A D) (chosen F))
      b

#section fubini-reindexing

#variables B B' C : U
#variable P : B → U
#variable g : B' → B
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-C : is-segal C
#variable inner-P : is-inner-family B P
#variable seg-B' : is-segal B'

#def fubini-pulled-family uses (B P g) : B' → U := \ b' → P (g b')

#def fubini-total : U := total-type B P

#def fubini-pulled-total uses (B B' P g) : U := total-type B' fubini-pulled-family

#def fubini-total-map uses (B B' P g) : fubini-pulled-total → fubini-total
  := pulled-family-total-map B B' P g

#def fubini-pulled-inner uses (B B' P g inner-P seg-B')
  : is-inner-family B' fubini-pulled-family
  := is-inner-family-substitution B B' P inner-P g seg-B'

#variable cartesian-P : has-cartesian-lifts B P
#variable base-limits : (F : B → C) → limit B C F
#variable pulled-base-limits : (F : B' → C) → limit B' C F
#variable fiber-limits : (F : fubini-total → C) → (b : B) → limit (P b) C (\ x → F (b , x))
#variable pulled-fiber-limits : (F : fubini-pulled-total → C) → (b' : B') →
  limit (fubini-pulled-family b') C (\ x → F (b' , x))
#variable total-limits : (F : fubini-total → C) → limit fubini-total C F
#variable pulled-total-limits : (F : fubini-pulled-total → C) → limit fubini-pulled-total C F

#def fubini-limit-on-projection uses (B P funext extext seg-C inner-P cartesian-P fiber-limits)
  ( F : fubini-total → C)
  ( b : B)
  : limit (comma-under fubini-total B (projection-total-type B P) b) C
      (right-kan-comma-diagram fubini-total B C (projection-total-type B P) F b)
  := comma-limit-from-fiber-limit B C P inner-P seg-C funext extext cartesian-P F b (fiber-limits F b)

#def fubini-limit-on-pulled-projection
  uses (B B' P g funext extext seg-C inner-P seg-B' cartesian-P pulled-fiber-limits)
  ( F : fubini-pulled-total → C)
  ( b' : B')
  : limit (comma-under fubini-pulled-total B' (projection-total-type B' fubini-pulled-family) b') C
      (right-kan-comma-diagram fubini-pulled-total B' C (projection-total-type B' fubini-pulled-family) F b')
  := comma-limit-from-fiber-limit B' C fubini-pulled-family fubini-pulled-inner seg-C funext extext
      (has-cartesian-lifts-substitution B B' P cartesian-P g) F b' (pulled-fiber-limits F b')

#def fubini-limit-reindexing-source uses (B P base-limits fiber-limits)
  : (fubini-total → C) → C
  := \ F → iterated-limit B C P base-limits fiber-limits F

#def fubini-limit-reindexing-target uses (B B' P g pulled-total-limits)
  : (fubini-total → C) → C
  := \ F → chosen-limit-functor fubini-pulled-total C pulled-total-limits (\ x → F (fubini-total-map x))

#def fubini-limit-reindexing-outer
  uses (B B' P g funext extext seg-C inner-P cartesian-P base-limits fiber-limits total-limits pulled-total-limits)
  : hom ((fubini-total → C) → C) fubini-limit-reindexing-source fubini-limit-reindexing-target
  :=
    \ t F → right-vertical-outer-pasting fubini-total fubini-pulled-total B B' Unit Unit C
      (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
      (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
      funext seg-C (is-segal-base-is-inner B P inner-P)
      (is-segal-Unit extext) (is-segal-Unit extext)
      fubini-limit-on-projection
      (terminal-comma-limit funext extext B C seg-C base-limits)
      (terminal-comma-limit funext extext fubini-total C seg-C total-limits)
      (terminal-comma-limit funext extext fubini-pulled-total C seg-C pulled-total-limits) t F unit

#def fubini-limit-reindexing-inner
  uses (B B' P g funext extext seg-C inner-P seg-B' cartesian-P base-limits pulled-base-limits fiber-limits pulled-fiber-limits pulled-total-limits)
  : hom ((fubini-total → C) → C) fubini-limit-reindexing-source fubini-limit-reindexing-target
  :=
    \ t F → right-vertical-inner-pasting fubini-total fubini-pulled-total B B' Unit Unit C
      (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
      (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
      funext seg-C seg-B' (is-segal-Unit extext)
      fubini-limit-on-projection
      fubini-limit-on-pulled-projection
      (terminal-comma-limit funext extext B C seg-C base-limits)
      (terminal-comma-limit funext extext B' C seg-C pulled-base-limits)
      (terminal-comma-limit funext extext fubini-pulled-total C seg-C pulled-total-limits) t F unit

#def fubini-limit-beck-chevalley-reindexing-coherence
  uses (B B' P g funext extext seg-C inner-P seg-B' cartesian-P base-limits pulled-base-limits fiber-limits pulled-fiber-limits total-limits pulled-total-limits)
  : fubini-limit-reindexing-outer = fubini-limit-reindexing-inner
  :=
    ap
      (hom ((fubini-total → C) → Unit → C) (\ F _ → fubini-limit-reindexing-source F)
        (\ F _ → fubini-limit-reindexing-target F))
      (hom ((fubini-total → C) → C) fubini-limit-reindexing-source fubini-limit-reindexing-target)
      (right-vertical-outer-pasting fubini-total fubini-pulled-total B B' Unit Unit C
        (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
        (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
        funext seg-C (is-segal-base-is-inner B P inner-P)
        (is-segal-Unit extext) (is-segal-Unit extext)
        fubini-limit-on-projection
        (terminal-comma-limit funext extext B C seg-C base-limits)
        (terminal-comma-limit funext extext fubini-total C seg-C total-limits)
        (terminal-comma-limit funext extext fubini-pulled-total C seg-C pulled-total-limits))
      (right-vertical-inner-pasting fubini-total fubini-pulled-total B B' Unit Unit C
        (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
        (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
        funext seg-C seg-B' (is-segal-Unit extext)
        fubini-limit-on-projection
        fubini-limit-on-pulled-projection
        (terminal-comma-limit funext extext B C seg-C base-limits)
        (terminal-comma-limit funext extext B' C seg-C pulled-base-limits)
        (terminal-comma-limit funext extext fubini-pulled-total C seg-C pulled-total-limits))
      (\ n t F → n t F unit)
      (right-beck-chevalley-vertical fubini-total fubini-pulled-total B B' Unit Unit C
        (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
        (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
        funext extext seg-C (is-segal-base-is-inner B P inner-P) seg-B'
        (is-segal-Unit extext) (is-segal-Unit extext)
        fubini-limit-on-projection fubini-limit-on-pulled-projection
        (terminal-comma-limit funext extext B C seg-C base-limits)
        (terminal-comma-limit funext extext B' C seg-C pulled-base-limits)
        (terminal-comma-limit funext extext fubini-total C seg-C total-limits)
        (terminal-comma-limit funext extext fubini-pulled-total C seg-C pulled-total-limits))

#variable cocartesian-P : has-cocartesian-lifts B P
#variable base-colimits : (F : B → C) → colimit B C F
#variable pulled-base-colimits : (F : B' → C) → colimit B' C F
#variable fiber-colimits : (F : fubini-total → C) → (b : B) → colimit (P b) C (\ x → F (b , x))
#variable pulled-fiber-colimits : (F : fubini-pulled-total → C) → (b' : B') →
  colimit (fubini-pulled-family b') C (\ x → F (b' , x))
#variable total-colimits : (F : fubini-total → C) → colimit fubini-total C F
#variable pulled-total-colimits : (F : fubini-pulled-total → C) → colimit fubini-pulled-total C F

#def fubini-colimit-on-projection uses (B P funext extext seg-C inner-P cocartesian-P fiber-colimits)
  ( F : fubini-total → C)
  ( b : B)
  : colimit (comma-over fubini-total B (projection-total-type B P) b) C
      (left-kan-comma-diagram fubini-total B C (projection-total-type B P) F b)
  := comma-colimit-from-fiber-colimit B C P inner-P seg-C funext extext cocartesian-P F b (fiber-colimits F b)

#def fubini-colimit-on-pulled-projection
  uses (B B' P g funext extext seg-C inner-P seg-B' cocartesian-P pulled-fiber-colimits)
  ( F : fubini-pulled-total → C)
  ( b' : B')
  : colimit (comma-over fubini-pulled-total B' (projection-total-type B' fubini-pulled-family) b') C
      (left-kan-comma-diagram fubini-pulled-total B' C (projection-total-type B' fubini-pulled-family) F b')
  := comma-colimit-from-fiber-colimit B' C fubini-pulled-family fubini-pulled-inner seg-C funext extext
      (has-cocartesian-lifts-substitution B B' P cocartesian-P g) F b' (pulled-fiber-colimits F b')

#def fubini-colimit-reindexing-source uses (B B' P g pulled-base-colimits pulled-fiber-colimits)
  : (fubini-total → C) → C
  := \ F → iterated-colimit B' C fubini-pulled-family pulled-base-colimits pulled-fiber-colimits (\ x → F (fubini-total-map x))

#def fubini-colimit-reindexing-target uses (B P total-colimits)
  : (fubini-total → C) → C
  := \ F → chosen-colimit-functor fubini-total C total-colimits F

#def fubini-colimit-reindexing-outer
  uses (B B' P g funext extext seg-C inner-P seg-B' cocartesian-P pulled-base-colimits pulled-fiber-colimits total-colimits pulled-total-colimits)
  : hom ((fubini-total → C) → C) fubini-colimit-reindexing-source fubini-colimit-reindexing-target
  :=
    \ t F → left-vertical-outer-pasting fubini-total fubini-pulled-total B B' Unit Unit C
      (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
      (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
      funext seg-C seg-B' (is-segal-Unit extext)
      fubini-colimit-on-pulled-projection
      (terminal-comma-colimit funext extext B' C seg-C pulled-base-colimits)
      (terminal-comma-colimit funext extext fubini-total C seg-C total-colimits)
      (terminal-comma-colimit funext extext fubini-pulled-total C seg-C pulled-total-colimits) t F unit

#def fubini-colimit-reindexing-inner
  uses (B B' P g funext extext seg-C inner-P seg-B' cocartesian-P base-colimits pulled-base-colimits fiber-colimits pulled-fiber-colimits total-colimits)
  : hom ((fubini-total → C) → C) fubini-colimit-reindexing-source fubini-colimit-reindexing-target
  :=
    \ t F → left-vertical-inner-pasting fubini-total fubini-pulled-total B B' Unit Unit C
      (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
      (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
      funext seg-C (is-segal-base-is-inner B P inner-P) seg-B'
      (is-segal-Unit extext) (is-segal-Unit extext)
      fubini-colimit-on-projection
      fubini-colimit-on-pulled-projection
      (terminal-comma-colimit funext extext B C seg-C base-colimits)
      (terminal-comma-colimit funext extext B' C seg-C pulled-base-colimits)
      (terminal-comma-colimit funext extext fubini-total C seg-C total-colimits) t F unit

#def fubini-colimit-beck-chevalley-reindexing-coherence
  uses (B B' P g funext extext seg-C inner-P seg-B' cocartesian-P base-colimits pulled-base-colimits fiber-colimits pulled-fiber-colimits total-colimits pulled-total-colimits)
  : fubini-colimit-reindexing-outer = fubini-colimit-reindexing-inner
  :=
    ap
      (hom ((fubini-total → C) → Unit → C) (\ F _ → fubini-colimit-reindexing-source F)
        (\ F _ → fubini-colimit-reindexing-target F))
      (hom ((fubini-total → C) → C) fubini-colimit-reindexing-source fubini-colimit-reindexing-target)
      (left-vertical-outer-pasting fubini-total fubini-pulled-total B B' Unit Unit C
        (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
        (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
        funext seg-C seg-B' (is-segal-Unit extext)
        fubini-colimit-on-pulled-projection
        (terminal-comma-colimit funext extext B' C seg-C pulled-base-colimits)
        (terminal-comma-colimit funext extext fubini-total C seg-C total-colimits)
        (terminal-comma-colimit funext extext fubini-pulled-total C seg-C pulled-total-colimits))
      (left-vertical-inner-pasting fubini-total fubini-pulled-total B B' Unit Unit C
        (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
        (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
        funext seg-C (is-segal-base-is-inner B P inner-P) seg-B'
        (is-segal-Unit extext) (is-segal-Unit extext)
        fubini-colimit-on-projection
        fubini-colimit-on-pulled-projection
        (terminal-comma-colimit funext extext B C seg-C base-colimits)
        (terminal-comma-colimit funext extext B' C seg-C pulled-base-colimits)
        (terminal-comma-colimit funext extext fubini-total C seg-C total-colimits))
      (\ n t F → n t F unit)
      (left-beck-chevalley-vertical fubini-total fubini-pulled-total B B' Unit Unit C
        (projection-total-type B P) (projection-total-type B' fubini-pulled-family)
        (to-unit B) (to-unit B') fubini-total-map g (\ u → u) (\ _ → refl) (\ _ → refl)
        funext extext seg-C (is-segal-base-is-inner B P inner-P) seg-B'
        (is-segal-Unit extext) (is-segal-Unit extext)
        fubini-colimit-on-projection fubini-colimit-on-pulled-projection
        (terminal-comma-colimit funext extext B C seg-C base-colimits)
        (terminal-comma-colimit funext extext B' C seg-C pulled-base-colimits)
        (terminal-comma-colimit funext extext fubini-total C seg-C total-colimits)
        (terminal-comma-colimit funext extext fubini-pulled-total C seg-C pulled-total-colimits))

#end fubini-reindexing
```
