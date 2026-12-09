# Fubini for a tower of families

Let $E = \sum_{b:B} P(b)$ and $T = \sum_{e:E} Q(e)$. For a diagram
$F:T\to C$, chosen fiber (co)limits for both projections and a chosen
base (co)limit produce three successive computations. One intermediate
choice computes the (co)limit over $E$; another computes the pointwise
Kan extension along $T\to B$. Both routes compare the triple computation
to the chosen (co)limit over $T$. The two maps agree as natural
transformations in $F$, with both (co)limit comparisons directed toward
the chosen result.

```rzk
#lang rzk-1

#section fubini-tower

#variables B C : U
#variable P : B → U

#def tower-middle : U := total-type B P

#variable Q : tower-middle → U

#def tower-total uses (B P Q) : U := total-type tower-middle Q

#variable funext : FunExt
#variable extext : ExtExt
#variable seg-C : is-segal C
#variable inner-P : is-inner-family B P
#variable inner-Q : is-inner-family tower-middle Q

#def tower-middle-restriction
  : (B → C) → tower-middle → C
  := right-kan-precompose tower-middle B C (projection-total-type B P)

#def tower-total-restriction uses (B P Q)
  : (tower-middle → C) → tower-total → C
  := right-kan-precompose tower-total tower-middle C (projection-total-type tower-middle Q)

#def tower-projection uses (B P Q)
  : tower-total → B
  := \ x → first (first x)

#variable cartesian-P : has-cartesian-lifts B P
#variable cartesian-Q : has-cartesian-lifts tower-middle Q
#variable base-limits : (G : B → C) → limit B C G
#variable fiber-limits-P : (G : tower-middle → C) → (b : B) → limit (P b) C (\ x → G (b , x))
#variable fiber-limits-Q : (F : tower-total → C) → (e : tower-middle) → limit (Q e) C (\ x → F (e , x))
#variable middle-limits : (G : tower-middle → C) → limit tower-middle C G
#variable composite-limits : (F : tower-total → C) → (b : B) →
  limit (comma-under tower-total B tower-projection b) C
    (right-kan-comma-diagram tower-total B C tower-projection F b)
#variable total-limits : (F : tower-total → C) → limit tower-total C F

#def tower-limit-over-P
  uses (B P fiber-limits-P)
  : (tower-middle → C) → B → C
  := diagram-of-fiber-limits B C P fiber-limits-P

#def tower-limit-over-Q
  uses (B P Q fiber-limits-Q)
  : (tower-total → C) → tower-middle → C
  := diagram-of-fiber-limits tower-middle C Q fiber-limits-Q

#def tower-limit-over-composite
  uses (B P Q composite-limits)
  : (tower-total → C) → B → C
  := pointwise-right-kan tower-total B C tower-projection composite-limits

#def tower-limit-iterated
  uses (B P Q base-limits fiber-limits-P fiber-limits-Q)
  : (tower-total → C) → C
  := \ F → chosen-limit-functor B C base-limits (tower-limit-over-P (tower-limit-over-Q F))

#def tower-limit-via-middle
  uses (B P Q fiber-limits-Q middle-limits)
  : (tower-total → C) → C
  := \ F → chosen-limit-functor tower-middle C middle-limits (tower-limit-over-Q F)

#def tower-limit-via-composite
  uses (B P Q base-limits composite-limits)
  : (tower-total → C) → C
  := \ F → chosen-limit-functor B C base-limits (tower-limit-over-composite F)

#def tower-limit-comparison-to-middle
  uses (B P Q funext extext seg-C inner-P cartesian-P base-limits fiber-limits-P fiber-limits-Q middle-limits)
  : hom ((tower-total → C) → C) tower-limit-iterated
      tower-limit-via-middle
  :=
    right-triple-whisker-first-pair C (B → C) (tower-middle → C) (tower-total → C)
      (constant B C) tower-middle-restriction (chosen-limit-functor B C base-limits) tower-limit-over-P tower-limit-over-Q
      (chosen-limit-functor tower-middle C middle-limits)
      (is-transposing-adj-chosen-limits funext B C seg-C base-limits)
      (is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits-P)
      (is-transposing-adj-chosen-limits funext tower-middle C seg-C middle-limits)

#def tower-limit-comparison-from-middle
  uses (B P Q funext extext seg-C inner-Q cartesian-Q fiber-limits-Q middle-limits total-limits)
  : hom ((tower-total → C) → C) tower-limit-via-middle
      (chosen-limit-functor tower-total C total-limits)
  :=
    right-triple-after-first-pair C (B → C) (tower-middle → C) (tower-total → C)
      (constant B C) tower-middle-restriction tower-total-restriction tower-limit-over-Q
      (chosen-limit-functor tower-middle C middle-limits) (chosen-limit-functor tower-total C total-limits)
      (is-transposing-adj-fiberwise-right-kan tower-middle C Q inner-Q seg-C funext extext cartesian-Q fiber-limits-Q)
      (is-transposing-adj-chosen-limits funext tower-middle C seg-C middle-limits)
      (is-transposing-adj-chosen-limits funext tower-total C seg-C total-limits)

#def tower-limit-comparison-to-composite
  uses (B P Q funext extext seg-C inner-P inner-Q cartesian-P cartesian-Q base-limits fiber-limits-P fiber-limits-Q composite-limits)
  : hom ((tower-total → C) → C) tower-limit-iterated
      tower-limit-via-composite
  :=
    right-triple-whisker-second-pair C (B → C) (tower-middle → C) (tower-total → C)
      tower-middle-restriction tower-total-restriction (chosen-limit-functor B C base-limits) tower-limit-over-P tower-limit-over-Q
      tower-limit-over-composite
      (is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits-P)
      (is-transposing-adj-fiberwise-right-kan tower-middle C Q inner-Q seg-C funext extext cartesian-Q fiber-limits-Q)
      (is-transposing-adj-pointwise-right-kan tower-total B C tower-projection funext
      (is-segal-base-is-inner B P inner-P) seg-C composite-limits)

#def tower-limit-comparison-from-composite
  uses (B P Q funext seg-C inner-P base-limits composite-limits total-limits)
  : hom ((tower-total → C) → C) tower-limit-via-composite
      (chosen-limit-functor tower-total C total-limits)
  :=
    right-triple-after-second-pair C (B → C) (tower-middle → C) (tower-total → C)
      (constant B C) tower-middle-restriction tower-total-restriction (chosen-limit-functor B C base-limits)
      tower-limit-over-composite (chosen-limit-functor tower-total C total-limits)
      (is-transposing-adj-chosen-limits funext B C seg-C base-limits)
      (is-transposing-adj-pointwise-right-kan tower-total B C tower-projection funext
      (is-segal-base-is-inner B P inner-P) seg-C composite-limits)
      (is-transposing-adj-chosen-limits funext tower-total C seg-C total-limits)

#def fubini-tower-limit-comparison-coherence
  uses (B P Q funext extext seg-C inner-P inner-Q cartesian-P cartesian-Q base-limits fiber-limits-P fiber-limits-Q middle-limits composite-limits total-limits)
  : vertical-comp-nat-trans (tower-total → C) (\ _ → C) (\ _ → seg-C)
      tower-limit-iterated tower-limit-via-middle (chosen-limit-functor tower-total C total-limits)
      tower-limit-comparison-to-middle tower-limit-comparison-from-middle
    = vertical-comp-nat-trans (tower-total → C) (\ _ → C) (\ _ → seg-C)
      tower-limit-iterated tower-limit-via-composite (chosen-limit-functor tower-total C total-limits)
      tower-limit-comparison-to-composite tower-limit-comparison-from-composite
  :=
    right-triple-comparison-coherence C (B → C) (tower-middle → C) (tower-total → C)
      funext seg-C (is-segal-function-type funext B (\ _ → C) (\ _ → seg-C))
    (constant B C) tower-middle-restriction tower-total-restriction
    (chosen-limit-functor B C base-limits) tower-limit-over-P tower-limit-over-Q
    (chosen-limit-functor tower-middle C middle-limits) tower-limit-over-composite (chosen-limit-functor tower-total C total-limits)
      (is-transposing-adj-chosen-limits funext B C seg-C base-limits)
      (is-transposing-adj-fiberwise-right-kan B C P inner-P seg-C funext extext cartesian-P fiber-limits-P)
      (is-transposing-adj-fiberwise-right-kan tower-middle C Q inner-Q seg-C funext extext cartesian-Q fiber-limits-Q)
      (is-transposing-adj-chosen-limits funext tower-middle C seg-C middle-limits)
      (is-transposing-adj-pointwise-right-kan tower-total B C tower-projection funext
      (is-segal-base-is-inner B P inner-P) seg-C composite-limits)
      (is-transposing-adj-chosen-limits funext tower-total C seg-C total-limits)

#variable cocartesian-P : has-cocartesian-lifts B P
#variable cocartesian-Q : has-cocartesian-lifts tower-middle Q
#variable base-colimits : (G : B → C) → colimit B C G
#variable fiber-colimits-P : (G : tower-middle → C) → (b : B) → colimit (P b) C (\ x → G (b , x))
#variable fiber-colimits-Q : (F : tower-total → C) → (e : tower-middle) → colimit (Q e) C (\ x → F (e , x))
#variable middle-colimits : (G : tower-middle → C) → colimit tower-middle C G
#variable composite-colimits : (F : tower-total → C) → (b : B) →
  colimit (comma-over tower-total B tower-projection b) C
    (left-kan-comma-diagram tower-total B C tower-projection F b)
#variable total-colimits : (F : tower-total → C) → colimit tower-total C F

#def tower-colimit-over-P
  uses (B P fiber-colimits-P)
  : (tower-middle → C) → B → C
  := diagram-of-fiber-colimits B C P fiber-colimits-P

#def tower-colimit-over-Q
  uses (B P Q fiber-colimits-Q)
  : (tower-total → C) → tower-middle → C
  := diagram-of-fiber-colimits tower-middle C Q fiber-colimits-Q

#def tower-colimit-over-composite
  uses (B P Q composite-colimits)
  : (tower-total → C) → B → C
  := pointwise-left-kan tower-total B C tower-projection composite-colimits

#def tower-colimit-iterated
  uses (B P Q base-colimits fiber-colimits-P fiber-colimits-Q)
  : (tower-total → C) → C
  := \ F → chosen-colimit-functor B C base-colimits (tower-colimit-over-P (tower-colimit-over-Q F))

#def tower-colimit-via-middle
  uses (B P Q fiber-colimits-Q middle-colimits)
  : (tower-total → C) → C
  := \ F → chosen-colimit-functor tower-middle C middle-colimits (tower-colimit-over-Q F)

#def tower-colimit-via-composite
  uses (B P Q base-colimits composite-colimits)
  : (tower-total → C) → C
  := \ F → chosen-colimit-functor B C base-colimits (tower-colimit-over-composite F)

#def tower-colimit-comparison-to-middle
  uses (B P Q funext extext seg-C inner-P cocartesian-P base-colimits fiber-colimits-P fiber-colimits-Q middle-colimits)
  : hom ((tower-total → C) → C) tower-colimit-iterated
      tower-colimit-via-middle
  :=
    left-triple-whisker-second-pair (tower-total → C) (tower-middle → C) (B → C) C
      tower-colimit-over-Q tower-colimit-over-P (chosen-colimit-functor B C base-colimits)
      tower-middle-restriction (constant B C) (chosen-colimit-functor tower-middle C middle-colimits)
      (is-transposing-adj-fiberwise-left-kan B C P inner-P seg-C funext extext cocartesian-P fiber-colimits-P)
      (is-transposing-adj-chosen-colimits funext B C seg-C base-colimits)
      (is-transposing-adj-chosen-colimits funext tower-middle C seg-C middle-colimits)

#def tower-colimit-comparison-from-middle
  uses (B P Q funext extext seg-C inner-Q cocartesian-Q fiber-colimits-Q middle-colimits total-colimits)
  : hom ((tower-total → C) → C) tower-colimit-via-middle
      (chosen-colimit-functor tower-total C total-colimits)
  :=
    left-triple-after-second-pair (tower-total → C) (tower-middle → C) (B → C) C
      tower-colimit-over-Q tower-total-restriction tower-middle-restriction (constant B C)
      (chosen-colimit-functor tower-middle C middle-colimits) (chosen-colimit-functor tower-total C total-colimits)
      (is-transposing-adj-fiberwise-left-kan tower-middle C Q inner-Q seg-C funext extext cocartesian-Q fiber-colimits-Q)
      (is-transposing-adj-chosen-colimits funext tower-middle C seg-C middle-colimits)
      (is-transposing-adj-chosen-colimits funext tower-total C seg-C total-colimits)

#def tower-colimit-comparison-to-composite
  uses (B P Q funext extext seg-C inner-P inner-Q cocartesian-P cocartesian-Q base-colimits fiber-colimits-P fiber-colimits-Q composite-colimits)
  : hom ((tower-total → C) → C) tower-colimit-iterated
      tower-colimit-via-composite
  :=
    left-triple-whisker-first-pair (tower-total → C) (tower-middle → C) (B → C) C
      tower-colimit-over-Q tower-colimit-over-P (chosen-colimit-functor B C base-colimits)
      tower-total-restriction tower-middle-restriction tower-colimit-over-composite
      (is-transposing-adj-fiberwise-left-kan tower-middle C Q inner-Q seg-C funext extext cocartesian-Q fiber-colimits-Q)
      (is-transposing-adj-fiberwise-left-kan B C P inner-P seg-C funext extext cocartesian-P fiber-colimits-P)
      (is-transposing-adj-pointwise-left-kan tower-total B C tower-projection funext
      (is-segal-base-is-inner B P inner-P) seg-C composite-colimits)

#def tower-colimit-comparison-from-composite
  uses (B P Q funext seg-C inner-P base-colimits composite-colimits total-colimits)
  : hom ((tower-total → C) → C) tower-colimit-via-composite
      (chosen-colimit-functor tower-total C total-colimits)
  :=
    left-triple-after-first-pair (tower-total → C) (tower-middle → C) (B → C) C
      (chosen-colimit-functor B C base-colimits) tower-total-restriction tower-middle-restriction (constant B C)
      tower-colimit-over-composite (chosen-colimit-functor tower-total C total-colimits)
      (is-transposing-adj-chosen-colimits funext B C seg-C base-colimits)
      (is-transposing-adj-pointwise-left-kan tower-total B C tower-projection funext
      (is-segal-base-is-inner B P inner-P) seg-C composite-colimits)
      (is-transposing-adj-chosen-colimits funext tower-total C seg-C total-colimits)

#def fubini-tower-colimit-comparison-coherence
  uses (B P Q funext extext seg-C inner-P inner-Q cocartesian-P cocartesian-Q base-colimits fiber-colimits-P fiber-colimits-Q middle-colimits composite-colimits total-colimits)
  : vertical-comp-nat-trans (tower-total → C) (\ _ → C) (\ _ → seg-C)
      tower-colimit-iterated tower-colimit-via-composite (chosen-colimit-functor tower-total C total-colimits)
      tower-colimit-comparison-to-composite tower-colimit-comparison-from-composite
    = vertical-comp-nat-trans (tower-total → C) (\ _ → C) (\ _ → seg-C)
      tower-colimit-iterated tower-colimit-via-middle (chosen-colimit-functor tower-total C total-colimits)
      tower-colimit-comparison-to-middle tower-colimit-comparison-from-middle
  :=
    left-triple-comparison-coherence (tower-total → C) (tower-middle → C) (B → C) C
      funext (is-segal-function-type funext B (\ _ → C) (\ _ → seg-C)) seg-C
    tower-colimit-over-Q tower-colimit-over-P (chosen-colimit-functor B C base-colimits)
    tower-total-restriction tower-middle-restriction (constant B C)
    tower-colimit-over-composite (chosen-colimit-functor tower-middle C middle-colimits) (chosen-colimit-functor tower-total C total-colimits)
      (is-transposing-adj-fiberwise-left-kan tower-middle C Q inner-Q seg-C funext extext cocartesian-Q fiber-colimits-Q)
      (is-transposing-adj-fiberwise-left-kan B C P inner-P seg-C funext extext cocartesian-P fiber-colimits-P)
      (is-transposing-adj-chosen-colimits funext B C seg-C base-colimits)
    (is-transposing-adj-pointwise-left-kan tower-total B C tower-projection funext
      (is-segal-base-is-inner B P inner-P) seg-C composite-colimits)
      (is-transposing-adj-chosen-colimits funext tower-middle C seg-C middle-colimits)
      (is-transposing-adj-chosen-colimits funext tower-total C seg-C total-colimits)

#end fubini-tower
```
