# Formalization index

The links below lead to the literate Rzk proofs and their mathematical context.
See the [README](README.md#typechecking) for the typechecking instructions.

## Functor types and adjunctions

- [Final objects in function types](src/categories/01-final-objects.rzk.md)
  constructs the constant final object from a final object in the target.
- [Adjunctions induced by postcomposition](src/categories/02-adjunctions.rzk.md)
  lifts transposing adjunctions to functor types.
- [Comparisons of transposing adjunctions](src/categories/07-transposing-adjunction-comparisons.rzk.md)
  constructs natural isomorphisms comparing adjoints to a fixed functor.
  It proves their identity and composition laws and compatibility with units
  and counits.
- [Units and counits of composite transposing adjunctions](src/categories/13-composite-adjunctions.rzk.md)
  computes the composite unit and counit, characterizes comparison arrows,
  and proves that the comparisons respect whiskering.

## Limits and cofinality

- [Pointwise limits in functor types](src/categories/03-pointwise-limits.rzk.md)
  constructs a limit cone in a functor type from a limit adjunction in its
  target and verifies the limiting cone at every object of the domain.
- [Pointwise limits and colimits of sections](src/categories/19-pointwise-limits-of-sections.rzk.md)
  assembles dependently chosen fiber cones and cocones into universal
  cones and cocones in the section type. Evaluation preserves the
  universal property and its representing maps.
- [Quillen's theorem A](src/categories/05-quillen-theorem-a.rzk.md)
  characterizes initial and final functors by weak contractibility of the
  corresponding comma types. It proves that restriction along an initial
  functor preserves and reflects limits, and restriction along a final
  functor preserves and reflects colimits.
- [Cofinality of maps between total types](src/categories/18-cofinality-of-total-types.rzk.md)
  derives initiality and finality of total maps from the fiber maps.
  It also proves stability under the corresponding cartesian or
  cocartesian base change and applies it to restricting universal cones.

## Kan extensions

- [Pointwise right Kan extensions](src/categories/04-pointwise-right-kan-extensions.rzk.md)
  constructs the right adjoint to precomposition from limits over
  $(b\downarrow u)$ and identifies its counit and transposition.
- [Pointwise left Kan extensions](src/categories/06-pointwise-left-kan-extensions.rzk.md)
  constructs the left adjoint to precomposition from colimits over
  $(u\downarrow b)$ and identifies its unit and transposition.
- [Identity and binary composition of pointwise Kan extensions](src/categories/08-kan-extension-composition.rzk.md)
  proves that the comparisons for the identity functor and for two
  composable functors are natural isomorphisms, for both left and right
  Kan extensions.
- [Coherence for three-fold Kan composition](src/categories/14-triple-kan-composition.rzk.md)
  proves that the two orders of applying the binary comparison give the
  same natural transformation for both left and right Kan extensions.
- [Beck–Chevalley comparisons](src/categories/09-beck-chevalley.rzk.md)
  identifies both mates of a commuting square with restriction of the
  pointwise cones or cocones. Initiality of the right comma comparisons
  and finality of the left comma comparisons give the respective natural
  isomorphisms, with weakly contractible comma criteria from Quillen's theorem A.
- [Fiberwise Kan extensions](src/categories/10-fiberwise-kan-extensions.rzk.md)
  computes the right Kan adjoint of a cartesian family and the left Kan
  adjoint of a cocartesian family using limits and colimits on their
  fibers. The lift factorization proofs give base change for pullbacks
  presented by substitution of type families.
- [Cartesian and cocartesian lifts of diagrams](src/categories/20-cartesian-and-cocartesian-diagrams.rzk.md)
  constructs the lifts in a dependent diagram family and uses them to
  combine a base cone or cocone with one in its vertex fiber.
- [Identity laws for cartesian and cocartesian arrows](src/categories/23-cartesian-and-cocartesian-arrow-laws.rzk.md)
  proves the lifting property for fiber identities.
- [Composition of cartesian and cocartesian arrows](src/categories/25-cartesian-and-cocartesian-composition.rzk.md)
  proves closure under composition using
  [relative fillers for inner tetrahedral horns](src/categories/24-relative-inner-tetrahedron-fillers.rzk.md).
- [Limits and colimits in total types](src/categories/29-limits-and-colimits-in-total-types.rzk.md)
  constructs universal cones and cocones from a base (co)limit and a
  fiber (co)limit preserved by the chosen transitions. The projection
  preserves the constructed (co)cone. The proof uses
  [transport of fiber cones](src/categories/28-universal-cones-under-transition.rzk.md),
  [triangular presentations of cone morphisms](src/categories/26-cone-morphisms-as-triangles.rzk.md),
  and [pasting of dependent triangles](src/categories/27-dependent-triangle-pasting.rzk.md).
- [Examples of the total-type constructions](src/categories/30-total-type-examples.rzk.md)
  checks the terminal type, product projections, and final base change
  for a covariant representable family.
- [Coherence of the Beck–Chevalley comparisons](src/categories/11-beck-chevalley-coherence.rzk.md)
  proves the identity and horizontal pasting laws for the left and right
  mates, with transport along the specified commutativity paths.
- [Vertical pasting of Beck–Chevalley comparisons](src/categories/16-beck-chevalley-vertical.rzk.md)
  proves that pasting the mates for two consecutive squares agrees with
  taking the mate of their outer rectangle, after the binary Kan
  comparisons. The proof uses the
  [component equations for composite Kan adjunctions](src/categories/15-kan-composition-components.rzk.md).
- [Kan extensions to the terminal type](src/categories/12-kan-extensions-to-unit.rzk.md)
  specializes the right and left constructions to ordinary limits and
  colimits and identifies the resulting cones and cocones with the
  counit and unit.
- [Fubini for Grothendieck constructions](src/categories/17-fubini-for-grothendieck-constructions.rzk.md)
  computes limits over a cartesian family and colimits over a
  cocartesian family by iterating over the fibers and the base. The
  natural comparison with chosen limits or colimits preserves the
  universal cones or cocones.
- [Fubini for a tower of families](src/categories/21-fubini-for-towers.rzk.md)
  identifies the two natural comparison maps for three successive
  (co)limit computations.
- [Reindexing the Fubini comparison](src/categories/22-fubini-base-change.rzk.md)
  identifies the comparison after reindexing with the pasting of the
  fiberwise Beck–Chevalley map and the map on (co)limits of the bases.

## Discrete reflections and Quillen's theorem B

- [Quillen B with a small classifier](src/categories/49-quillen-b-with-small-classifier.rzk.md)
  constructs the reflected total type and the homotopy-fiber comparison
  from a small discrete classifier of the reflected comma types.

- [Discrete reflections of families](src/categories/31-discrete-reflections-of-families.rzk.md)
  proves extension of dependent sections along a discrete reflection and
  constructs a reflection on total types from fiberwise reflections.
- [The fiber comparison in Quillen's theorem B](src/categories/32-quillen-b-fiber-comparison.rzk.md)
  compares the reflected relative slice or coslice with the homotopy fiber
  when the reflected comma family is given coherently on the reflected base.
- [Transitions of relative slices and coslices](src/categories/33-relative-comma-transitions.rzk.md)
  constructs the transition arrows and verifies identity, composition and
  compatibility with changing the source.
- [Quillen B under a right or left fibration](src/categories/35-quillen-b-base-change.rzk.md)
  identifies the comparison on relative comma types and derives the
  corresponding homotopy cartesian square of discrete reflections.
  [Cofinal factorizations](src/categories/45-quillen-b-cofinal-factorizations.rzk.md)
  extend this to the supplied smooth or proper factorizations.
- [Cartesian and cocartesian comma families](src/categories/41-cartesian-and-cocartesian-comma-families.rzk.md)
  proves the lift factorization property using
  [composition prisms](src/categories/40-comma-factorization-prisms.rzk.md)
  and [outer horns with an identity edge](src/categories/39-degenerate-outer-tetrahedron-horns.rzk.md).
  [Segalness and naturality](src/categories/48-innerness-of-relative-comma-families.rzk.md)
  supplies the inner family structures and compatibility with target maps.
- [Reflected comma monodromy](src/categories/42-monodromy-of-reflected-comma-families.rzk.md)
  relates the transition equivalences to transport.
  [The converse of the fiber criterion](src/categories/47-converse-of-quillen-b-fiber-criterion.rzk.md)
  derives those equivalences from fiber comparisons.
- [Canonicity of the fiber comparison](src/categories/43-canonicity-of-quillen-b.rzk.md)
  compares arbitrary chosen reflections and identifies the comparison with
  the arrow-based map into the homotopy fiber.

## Descent and marked localization

The descent modules use a specified Grothendieck colimit presentation and a
chosen small classifier. The universe `Cat` and the larger `Cat'` of
Cisinski–Cnossen–Walde §13.4.1 are outside this development. The directed
univalence of the universal cocartesian fibration is also outside its scope.
The comparison uses the supplied classification. The mapping condition is
proved for the cases listed below.
See [§8.4, The universe of categories](https://animarium.org/synthetic-category-theory/section/universes-and-directed-univalence/the-universe-of-categories/index.html)
and [§13.4, Descent and Quillen's Theorem B](https://animarium.org/synthetic-category-theory/section/kan-extensions-categorical-colimits-and-descent/descent-and-quillen-s-theorem-b/index.html).

- [Descent of classifying maps](src/categories/34-descent-of-classifying-maps.rzk.md)
  extends a small classifying map along localization and verifies
  that the classified comparison is homotopy cartesian.
- [Pushout steps for localization of presheaves](src/categories/99c-reflective-pushout-steps.rzk.md)
  proves the local-target Hom comparison for Sattler–Wärn's pushout step
  and its iteration. It also proves the factorization after applying the
  right adjoint and the equivalence of compatible values in interleaved towers.
- [Base change and descent for sequential colimits](src/categories/99d-sequential-colimit-base-change.rzk.md)
  computes the pullback over a fixed base as a sequential colimit and
  identifies its transition maps. Cartesian transitions give an
  equivalence from the initial stage after base change. Given universe
  paths for the transition equivalences, it also constructs the
  descended family and identifies its total type.
- [Base change and descent for homotopy pushouts](src/categories/99e-pushout-base-change-and-descent.rzk.md)
  computes a pullback of a pushout cocone over a fixed base and identifies
  the pushout of a cartesian span of families with the glued total type.
  Given the universe paths and their transport laws, both coprojection
  squares for the canonical projection are homotopy pullbacks.
- [Artin gluing and adjunctions](src/categories/99f-artin-gluing-adjunctions.rzk.md)
  computes the Hom type of a gluing and constructs the gluing adjunction
  from two adjunctions and an invertible square. Its unit projects to
  the two component units, and the projection mates are identities.
  The gluing of Rezk types is Rezk.
- [Cartesian arrows of Artin gluing](src/categories/99g-cartesian-arrows-of-artin-gluing.rzk.md)
  constructs cocartesian transport for the second projection and proves
  that an arrow is cartesian precisely when its underlying square is
  a representable pullback. The proof reduces the test for arbitrary
  arrows to source-fiber composition.
- [Colimits in Artin gluing](src/categories/99h-colimits-in-artin-gluing.rzk.md)
  constructs colimits by applying the gluing adjunction to a square
  of diagonal functors. Both projections preserve colimits of the
  indexing type. [Cartesian composition](src/categories/25-cartesian-and-cocartesian-composition.rzk.md)
  gives cancellation of a cartesian second edge and shows that isomorphisms
  in a Rezk total type are cartesian.
- [Cartesian arrows and colimit descent in Artin gluing](src/categories/99i-descent-of-artin-gluing-colimits.rzk.md)
  transfers colimit descent and interchange of pullbacks with colimits
  to cartesian arrows. Over Rezk component types, the two projections
  jointly detect colimit cocones, and the comparison to the arrow
  category preserves colimits whenever the glued map does.
- [Cartesian arrows in a reflective pushout step](src/categories/99j-cartesian-reflective-steps.rzk.md)
  proves that goodness is preserved by the span colimit and that the
  step out of a good object is cartesian. Iteration gives goodness
  at each finite stage and cartesianness of every transition. The
  span descent and interchange conditions are expressed in the
  arrow category and transferred to Artin gluing.
- [Sequential descent for reflective colimits](src/categories/99k-reflective-sequential-colimits.rzk.md)
  realises the walking sequence and identifies its cocones with
  compatible Hom towers. The initial leg of the reflective colimit is
  cartesian under sequential descent, and restriction along it is an
  equivalence for targets local at every successor arrow.
- [Local universality of the realised reflective sequence](src/categories/99l-local-universality-of-reflective-colimits.rzk.md)
  computes cocones of realised spans as Hom pullbacks. The same
  reflective sequence used for cartesian descent now has the local
  mapping property for the initial leg of its sequential colimit.
- [Locality of the reflective sequential colimit](src/categories/99m-locality-of-reflective-sequential-colimits.rzk.md)
  compares the two realised interleaved sequences and proves that
  the colimit apex is local when the right adjoints preserve the
  sequential colimits. This gives the objectwise reflection property.
- [Yoneda evaluation of cartesian gluing arrows](src/categories/99n-yoneda-evaluation-of-artin-gluing.rzk.md)
  transfers the representable pullback criterion to a coherently
  identified square of values. For right families it computes the
  commutativity path at the representing point and deduces the
  pointwise pullback from the pullback on maps out of a representable.
- [Yoneda squares of cocartesian arrows](src/categories/99o-yoneda-squares-of-cocartesian-arrows.rzk.md)
  proves the pullback square of mapping types induced by precomposition
  with a cocartesian arrow. For a family of chosen lifts, it proves the
  corresponding pullback on maps from any test family to the four
  restrictions of the representables.
- [Discrete reflection over a discrete base](src/categories/99p-discrete-reflection-of-pullbacks.rzk.md)
  reflects each fiber using the given reflection over the base, then
  proves that discrete reflection preserves pullbacks over that base.
- [The pointwise restriction counit on representables](src/categories/99q-representable-restriction-counit.rzk.md)
  identifies the discrete reflection of the upper two-arrow comma
  type with the pullback of Hom over the lower comma type. The
  comparison uses ordinary composition and the projection's
  composition law.
- [Cartesian comma squares for pointwise left Kan extension](src/categories/99r-left-kan-cartesian-comma-squares.rzk.md)
  proves that the square of comma types associated to a fiberwise
  pullback is a pullback. Discrete reflection preserves the square
  when the lower index type is discrete and the lower right
  coefficient family is contravariant.
- [The restriction counit on pointwise left Kan extensions](src/categories/99s-weighted-restriction-counit.rzk.md)
  sums the representable counit comparison over a family of targets
  and identifies the reflected double-comma type with the
  corresponding pullback of reflected values.
- [Localization of total spaces](src/categories/38-localization-of-total-spaces.rzk.md)
  proves the mapping universal property of the total-space localization
  at the cocartesian lifts of marked arrows. The proof uses
  [marked extension of dependent sections](src/categories/37-marked-dependent-sections.rzk.md)
  and the [pointwise mapping test](src/categories/36-marked-lifts-and-mapping-tests.rzk.md).
- [Descent over a Grothendieck colimit presentation](src/categories/46-descent-over-grothendieck-colimits.rzk.md)
  gives pullback squares on the original fibers and the marked localization
  on the total space, with the colimit presentation and mapping-family
  condition specified as inputs.
- [Examples of descent and Quillen B](src/categories/44-quillen-b-and-descent-examples.rzk.md)
  verifies the identity functor, discrete bases, and constant families, and
  proves localization of a product projection by currying.
- [Descent with exponentiable families](src/categories/54-exponentiable-descent.rzk.md)
  derives the mapping-family condition from exponentiability and proves
  the total-space localization for split cocartesian transports and for
  discrete colimit bases.

## Exponentiability and fiberwise functors

- [Rezk completeness of dependent sums](src/categories/50-rezk-dependent-sums.rzk.md)
  derives completeness of a Segal total type from the base and the fibers.
- [Uniqueness of cocartesian lifts](src/categories/51-cocartesian-lift-uniqueness.rzk.md)
  proves contractibility of lift choices with a specified source and
  Rezk target fiber.
- [Fiberwise functor types](src/categories/52-fiberwise-functor-types.rzk.md)
  expresses exponentiability by relative inner horns. It proves the
  criterion when the cocartesian transports have chosen sections or
  chosen retractions, and for any family over a discrete base.
- [Contravariant transports in functor types](src/categories/53-transports-in-fiberwise-functor-types.rzk.md)
  constructs the precomposition edge and a factorization through it.
  It proves the cartesian lifting property when the test target is discrete.
- [Dependent products](src/categories/55-dependent-products-along-exponentiable-families.rzk.md)
  proves that exponentiable families admit Rezk dependent products. It
  gives the section equivalence, its compatibility with base change, and
  closure of exponentiable families under composition.
- [Factorizations through cocartesian lifts](src/categories/56-cocartesian-flat-factorizations.rzk.md)
  proves weak contractibility of factorizations of a dependent arrow
  over a fixed base triangle.
- [Outer horns with a cocartesian edge](src/categories/57-cocartesian-outer-tetrahedra.rzk.md)
  proves the relative outer tetrahedral filling property.
- [Initiality in dependent factorizations](src/categories/58-initiality-in-dependent-factorizations.rzk.md)
  proves that the factorization type is Segal and that the
  factorization through a chosen cocartesian lift is initial.
- [Diagonal images of cocartesian horns](src/categories/59-diagonal-images-of-cocartesian-horns.rzk.md)
  gives a contractible choice of the common image of a dependent
  diagonal and its comparison triangles in a Segal target.
- [Composition of dependent arrow correspondences](src/categories/60-composition-of-dependent-arrow-correspondences.rzk.md)
  identifies the type of diagonal arrows as the discrete reflection
  of the type of composable pairs through the middle fiber.
- [Reduction to covariant representables](src/categories/61-exponentiability-from-covariant-representables.rzk.md)
  reduces exponentiability of cocartesian families with Rezk fibers
  to exponentiability of the covariant representables on the same base.
- [Shape totals and the Segal completion criterion](src/categories/62-shape-totals-and-segal-completion.rzk.md)
  uses Rzk's shape-realisation rule to identify relative horn filling
  with restriction of maps on the two realised totals.
- [Gluing a triangle of covariant fibers](src/categories/63-covariant-triangle-gluing.rzk.md)
  constructs the comparison with the constant initial fiber and
  derives Grothendieck descent from the resulting gluing criterion
  for covariant representables. The gluing comparison is an input.
- [Pullbacks of realised shape totals](src/categories/64-pullbacks-of-shape-totals.rzk.md)
  presents the realised totals as dependent sums over the realised shapes
  and proves that the covariant triangle comparison square is a homotopy
  pullback.
- [The pushout comparison for covariant triangles](src/categories/65-pushout-comparison-for-covariant-triangles.rzk.md)
  constructs the homotopy pushout and proves its mapping property. The
  remaining exponentiability criterion is that the comparison map induces
  an equivalence on maps into Segal targets.
- [The flattening lemma for homotopy pushouts](src/categories/66-flattening-homotopy-pushouts.rzk.md)
  proves the dependent mapping property and identifies the total type
  of a family over a pushout with the pushout of its dependent sums.
- [Fibers of the covariant triangle comparison](src/categories/67-fibers-of-covariant-triangle-comparison.rzk.md)
  computes each fiber as a join of the two leg fibers. It gives a
  criterion using maps from these joins into a fixed Segal target.
- [Paths in realised shapes](src/categories/68-paths-in-realised-shapes.rzk.md)
  proves that the realised inner horn includes by an embedding and
  computes the leg fibers at each shape point. The comparison has
  contractible fibers over the horn. The general Segal mapping test
  for the joins remains open here.
- [Rezk horn comparisons for descent](src/categories/96-rezk-target-criteria-for-cocartesian-descent.rzk.md)
  characterizes Rezkness of the cocartesian mapping totals by restriction
  on maps from the two shape totals of covariant representables. It deduces
  cartesian lifts and total-space localization, including classified descent,
  from this comparison.
- [A limitation of pointwise transport-fiber tests](src/categories/99b-limit-of-pointwise-transport-tests.rzk.md)
  derives horn membership in Rzk under a pointwise test and a backward-arrow
  hypothesis. It gives a bisimplicial-set counterexample to the uniform tests.
- [Covariance of transport fibers](src/categories/99a-covariance-of-transport-fibers.rzk.md)
  proves that maps between covariant families induce left fibrations on
  total types. For the covariant triangle comparison, the constant-coefficient
  leg has covariant fibers. Horizontal segments also give maps between the
  fibers of the pushout comparison via their join description.
- [Coherent cocartesian lifts over an interval](src/categories/69-coherent-cocartesian-lifts-over-an-interval.rzk.md)
  proves cancellation from a cocartesian first edge and composite, and
  constructs prefix-lift sections whose subarrows are cocartesian.
- [Right adjoint to endpoint evaluation](src/categories/70-right-adjoint-to-endpoint-evaluation.rzk.md)
  proves that evaluation at the last fiber on sections along a fixed base
  arrow has a fully faithful right adjoint given by precomposition with
  cocartesian transport. The section type is Rezk when the target is Rezk.
- [Transport towards a diagonal](src/categories/71-diagonal-transport-in-a-base-triangle.rzk.md)
  constructs transverse cocartesian lifts with fixed values on the diagonal
  and the right edge, and compares the endpoints of the remaining lifts.
- [Adjunctions for restriction to a diagonal](src/categories/72-diagonal-section-adjunction.rzk.md)
  proves that restriction to the diagonal admits a fully faithful right
  adjoint on both the full triangle and its diagonal-and-right outer horn.
- [Terminal fillers for precomposition](src/categories/73-terminal-fillers-for-precomposition.rzk.md)
  gives a terminal object in each space of factorizations through the
  precomposition edge. In particular, maps out of that space into any
  discrete target are determined by their constant value.
- [Invertibility of diagonal normalization](src/categories/74-invertibility-of-diagonal-normalization.rzk.md)
  characterizes contractibility of the filler type for a Rezk target by
  pointwise invertibility of the normalization arrows.
