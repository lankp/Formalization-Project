/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SurjectiveFinitePresentationSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectsDirected
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Presentable.Directed
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# Approximation on a quasi-compact quasi-separated algebraic space

Two approximation statements of Stacks, Section 70.9 are treated here.

**Stacks 086Y.** A finite type quasi-coherent `𝒪_X`-module on a quasi-compact and
quasi-separated algebraic space is a *directed colimit* of `𝒪_X`-modules of finite presentation
whose transition maps are all surjective.

**Stacks 082A.** A quasi-coherent `𝒪_X`-algebra on such a space is a *directed colimit* of
finitely presented quasi-coherent `𝒪_X`-algebras.

## The direction of the limit

Stacks 086Y is stated in the source with the symbol `lim`, but its own proof ends with
"`ℱ = colim 𝒢_i/𝒦_a` is a solution to the problem posed by the lemma": the system is a
*filtered colimit* whose transition maps are surjective, and the scheme-level counterpart
Stacks 086M — formalized in this tree as
`AlgebraicGeometry.exists_directed_colimit_finitePresentation_with_epi_maps` — is stated as a
colimit over a directed poset.  That is the reading taken here.  Stacks 082A says
"directed colimit" outright.  Both conclusions below are therefore colimits over a directed
poset, and for Stacks 086Y the surjectivity of every transition map is part of the
conclusion.

## Implementation notes

### Why the quotients are one cokernel

The system `j ↦ G/𝒦_j` is not built stage by stage.  The inclusions `𝒦_j ⟶ 𝒦 ⟶ G` assemble
into a single natural transformation `β : A ⟶ (Functor.const J).obj G` in the functor category,
and the system is `cokernel β`.  Two things then come for free, and they are the two
conclusions that are easy to get wrong.  Surjectivity of the transition maps is
`DCAG.DirectedCokernelSystem.epi_cokernel_map`: the transition map is preceded by the
epimorphism `(cokernel.π β).app j` and the composite is the epimorphism
`(cokernel.π β).app j'`.  And the colimit is `M` itself, because a cocone on `cokernel β`
restricts to a map out of `G` killing `kernel p`, which factors through the epimorphism `p`
uniquely.

### The carried inputs of Stacks 086Y, and why each is general

Three hypotheses are carried.  Each is quantified over its own modules, none has the
conclusion of this theorem as its consequent, and none mentions the module `M` of the
statement.

* `h07V9` is **Stacks 07V9**, that a quasi-coherent module on a quasi-compact and
  quasi-separated algebraic space is a filtered colimit of modules of finite presentation.  It
  is spelled exactly as the hypothesis `h07V9` of
  `AlgebraicGeometry.Space.isColimit_finiteTypeQuasicoherentSubobjectCocone_of_filteredColimit`,
  which is
  the form in which this tree already carries that tag, so one discharge serves both.  Stacks
  07V9 *is* proved in this tree, as
  `AlgebraicGeometry.Space.isFilteredColimit_isFinitePresentation_of_isQuasiCompactSpace`, over
  its own seven cited inputs; that theorem concludes Mathlib's
  `SheafOfModules.IsFinitePresentation` over an index category in `Type (u + 1)`, whereas the
  spelling here asks for `SheafOfModules.IsFinitePresentationOnSite` over a small index
  category.  The two renderings of Stacks 03DL(7) are compared in
  `AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isFinitePresentationOnSite`, but
  that bridge needs the structure sheaf to take values in `RingCat.{max u v}`, which on the
  small étale site of an algebraic space is `RingCat.{u + 1}` and not the `RingCat.{u}` the
  structure sheaf actually has.  So the spelling carried here is not deduced from that
  theorem, and is disclosed in the tag's clause as the small-index on-site form.
* `hstage` is the step of the source's proof that uses finite type: some stage of a filtered
  colimit presentation of a finite type quasi-coherent module already surjects onto it.  The
  source proves it by choosing an étale surjection `U ⟶ X` with `U` affine and finitely many
  sections of `ℱ` over `U` generating `ℱ|_U`, which lift to a stage because `U` is affine.
  Over a topological space this is Stacks 01BB, proved as
  `DCAG.SheafOfModules.exists_epi_to_colimit_of_isFiniteType`; that result is about a
  quasi-compact *space*, not a site, and the étale-chart form is not in this tree.
* `hcoker` is **Stacks 0H98**, that the cokernel of a map from a finite type module to a module
  of finite presentation is of finite presentation.  Stacks 0H98 is proved for an arbitrary
  ringed site, as `DCAG.SheafOfModules.LocalCokernel.isFinitePresentation_cokernel`, but in
  Mathlib's `SheafOfModules.IsFinitePresentation`; by the universe obstruction of the previous
  paragraph that does not transfer to the on-site rendering used here, so the on-site form is
  carried.  Its source module is asked to be of finite type in Mathlib's sense, which is what
  `AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectProperty` supplies.

Everything else the source's proof uses is discharged from the tree: quasi-coherence of the
kernel of a map of quasi-coherent modules, by
`AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_isCartesian` together with
Descent, Proposition 03DX(2); the directedness and the colimit property of the diagram of
finite type quasi-coherent submodules of that kernel, which is Stacks 0829, by
`AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject` and
`AlgebraicGeometry.Space.isColimit_finiteTypeQuasicoherentSubobjectCocone_of_filteredColimit`; and
the
invariance of finite presentation under isomorphism, by
`SheafOfModules.IsFinitePresentationOnSite.of_iso`.  The abelian structure of the category of
`𝒪_X`-modules is Mathlib's `SheafOfModules.instAbelian`, available at the universes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulesAbelian.lean`, which is
where the kernels and
cokernels used throughout come from.

### What Stacks 082A rests on

The source's proof of Stacks 082A writes the algebra's underlying module as a directed colimit
of finitely presented modules, forms the symmetric algebra `ℬ_i = Sym(ℱ_i)`, takes the kernel
ideal `ℐ_i` of `ℬ_i ⟶ 𝒜`, writes `ℐ_i` as the colimit of its finite type quasi-coherent
submodules and divides.  Of that route this tree has the symmetric algebra of a module on an
algebraic space, `AlgebraicGeometry.Space.symmetricAlgebraSheaf`, but neither its
quasi-coherence, nor the quotient of an algebra sheaf by an ideal, nor any image factorization
in `AlgebraicGeometry.Space.AlgebraSheaf` — the category has a kernel pair and nothing more,
and the universe gap between the structure sheaf and the algebra's sections is what blocks the
missing pieces, as the module documentation of
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/Spaces/FiniteTypeSubalgebras.lean` records for
Stacks 082B.
So for Stacks 082A only the final step of the source's argument is proved here: the passage
from a *filtered* system of finitely presented quasi-coherent algebras with colimit `𝒜` to a
*directed* one, which is the word "directed" in the statement.  The filtered system itself is
the hypothesis `hfiltered`, and the tag's clause says so.

## References

* [Stacks Project, Tag 086Y](https://stacks.math.columbia.edu/tag/086Y)
* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 086M](https://stacks.math.columbia.edu/tag/086M)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 0H98](https://stacks.math.columbia.edu/tag/0H98)
* [Stacks Project, Tag 01BB](https://stacks.math.columbia.edu/tag/01BB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t u v v' w w' c wC

namespace DCAG.DirectedCokernelSystem

/-! ### Reindexing a filtered colimit by a directed poset -/

section Reindex

variable {C : Type c} [Category.{wC, c} C]

/-- Whiskering a colimit cocone with a final functor leaves it a colimit cocone, in the shape
in which the reindexing below consumes it.

This is `CategoryTheory.Functor.Final.isColimitWhiskerEquiv`, stated as a named lemma over
abstract data so that the reindexing theorem instantiates it instead of re-elaborating it. -/
noncomputable def isColimit_whiskerLeft {I : Type v'} [Category.{w', v'} I] {J : Type v}
    [Category.{w, v} J] (r : I ⥤ J) [r.Final] (Q : J ⥤ C) (M : C)
    (q : Q ⟶ (Functor.const J).obj M)
    (hq : IsColimit (Cocone.mk M q)) :
    IsColimit (Cocone.mk M (Functor.whiskerLeft r q)) :=
  (Functor.Final.isColimitWhiskerEquiv r (Cocone.mk M q)).symm hq

end Reindex

end DCAG.DirectedCokernelSystem

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The category of `𝒪_X`-modules with sections in the universe of the schemes is abelian.

This is Mathlib's `SheafOfModules.instAbelian` at the universes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulesAbelian.lean`.  It is named
once, as a local
instance, so that the kernels and cokernels of the statements below are found without instance
search having to rediscover the sheafification instances each time. -/
noncomputable local instance abelian_modules_of_algebraicSpace :
    Abelian (Modules.{u, u} B S hS X hX) :=
  SheafOfModules.instAbelian
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O))

end AlgebraicGeometry.Space

end
