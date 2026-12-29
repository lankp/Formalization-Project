/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalModuleBaseChangeFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraDegreeZero
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.EtaleIdealSheafRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapChartHom
import Preliminaries.Tags.StacksAttribute
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact

/-!
# The flat clause of Stacks 04CQ

Let `Z' ⊆ X'` be a closed subspace of an algebraic space over a scheme `S` contained in a big
fppf site `B`, let `g : X ⟶ X'` be a morphism of algebraic spaces, and form the fibre product
square whose upper closed subspace is the inverse image `g⁻¹(Z') ⊆ X` of Stacks 083Q and whose
vertical morphism is the projection.  Stacks 04CQ asserts that the canonical map
`f^*𝒞_{Z'/X'} ⟶ 𝒞_{g⁻¹(Z')/X}` of conormal modules of Stacks 04CP is surjective, and that it is
an **isomorphism when `g` is flat**.  The surjectivity clause is
`AlgebraicGeometry.Space.epi_conormalMap` of
`StacksFrontier/AlgebraicGeometry/Spaces/ConormalModuleBaseChangeEpi.lean`.  This file proves the
flat clause.

The argument is the one of the source.  The map of conormal modules is the inverse image along
the inclusion of `g⁻¹(Z')` of the map `g^*𝓘' ⟶ 𝓘` of defining ideal sheaves, precomposed with an
isomorphism (`AlgebraicGeometry.Space.conormalMap_eq`), so it suffices that the map of ideal
sheaves is an isomorphism.  It is an epimorphism unconditionally
(`AlgebraicGeometry.Space.epi_idealSheafMap`), and the flatness of `g` is what makes it a
monomorphism: composed with the inclusion `𝓘 ⟶ 𝒪_X` it is the inverse image of the inclusion
`𝓘' ⟶ 𝒪_{X'}` followed by the map `g^*𝒪_{X'} ⟶ 𝒪_X` of structure sheaves
(`AlgebraicGeometry.Space.idealSheafMap_comp_ι`); the first factor is a monomorphism because the
inverse image of modules along a flat morphism is exact, and the second is an isomorphism.

## Main results

* `AlgebraicGeometry.Space.exactFunctor_modulePullback_of_isFlat`: the inverse image of
  modules along a morphism of algebraic spaces whose morphism of small étale ringed topoi is flat
  is exact, hence preserves monomorphisms.  This is Stacks 04JC
  (`DCAG.Sheaves.RingedToposModules.pullbackModules_exact_of_isFlatMap`) read at the morphism
  of small étale ringed topoi of Stacks 03G8; no tag is claimed, the tag being registered there.

## Implementation notes

**What "flat" means here.**  The hypothesis is that the morphism of small étale ringed topoi
induced by `g` is flat in the sense of [Stacks Project, Tag 04JB],
`AlgebraicGeometry.RingedToposHom.IsFlat` — that is, that `𝒪_X` is flat over `g⁻¹𝒪_{X'}`.  That
is the condition the source's proof uses, and it is the condition under which the development has
exactness of the inverse image of modules (Stacks 04JC).  It is *not* literally
`AlgebraicGeometry.Space.IsFlat`, the chartwise flatness of Stacks 03ML part (1): the two agree,
but no statement in this development relates them, so the clause string on the tag below names
the hypothesis actually carried.

**Why `structureSheafMap` is built by hand rather than taken from the unit comparison.**
`DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso` already gives an isomorphism
`𝒪_X ≅ g^*𝒪_{X'}`, but it is constructed by corepresentability and no description of it on
sections is available; identifying it with the chartwise pullback of regular functions would
mean computing its transpose through `unitTerminalHomEquiv`, the terminal-sections comparison of
a direct image, and the comparison of the two direct images of modules.  So the map used here is
the one with the chartwise description, defined by the same double transpose as
`AlgebraicGeometry.Space.idealSheafMap` — which is what makes
`AlgebraicGeometry.Space.idealSheafMap_comp_ι` a chartwise computation — and the unit comparison
is used only for its *existence*: composing it with `structureSheafMap` gives an epimorphism of
`𝒪_X` onto itself, and such a map is right multiplication by a global regular function which
local surjectivity makes locally invertible, so it is a monomorphism and hence, the modules on
the small étale site being a balanced category, an isomorphism.

**The abelian structure of the modules is written out once, and must stay an explicit term.**
`AlgebraicGeometry.Space.isIso_structureSheafMap` and
`AlgebraicGeometry.Space.isIso_idealSheafMap_of_isFlat` both need
`Balanced (Modules.{u, u} B S hS X.1 X.2)`, and both obtain it from the private lemma
`balanced_modules`, which uses `DCAG.SheafOfModules.ImageSubsheaf.balanced_of_abelian`.  The
abelian structure is supplied as
an explicit term — `SheafOfModules.instAbelian` fed the two sheafification instances of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian` — and **not** by
`inferInstance`.  The
reason is the one recorded at
`library/AlgebraicSpaceTheory/FlatnessOnAlgebraicSpaces/Spaces/Flat/PurityFlatInjection.lean`: those
two sheafification
instances have a universe parameter occurring only inside a `max`, so with a wide enough instance
set in scope the search for `Abelian (Modules.{u, u} …)` meets a candidate at module universe
`max (u + 1) u ?u`, reports

`stuck at solving universe constraint u + 1 =?= max (u + 1) ?u`

and *aborts* instead of backtracking.  That abort is what the three imports
`EtaleSourceModuleFMapChartHom`, `IdealSheafMapSections` and `ModulePullbackChartGeneration` —
needed for the identification of Stacks 04CP with Stacks 04CO below — would otherwise cause.  For
the same reason `AlgebraicGeometry.Space.isIso_structureSheafMap` also names the balancedness a
second time at the ringed-topos spelling of the category: the composite it feeds to
`CategoryTheory.isIso_of_mono_of_epi` is elaborated at
`SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos …).O)`,
which is the same category but not the same term as `Modules …`, so the hypothesis stated at the
site spelling does not stop that search on its own.

**The three imports for the identification of Stacks 04CP with Stacks 04CO are private, and must
stay private.**  `EtaleSourceModuleFMapChartHom`, `IdealSheafMapSections` and
`ModulePullbackChartGeneration` are imported without `public`, so they do not enter the closure of
this file's consumers.  Making any of them public re-exports the aborting candidate and breaks
three files that import this one — `ConormalAlgebraSquareMapFlatClause`,
`ConormalModuleFirstOrderThickening` and `Groupoids/More/SectionsConormalAction` — each at its own
`inferInstance` for `Abelian (Modules.{u, u} …)`, exactly as above.  Taking the imports one at a
time, the offending candidate is reachable from `EtaleSourceModulePullbackComparison` (hence from
`EtaleSourceModuleFMapChartHom`) *and* from `ModulePullbackChartGeneration`, while
`IdealSheafMapSections` alone does not expose it.  A private import still exposes it to *this*
file, which is why the two proofs above pin the instance as well; neither precaution substitutes for
the other.  The helper lemmas whose statements mention the privately imported names are therefore
`private`, and the two public results state nothing that was not already in this file's public
closure.

**The chartwise identity is crossed once.**  Both sides of
`AlgebraicGeometry.Space.idealSheafMap_comp_ι` are morphisms out of `g^*𝓘'`; the proof transposes
along the Stacks 03D7 adjunction and then along the chartwise universal property of the direct
image of Stacks 03LU, and compares the two resulting linear maps of sections on a chart diagram,
where both are pullback of regular functions.  The two transposes are moved past the two
compositions by the naturality of the adjunction bijection and by the naturality of the counit of
the chartwise universal property, exactly as in
`AlgebraicGeometry.Space.mem_range_idealSheafMap`.

## What is not proved

* **The clause is stated for flatness of the induced morphism of small étale ringed topoi**, not
  for `AlgebraicGeometry.Space.IsFlat`, the chartwise flatness of Stacks 03ML part (1).  The
  passage between the two,
  `AlgebraicGeometry.Space.IsFlat g → (smallEtaleRingedToposHom B S hS g).IsFlat`, is a
  consequence of Stacks 073C,
  `AlgebraicGeometry.Space.isFlat_iff_smallEtaleRingedToposHom_isFlat` of
  `library/Preliminaries/ModulesOnSites/Spaces/SmallEtaleFlatTopos.lean`, an equivalence, so the
  clause
  below is available for chartwise flatness by rewriting its hypothesis with it.  Its use for an
  étale morphism is `AlgebraicGeometry.Space.isFlat_smallEtaleRingedToposHom_of_isEtale` of
  `StacksFrontier/AlgebraicGeometry/Spaces/ConormalModuleEtaleRestrictionCanonical.lean`.
* **The exactness in the middle of Stacks 06BD is not proved**, and nothing here bears on it; see
  the "What is not proved" section of
  `StacksFrontier/AlgebraicGeometry/Spaces/ConormalModuleBaseChangeEpi.lean`.
* **The immersion case is not covered.**  As everywhere in this part of the development the
  clause is proved for closed subspaces; the implementation notes of
  `StacksFrontier/AlgebraicGeometry/Spaces/ConormalModule.lean` record why.
* **No tag is claimed for the identification of Stacks 04CP with Stacks 04CO.**  The
  identification is proved here with no hypothesis
  (`AlgebraicGeometry.Space.conormalMap_eq_conormalModuleEtaleRestrictionIso_hom`), but this
  development records it as the content of Stacks 04G2 and 04CQ rather than of 04CO — see the
  "What is not proved" section of
  `StacksFrontier/AlgebraicGeometry/Spaces/ConormalModuleEtaleRestriction.lean` — and no clause of
  either tag is stated by it on its own, so the bare tags stay where they are.

## References

* [Stacks Project, Tag 04CQ](https://stacks.math.columbia.edu/tag/04CQ)
* [Stacks Project, Tag 04CP](https://stacks.math.columbia.edu/tag/04CP)
* [Stacks Project, Tag 04CN](https://stacks.math.columbia.edu/tag/04CN)
* [Stacks Project, Tag 04CO](https://stacks.math.columbia.edu/tag/04CO)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04JB](https://stacks.math.columbia.edu/tag/04JB)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : AlgebraicSpaces B S hS}

/-! ### The inverse image of modules along a flat morphism -/

/-- The inverse image of modules along a flat morphism of algebraic spaces is exact. -/
theorem exactFunctor_modulePullback_of_isFlat (g : X ⟶ X')
    (hg : (smallEtaleRingedToposHom B S hS g).IsFlat) :
    exactFunctor (Modules.{u, u} B S hS X'.1 X'.2) (Modules.{u, u} B S hS X.1 X.2)
      (modulePullback B S hS g) :=
  DCAG.Sheaves.RingedToposModules.pullbackModules_exact_of_isFlatMap
    (smallEtaleRingedToposHom B S hS g) hg

end AlgebraicGeometry.Space

end
