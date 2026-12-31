/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The structure sheaf is relatively `0`-pseudo-coherent

Let `f : X ⟶ S` be a morphism of schemes locally of finite type. This file proves that `𝒪_X` is
relatively `0`-pseudo-coherent over `S` in the sense of Stacks 09UI, and deduces that the
comparison of Stacks 09VF and Stacks 09UJ at the structure sheaf —
`AlgebraicGeometry.RelativeStructureSheafComparison`, the comparison from which
`AlgebraicGeometry.pseudoCoherent_tfae_of_relativeComparison` derives the three-condition form of
Stacks 067Y — follows from its restriction to the *strictly negative* degrees, where
`AlgebraicGeometry.relativeStructureSheafComparison_of_nonpos` needs the degrees `m ≤ 0`.

That comparison is itself proved, with no hypotheses, in
`Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison`, so Stacks 067Y is
unconditional and the reductions below locate the content of the comparison rather than reducing
an open problem.

The argument is local on the base and on the source, as the definition of Stacks 09UI is: over a
compatible pair of affine opens `U ⊆ f ⁻¹ᵁ V` one chooses a closed immersion `i : U ⟶ 𝔸ⁿ_V`, and
what has to be seen is that `Ri_*𝒪_U` is `0`-pseudo-coherent on `𝔸ⁿ_V`. Since `i` is a closed
immersion, `i_*` is exact, so `Ri_*𝒪_U` is the sheaf `i_*𝒪_U` placed in degree zero; and the
comorphism `𝒪_{𝔸ⁿ_V} ⟶ i_*𝒪_U` of a closed immersion is surjective, so that sheaf receives an
epimorphism from `𝒪_{𝔸ⁿ_V}` itself. A module which receives an epimorphism from a direct summand
of a finite free module is `0`-pseudo-coherent, the approximating strictly perfect complex being
the source of that epimorphism in degree zero.

## Main results

* `HomologicalComplex.epi_homologyMap_single_map`: the degree-`j` homology of the map of complexes
  concentrated in degree `j` induced by an epimorphism is an epimorphism.
* `StrictlyPerfect.isStrictlyPerfect_single`: a direct summand of a finite free module, placed in
  a single degree, is a strictly perfect complex.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_zero_of_exists_epi`: a sheaf
  of `𝒪_X`-modules which, locally on `X`, receives an epimorphism from a direct summand of a
  finite free module is `0`-pseudo-coherent as an object of the derived category.
* `AlgebraicGeometry.Scheme.Modules.epi_unitToPushforwardObjUnit`: for a closed immersion of
  schemes `i : Z ⟶ Y` the comorphism `𝒪_Y ⟶ i_*𝒪_Z` is an epimorphism of sheaves of modules.

## Implementation notes

The approximating complex required by Stacks 08CB lives on the open subspace produced by the
local condition, so the epimorphism it is built from is asked for on that subspace as well: the
hypothesis of
`AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_single_zero_of_exists_epi` quantifies
over points of `X` and produces, near each, a direct summand of a finite free module on the
restricted ringed space together with an epimorphism onto the restriction of the given module.
The comparison between "the complex concentrated in degree zero, restricted" and "the restriction,
placed in degree zero" is `HomologicalComplex.singleMapHomologicalComplex`; it is introduced
through a `have` carrying the reduced type, because the natural isomorphism's own type is phrased
with composites of functors and a goal mentioning it is then not type-correct at `implicit`
transparency, which makes `rw` fail.

Epimorphy of the comorphism of a closed immersion is not reproved here. Local surjectivity of the
comorphism as a map of sheaves of commutative rings is
`DCAG.ClosedImmersion.isLocallySurjective_c_toShHom`, and what is added is the passage to the
category of sheaves of modules: `SheafOfModules.unitToPushforwardObjUnit_val_app_apply` makes the
map on sections of `SheafOfModules.unitToPushforwardObjUnit` literally the map on sections of the
comorphism, so the two image sieves of `CategoryTheory.Presheaf.imageSieve` coincide and the
covering condition transfers unchanged; `DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective`
then gives the epimorphism.

All the ringed-space statements are at the `StrictlyPerfect.OXMod` spelling of the category of
modules, and `AlgebraicGeometry.Scheme.Modules.pushforward i` is definitionally
`SheafOfModules.pushforward i.toRingCatSheafHom`, so the structure-sheaf comorphism can be handed
directly to them. Writing the binders at that spelling, rather than at
`AlgebraicGeometry.Scheme.Modules`, is what lets instance synthesis for `HasDerivedCategory`
succeed here.

What the comparison asserts is exactly its negative range. In the degrees `m ≥ 0` both sides of
the comparison hold outright — the right-hand side by
`AlgebraicGeometry.isModuleRelativelyPseudoCoherentFrom_appLE_of_nonneg` and the left-hand side by
`AlgebraicGeometry.Scheme.Hom.isModulePseudoCoherentFrom_of_pos` together with
`AlgebraicGeometry.Scheme.Hom.isModulePseudoCoherentFrom_unit_zero` below — so the equivalence
there has no content, and each of the two implications between conditions (2) and (3) of
Stacks 067Y uses the comparison only in the degrees `m < 0`. No declaration here carries a
`stacks` tag: the statements about Stacks 067Y below are conditional, and the `067Y` tag sits on
the unconditional `AlgebraicGeometry.pseudoCoherent_tfae_three`.

## References

* [The Stacks Project, Lemma 36.60.1 (067Y)](https://stacks.math.columbia.edu/tag/067Y)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.5 (09UJ)](https://stacks.math.columbia.edu/tag/09UJ)
* [The Stacks Project, Lemma 36.61.8 (09VF)](https://stacks.math.columbia.edu/tag/09VF)
* [The Stacks Project, Definition 20.46.4 (08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [The Stacks Project, Definition 20.46.1 (08C4)](https://stacks.math.columbia.edu/tag/08C4)
* [The Stacks Project, Lemma 36.37.3 (0E2K)](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe v u d

namespace HomologicalComplex

end HomologicalComplex

namespace StrictlyPerfect

end StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

open StrictlyPerfect

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

/-- **The comorphism of a closed immersion of schemes is surjective, in the category of sheaves of
modules.** For a closed immersion `i : Z ⟶ Y` the canonical map `𝒪_Y ⟶ i_*𝒪_Z` is an
epimorphism of `𝒪_Y`-modules.

An epimorphism of sheaves of modules is a locally surjective morphism of the underlying presheaves
of abelian groups, and the map on sections of `SheafOfModules.unitToPushforwardObjUnit` is the map
on sections of the comorphism, whose local surjectivity is
`DCAG.ClosedImmersion.isLocallySurjective_c_toShHom`; the image sieves of
`CategoryTheory.Presheaf.imageSieve` are therefore the same sieves and the covering condition
transfers. -/
public theorem epi_unitToPushforwardObjUnit {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] :
    Epi (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom) :=
  DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
    ⟨fun {V} s ↦ (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i).imageSieve_mem (U := V) s⟩

end AlgebraicGeometry.Scheme.Modules

end
