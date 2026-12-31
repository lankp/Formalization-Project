/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionStructureSheafCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceQuotientQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation

/-!
# The direct image of the structure sheaf along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces. The `𝒪_X`-module `i_*𝒪_Z` is the quotient
of `𝒪_X` by the ideal of `Z`. It is quasi-coherent, and it is coherent if `X` is locally Noetherian.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 07UD](https://stacks.math.columbia.edu/tag/07UD)
* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Tag 09RP](https://stacks.math.columbia.edu/tag/09RP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Z : AlgebraicSpaces B S hS}

/-- The direct image `i_*𝒪_Z` as an `𝒪_X`-module. -/
def structureSheafPushforward (i : Z ⟶ X) : Modules.{u, u} B S hS X.1 X.2 :=
  (modulePushforward B S hS i).obj (SheafOfModules.unit (structureRingSheaf B S hS Z))

/-- The canonical map `𝒪_X ⟶ i_*𝒪_Z` of `𝒪_X`-modules. -/
def pushforwardStructureProjection (i : Z ⟶ X) :
    SheafOfModules.unit (structureRingSheaf B S hS X) ⟶ structureSheafPushforward B S hS i where
  val.app U := ModuleCat.homMk
    ((forget₂ RingCat AddCommGrpCat).map ((structureSharp B S hS i).hom.app U)) (fun r ↦ by
      ext m
      exact (((structureSharp B S hS i).hom.app U).hom.map_mul r m).symm)
  val.naturality g := by
    ext
    exact ConcreteCategory.congr_hom ((structureSharp B S hS i).hom.naturality g) _

/-- The map `𝒪_X ⟶ i_*𝒪_Z` is the structure map of `i` on sections. -/
@[simp]
theorem pushforwardStructureProjection_val_app_apply (i : Z ⟶ X)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : (structureRingSheaf B S hS X).obj.obj U) :
    (pushforwardStructureProjection B S hS i).val.app U a =
      (structureSharp B S hS i).hom.app U a :=
  rfl

/-- The map `𝒪_X ⟶ i_*𝒪_Z` on sections, as a function, is the structure map of `i`. -/
theorem pushforwardStructureProjection_val_app_hom_eq (i : Z ⟶ X)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    ⇑(ConcreteCategory.hom ((pushforwardStructureProjection B S hS i).val.app U)) =
      ⇑(ConcreteCategory.hom ((structureSharp B S hS i).hom.app U)) :=
  rfl

/-- The kernel of `𝒪_X ⟶ i_*𝒪_Z` is the kernel ideal sheaf of `i`. -/
theorem ker_pushforwardStructureProjection (i : Z ⟶ X) :
    SheafOfModules.Submodule.ker (pushforwardStructureProjection B S hS i) =
      kernelIdealSheaf B S hS i := by
  apply SheafOfModules.Submodule.ext
  rfl

/-- Let `i : Z ⟶ X` be a closed immersion. The map `𝒪_X ⟶ i_*𝒪_Z` is an epimorphism. -/
theorem epi_pushforwardStructureProjection (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    Epi (pushforwardStructureProjection B S hS i) := by
  have h : Presheaf.IsLocallySurjective (SmallEtale.topology B S hS X.1)
      (structureSharp B S hS i).hom :=
    isLocallySurjective_structureSharp B S hS i hi
  rw [Presheaf.isLocallySurjective_iff_whisker_forget] at h
  exact DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
    ⟨fun {_} s ↦ h.imageSieve_mem s⟩

/-- Let `𝓘` be the kernel ideal sheaf of `i`. The sequence `𝓘 ⟶ 𝒪_X ⟶ i_*𝒪_Z` is exact on the
sections over every étale chart. -/
theorem exact_val_app_pushforwardStructureProjection (i : Z ⟶ X)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    Function.Exact ((kernelIdealSheaf B S hS i).ι.val.app U)
      ((pushforwardStructureProjection B S hS i).val.app U) := by
  intro y
  refine ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact x.2

/-- Let `i : Z ⟶ X` be a closed immersion. The map `𝒪_X ⟶ i_*𝒪_Z` is surjective on the sections over
an affine étale chart. -/
theorem surjective_pushforwardStructureProjection_val_app_of_isAffine (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left)) :
    Function.Surjective ((pushforwardStructureProjection B S hS i).val.app (op U)) := by
  rw [pushforwardStructureProjection_val_app_hom_eq]
  exact surjective_structureSharp_app_of_isAffine B S hS i hi U hU

/-- Let `i : Z ⟶ X` be a closed immersion. The module `i_*𝒪_Z` is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_structureSheafPushforward (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    IsCartesianOnAffineCharts (structureSheafPushforward B S hS i) :=
  isCartesianOnAffineCharts_cokernel (kernelIdealSheaf B S hS i).ι
    (pushforwardStructureProjection B S hS i)
    (fun U hU ↦ surjective_pushforwardStructureProjection_val_app_of_isAffine B S hS i hi U hU)
    (fun U _ ↦ exact_val_app_pushforwardStructureProjection B S hS i (op U))
    (isCartesianOnAffineCharts_kernelIdealSheaf B S hS i
      (isQuasiCompact_of_isClosedImmersion' B S hS hi))
    isCartesianOnAffineCharts_unit

/-- Let `i : Z ⟶ X` be a closed immersion. The module `i_*𝒪_Z` is quasi-coherent. -/
theorem isQuasicoherentOnSite_structureSheafPushforward (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    (structureSheafPushforward B S hS i).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_structureSheafPushforward B S hS i hi)

/-- Let `i : Z ⟶ X` be a closed immersion to a locally Noetherian algebraic space. The module
`i_*𝒪_Z` is coherent. -/
theorem isCoherent_structureSheafPushforward
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    IsCoherent B S hS X.1 X.2 (structureSheafPushforward B S hS i) := by
  have hfact : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hX⟩
  have hepi : Epi (pushforwardStructureProjection B S hS i) :=
    epi_pushforwardStructureProjection B S hS i hi
  exact @isCoherent_of_epi_of_isQuasicoherentOnSite B S hS X.1 X.2 hfact _ _
    (pushforwardStructureProjection B S hS i) hepi
    (isQuasicoherentOnSite_structureSheafPushforward B S hS i hi)
    (isCoherent_structureSheaf B S hS X.1 X.2)

end AlgebraicGeometry.Space

end
