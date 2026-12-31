/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartBaseChangePresieve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# Affine charts with affine base change

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces. Every étale chart of `Y` is covered by
affine charts whose base changes along `f` are affine.

## References

* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03WI](https://stacks.math.columbia.edu/tag/03WI)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Every étale chart is covered by its affine charts -/

/-- The presieve on an étale chart `V` of the arrows to `V` with affine source. -/
def SmallEtale.affineChartPresieve (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (V : SmallEtale B S hS F) : Presieve V :=
  fun {W} _ ↦ IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)

/-- The affine charts over an étale chart cover it. -/
theorem SmallEtale.generate_affineChartPresieve_mem (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (V : SmallEtale B S hS F) :
    Sieve.generate (SmallEtale.affineChartPresieve B S hS F V) ∈
      SmallEtale.topology B S hS F V := by
  obtain ⟨I, Y, a, hYaff, hmem, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS F V
  refine GrothendieckTopology.superset_covering _ ?_ hmem
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact fun j ↦ ⟨Y j, 𝟙 _, a j, hYaff j, Category.id_comp _⟩

/-! ### Affine base change along an affine morphism -/

/-- Let `f : X ⟶ Y` be an affine morphism of algebraic spaces. Every étale chart of `Y` has a
covering presieve whose members are affine and have affine base changes along `f`. -/
theorem exists_presieve_isAffine_smallBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (haff : IsAffineHom B S hS f.hom)
    (V : SmallEtale B S hS Y.1) :
    ∃ R : Presieve V, Sieve.generate R ∈ SmallEtale.topology B S hS Y.1 V ∧
      ∀ ⦃W : SmallEtale B S hS Y.1⦄ (g : W ⟶ V), R g →
        IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj W) ∧
          IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj
            ((smallBaseChange B S hS f hf).obj W)) :=
  ⟨SmallEtale.affineChartPresieve B S hS Y.1 V,
    SmallEtale.generate_affineChartPresieve_mem B S hS Y.1 V,
    fun _ _ hW ↦ ⟨hW, isAffine_smallBaseChange_obj B S hS f hf haff _ hW⟩⟩

end AlgebraicGeometry.Space

end
