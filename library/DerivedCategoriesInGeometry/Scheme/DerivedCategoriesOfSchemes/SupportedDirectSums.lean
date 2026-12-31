/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/SupportedDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.QuasiCoherentAdjoint
public import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import SchemeTheory.Descent.QuasiCoherent.Effective

/-!
# Direct sums of complexes with support

Let `X` be a scheme and `T ⊆ X` a subset. The subcategory `D_{QCoh,T}(𝒪_X)` of `D(𝒪_X)` is closed
under direct sums. So it has direct sums, and they are those of `D(𝒪_X)`.

## Main results

* `DCAG.Duality.Supported.derivedSupported_isClosedUnderCoproducts`
* `DCAG.Duality.Supported.quasiCoherentSupported_isClosedUnderCoproducts`
* `DCAG.Duality.Supported.hasCoproducts_quasiCoherentSupportedDerivedCategory`

## References

* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

-- The locally small derived categories of sheaves of modules.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  TopologicalSpace WeakSerre

universe w u

namespace DCAG.Duality.Supported

/-! ### Closure under colimits -/

/-- If two properties of objects are closed under colimits of shape `K`, then so is their
conjunction. -/
theorem isClosedUnderColimitsOfShape_inf {C : Type*} [Category* C] (P Q : ObjectProperty C)
    (K : Type*) [Category* K] (hP : P.IsClosedUnderColimitsOfShape K)
    (hQ : Q.IsClosedUnderColimitsOfShape K) :
    (P ⊓ Q).IsClosedUnderColimitsOfShape K where
  colimitsOfShape_le _ := by
    rintro ⟨h⟩
    exact ⟨hP.colimitsOfShape_le _ ⟨h.ofLE fun _ hx ↦ hx.1⟩,
      hQ.colimitsOfShape_le _ ⟨h.ofLE fun _ hx ↦ hx.2⟩⟩

variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)

/-- Stalks of sheaves of modules commute with direct sums ([Stacks, Tag 01AH]). -/
theorem preservesColimitsOfShape_stalkAddCommGroupFunctor (x : X) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (SheafOfModules.stalkAddCommGroupFunctor 𝒪 x) := by
  rw [← SheafOfModules.stalkFunctor_comp_forget₂]
  have := SheafOfModules.stalkFunctor_preservesColimits 𝒪 x
  infer_instance

/-! ### Direct sums of sheaves of modules with support -/

/-- A direct sum of modules supported on `T` is supported on `T`. -/
theorem supportedModules_sigmaObj {J : Type u} (M : J → SheafOfModules.{u} 𝒪)
    (hM : ∀ j, supportedModules 𝒪 T (M j)) : supportedModules 𝒪 T (∐ M) := by
  intro x hx
  have := preservesColimitsOfShape_stalkAddCommGroupFunctor 𝒪 x J
  refine IsZero.of_iso ?_
    (preservesColimitIso (SheafOfModules.stalkAddCommGroupFunctor 𝒪 x) (Discrete.functor M))
  exact IsColimit.isZero_pt (colimit.isColimit _) (Functor.isZero _ fun j ↦ hM j.as x hx)

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒪)]

/-- The subcategory `D_T(𝒪)` is closed under direct sums. -/
theorem derivedSupported_isClosedUnderCoproducts (J : Type u) :
    (derivedSupported 𝒪 T).IsClosedUnderColimitsOfShape (Discrete J) :=
  derivedCategoryB_isClosedUnderCoproducts _ _ (supportedModules_isWeakSerre 𝒪 T)
    (supportedModules_sigmaObj 𝒪 T)

end Derived

/-! ### `D_{QCoh,T}(𝒪_Z)` on an arbitrary scheme -/

section Scheme

open DCAG.AlgebraicGeometry.QuasicoherentColimits
open DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

variable (Z : Scheme.{u}) (T : Set Z)
  [HasDerivedCategory.{w} (SheafOfModules.{u} Z.ringCatSheaf)]

/-- The subcategory `D_QCoh(𝒪_Z)` is closed under direct sums ([Stacks, Tag 08DT]). -/
theorem derivedQuasiCoherent_isClosedUnderCoproducts (J : Type u) :
    (derivedQuasiCoherent Z).IsClosedUnderColimitsOfShape (Discrete J) :=
  derivedCategoryB_isClosedUnderCoproducts _ _ (isQuasicoherent_isWeakSerre Z)
    fun M hM ↦
      have (j : J) : (M j).IsQuasicoherent := hM j
      isQuasicoherent_sigma M

/-- The subcategory `D_{QCoh,T}(𝒪_Z)` is closed under direct sums. -/
theorem quasiCoherentSupported_isClosedUnderCoproducts (J : Type u) :
    (quasiCoherentSupported Z T).IsClosedUnderColimitsOfShape (Discrete J) :=
  isClosedUnderColimitsOfShape_inf _ _ _ (derivedQuasiCoherent_isClosedUnderCoproducts Z J)
    (derivedSupported_isClosedUnderCoproducts Z.ringCatSheaf T J)

/-- The category `D_{QCoh,T}(𝒪_Z)` has direct sums indexed by a type `J` in the universe of `Z`. -/
instance hasColimitsOfShape_discrete_quasiCoherentSupportedDerivedCategory (J : Type u) :
    HasColimitsOfShape (Discrete J) (QuasiCoherentSupportedDerivedCategory Z T) :=
  have := DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory
    (SheafOfModules.{u} Z.ringCatSheaf) J
  have := quasiCoherentSupported_isClosedUnderCoproducts Z T J
  inferInstance

/-- The category `D_{QCoh,T}(𝒪_Z)` has direct sums. -/
theorem hasCoproducts_quasiCoherentSupportedDerivedCategory :
    HasCoproducts.{u} (QuasiCoherentSupportedDerivedCategory Z T) := fun J ↦
  hasColimitsOfShape_discrete_quasiCoherentSupportedDerivedCategory Z T J

end Scheme

end DCAG.Duality.Supported

end
