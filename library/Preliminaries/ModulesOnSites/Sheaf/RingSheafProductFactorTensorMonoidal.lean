/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingSheafProductFactorTensorMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackFactorization
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorRetract
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationRestrictScalars
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Restriction of scalars along the projection to a factor is monoidal
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite

universe v u t

namespace DCAG.SheafOfModules.RingSheafProductFactor

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

variable {ι : Type t} {factor : ι → Sheaf J CommRingCat.{max u v}}
  {R : Sheaf J CommRingCat.{max u v}} (hp : ProductPresentation R factor)

/-- Restriction of scalars along the projection to a factor commutes with tensor products. -/
def tensorObjIsoRestrictScalars₂ (n : ι)
    (A B : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n))) :
    letI := _root_.SheafOfModules.monoidalCategorySheafTensor R
    letI := _root_.SheafOfModules.monoidalCategorySheafTensor (factor n)
    (((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj A) ⊗
        ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj B)) ≅
      (_root_.SheafOfModules.restrictScalars (projRing hp n)).obj (A ⊗ B) := by
  letI := _root_.SheafOfModules.monoidalCategorySheafTensor R
  letI := _root_.SheafOfModules.monoidalCategorySheafTensor (factor n)
  exact (DCAG.Cohomology.MixedDerivedTensor.tensorBaseChangeLinearIso (hp.π n)
      ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj B)).app A ≪≫
    (_root_.SheafOfModules.restrictScalars (projRing hp n)).mapIso
      (MonoidalCategory.whiskerLeftIso A (extendScalarsRestrictScalarsProjRingIso hp n B))

/-- If the tensor product of `A` and `B` over the factor is the factor, then so is that over `R`. -/
def tensorObjIsoFactorModule (n : ι)
    (A B : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n)))
    (e : letI := _root_.SheafOfModules.monoidalCategorySheafTensor (factor n)
      (A ⊗ B) ≅ _root_.SheafOfModules.unit (Tensor.ringSheaf (factor n))) :
    letI := _root_.SheafOfModules.monoidalCategorySheafTensor R
    (((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj A) ⊗
        ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj B)) ≅
      factorModule hp n := by
  letI := _root_.SheafOfModules.monoidalCategorySheafTensor R
  letI := _root_.SheafOfModules.monoidalCategorySheafTensor (factor n)
  exact tensorObjIsoRestrictScalars₂ hp n A B ≪≫
    (_root_.SheafOfModules.restrictScalars (projRing hp n)).mapIso e

/-- An invertible module over a factor has a module whose tensor product with it over `R` is the
factor. -/
theorem exists_tensorObj_iso_factorModule_of_isInvertibleModule (n : ι)
    (H : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n)))
    (hH : Tensor.IsInvertibleModule (factor n) H) :
    letI := _root_.SheafOfModules.monoidalCategorySheafTensor R
    ∃ H' : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n)),
      Nonempty ((((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj H) ⊗
          ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj H')) ≅
        factorModule hp n) := by
  let := _root_.SheafOfModules.monoidalCategorySheafTensor R
  let := _root_.SheafOfModules.monoidalCategorySheafTensor (factor n)
  obtain ⟨H', ⟨e⟩⟩ := (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := (factor n).obj) (hO := (Tensor.ringSheaf (factor n)).property) H).mp hH
  exact ⟨H', ⟨tensorObjIsoFactorModule hp n H H' e⟩⟩

end DCAG.SheafOfModules.RingSheafProductFactor
