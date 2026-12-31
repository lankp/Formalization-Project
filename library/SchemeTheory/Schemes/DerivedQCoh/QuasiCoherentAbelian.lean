/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/QuasiCoherentAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# The quasi-coherent modules on `Spec R` form an abelian category

## Main results

* `DCAG.DerivedQCoh.isQuasicoherent_prod`: the product of two quasi-coherent modules on `Spec R` is
  quasi-coherent.
* `DCAG.DerivedQCoh.abelianQuasiCoherent`: the quasi-coherent modules on `Spec R` form an abelian
  category.

## References

* [Stacks Project, Tag 01IC](https://stacks.math.columbia.edu/tag/01IC)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry
open scoped ZeroObject

universe u

namespace DCAG.DerivedQCoh

variable (R : CommRingCat.{u})

/-- The product of two quasi-coherent `𝒪_{Spec R}`-modules is quasi-coherent. -/
theorem isQuasicoherent_prod {M N : SheafOfModules.{u} (Spec R).ringCatSheaf}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) : (M ⨯ N).IsQuasicoherent := by
  obtain ⟨a, ⟨eM⟩⟩ : (tilde.functor R).essImage M := by rw [essImage_tilde]; exact hM
  obtain ⟨b, ⟨eN⟩⟩ : (tilde.functor R).essImage N := by rw [essImage_tilde]; exact hN
  have : PreservesFiniteLimits (tilde.functor R) :=
    AlgebraicGeometry.tilde.preservesFiniteLimits R
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (PreservesLimitPair.iso (tilde.functor R) a b ≪≫ prod.mapIso eM eN) inferInstance

/-- The zero module is quasi-coherent. -/
instance containsZero_isQuasicoherent :
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ContainsZero :=
  ⟨(tilde.functor R).obj 0, (tilde.functor R).map_isZero (isZero_zero _), inferInstance⟩

/-- The quasi-coherent `𝒪_{Spec R}`-modules are closed under binary products. -/
instance isClosedUnderBinaryProducts_isQuasicoherent :
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro _ ⟨h⟩
    have hlim : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) (limit h.diag) :=
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
        (HasLimit.isoOfNatIso (diagramIsoPair h.diag)).symm
        (isQuasicoherent_prod R (h.prop_diag_obj ⟨WalkingPair.left⟩)
          (h.prop_diag_obj ⟨WalkingPair.right⟩))
    exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (h.isLimit.conePointUniqueUpToIso (limit.isLimit h.diag)).symm hlim

/-- The quasi-coherent `𝒪_{Spec R}`-modules are closed under finite products. -/
instance isClosedUnderFiniteProducts_isQuasicoherent :
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).IsClosedUnderFiniteProducts :=
  IsClosedUnderFiniteProducts.mk'

/-- The quasi-coherent modules on `Spec R` form an abelian category. -/
@[stacks 01IC "abelian category"]
instance abelianQuasiCoherent :
    Abelian (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
  inferInstance

end DCAG.DerivedQCoh
