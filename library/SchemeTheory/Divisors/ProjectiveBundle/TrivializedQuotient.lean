/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TrivializedQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Trivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection

/-!
# A quotient trivialized on an open

Let `q : F ⟶ L` be a morphism of modules on a scheme `X` and `e` a trivialization of `L` over an
open `U`. By the adjunction between restriction and direct image they give a morphism `F ⟶
(U.ι)_*𝒪_U`. If `q` is surjective on the sections over `U`, then some section of `F` over `U` has
image `1`.

## Main definitions

* `DCAG.RelativeProj.trivializedQuotientHom`: the morphism `F ⟶ (U.ι)_*𝒪_U`.

## Main results

* `DCAG.RelativeProj.exists_app_trivializedQuotientHom_eq_one`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} (U : X.Opens) (q : F ⟶ L)
  (e : L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))

/-- The morphism `F ⟶ (U.ι)_*𝒪_U` given by `q : F ⟶ L` and a trivialization of `L` over `U`. -/
public def trivializedQuotientHom : F ⟶ pushforwardUnit U.ι :=
  (Scheme.Modules.restrictAdjunction U.ι).homEquiv F
      (SheafOfModules.unit U.toScheme.ringCatSheaf)
    ((Scheme.Modules.restrictFunctor U.ι).map q ≫ (restrictIsoUnitOfOverIsoUnit U L e).hom)

/-- The value of `trivializedQuotientHom U q e` on a section over `U` is the trivialization applied
to its image under `q`. -/
public theorem ofPushforwardUnit_trivializedQuotientHom_app (m : Γ(F, U)) :
    ofPushforwardUnit U.ι ((trivializedQuotientHom U q e).val.app (op U) m) =
      ofPushforwardUnit U.ι (W := op U)
        ((restrictIsoUnitOfOverIsoUnit U L e).hom.val.app (op (U.ι ⁻¹ᵁ U))
          (q.val.app (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ U)))
            (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op m))) :=
  rfl

/-- If `q` is surjective on the sections over `U`, then some section of `F` over `U` has image `1`
under `trivializedQuotientHom U q e`. -/
public theorem exists_app_trivializedQuotientHom_eq_one
    (hq : Function.Surjective (q.val.app (op U))) :
    ∃ m : Γ(F, U), ofPushforwardUnit U.ι
      ((trivializedQuotientHom U q e).val.app (op U) m) = 1 := by
  have heq : U.ι ''ᵁ (U.ι ⁻¹ᵁ U) = U := by simp
  let one : Γ(SheafOfModules.unit U.toScheme.ringCatSheaf, U.ι ⁻¹ᵁ U) :=
    (1 : U.toScheme.ringCatSheaf.obj.obj (op (U.ι ⁻¹ᵁ U)))
  obtain ⟨y, hy⟩ : ∃ y, (restrictIsoUnitOfOverIsoUnit U L e).hom.val.app (op (U.ι ⁻¹ᵁ U)) y =
      one :=
    ⟨(restrictIsoUnitOfOverIsoUnit U L e).inv.val.app (op (U.ι ⁻¹ᵁ U)) one,
      congrArg (fun φ : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶
          SheafOfModules.unit U.toScheme.ringCatSheaf ↦ φ.val.app (op (U.ι ⁻¹ᵁ U)) one)
        (restrictIsoUnitOfOverIsoUnit U L e).inv_hom_id⟩
  have hq' : Function.Surjective (q.val.app (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ U)))) := by
    rw [heq]; exact hq
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Γ(F, U.ι ''ᵁ (U.ι ⁻¹ᵁ U)),
      q.val.app (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ U))) m₀ = y := hq' y
  refine ⟨F.presheaf.map (homOfLE heq.ge).op m₀, ?_⟩
  have hres : F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op
      (F.presheaf.map (homOfLE heq.ge).op m₀) = m₀ := by
    rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp,
      show ((homOfLE heq.ge).op ≫ (homOfLE (U.ι.image_preimage_le U)).op) =
        𝟙 (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ U))) from Subsingleton.elim _ _,
      F.presheaf.map_id, ConcreteCategory.id_apply]
  exact (ofPushforwardUnit_trivializedQuotientHom_app U q e _).trans
    (congrArg (ofPushforwardUnit U.ι (W := op U)) ((congrArg _
      ((congrArg _ hres).trans hm₀)).trans hy))

end DCAG.RelativeProj

end
