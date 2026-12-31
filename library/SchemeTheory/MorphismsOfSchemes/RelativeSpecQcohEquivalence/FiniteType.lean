/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecQcohEquivalence/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.AffineSections
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecQcohEquivalence.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec

/-!
# Modules of finite type on a relative spectrum

Let `𝒜` be a quasi-coherent `𝒪_X`-algebra with relative spectrum `π : Spec_X 𝒜 ⟶ X`. A
quasi-coherent module on `Spec_X 𝒜` is of finite type if its direct image is an `𝒜`-module of finite
type.

## Main results

* `DCAG.AffineAlgebraEquivalence.isFiniteType_of_isFiniteType_pushforward`: the statement for a
  module on `Spec_X 𝒜`.
* `DCAG.AffineAlgebraEquivalence.isFiniteType_inverse_obj`: the module on `Spec_X 𝒜` of an
  `𝒜`-module of finite type is of finite type.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AffineAlgebraEquivalence

noncomputable section

variable {X : Scheme.{u}} (A : AlgebraSheaf X) [AlgebraSheaf.IsQuasicoherent A]

/-- The `𝒜(U)`-algebra structure on the sections of `Spec_X 𝒜` over `π⁻¹U`. -/
@[instance_reducible]
def algebraSectionsPreimage (U : X.Opens) :
    Algebra ↥(AlgebraSheaf.sections A U) Γ(relativeSpec A, relativeSpecToBase A ⁻¹ᵁ U) :=
  ((pushforwardRingIso A).inv.hom.app (op U)).hom.toAlgebra

variable (G : (relativeSpec A).Modules) [G.IsQuasicoherent]

/-- A quasi-coherent module on `Spec_X 𝒜` as an object of the category of quasi-coherent modules. -/
def qcohObj : (SheafOfModules.isQuasicoherent (relativeSpec A).ringCatSheaf).FullSubcategory :=
  ⟨G, ‹G.IsQuasicoherent›⟩

/-- If the sections over `U` of the direct image of `𝒢` are a finite `𝒜(U)`-module, the sections of
`𝒢` over `π⁻¹U` are a finite module over those of `Spec_X 𝒜`. -/
theorem module_finite_sections_preimage (U : X.Opens)
    (h : letI := DCAG.AlgebraicGeometry.QcohOverAlgebra.moduleSections A
          ((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).obj U
        Module.Finite ↥(AlgebraSheaf.sections A U)
          Γ(DCAG.AlgebraicGeometry.QcohOverAlgebra.baseModule A
            ((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).obj, U)) :
    Module.Finite Γ(relativeSpec A, relativeSpecToBase A ⁻¹ᵁ U)
      Γ(G, relativeSpecToBase A ⁻¹ᵁ U) := by
  let := algebraSectionsPreimage A U
  let : Module ↥(AlgebraSheaf.sections A U) Γ(G, relativeSpecToBase A ⁻¹ᵁ U) :=
    DCAG.AlgebraicGeometry.QcohOverAlgebra.moduleSections A
      ((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).obj U
  have : Module.Finite ↥(AlgebraSheaf.sections A U)
      Γ(G, relativeSpecToBase A ⁻¹ᵁ U) := h
  have : IsScalarTower ↥(AlgebraSheaf.sections A U)
      Γ(relativeSpec A, relativeSpecToBase A ⁻¹ᵁ U)
      Γ(G, relativeSpecToBase A ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.Finite.of_restrictScalars_finite ↥(AlgebraSheaf.sections A U) _ _

/-- A quasi-coherent module on `Spec_X 𝒜` is of finite type if its direct image is an `𝒜`-module of
finite type. -/
theorem isFiniteType_of_isFiniteType_pushforward
    (hft : ((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).obj.IsFiniteType) :
    G.IsFiniteType := by
  have := hft
  have : (((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).obj).IsQuasicoherent :=
    ((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).property
  obtain ⟨κ, W, hcov, hWaff, hfin⟩ :=
    DCAG.AlgebraicGeometry.QcohOverAlgebra.exists_affineCover_module_finite A
      ((relativeSpecQcohEquivalence A).functor.obj (qcohObj A G)).obj
  exact DCAG.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections_affineOpens
    G (fun j ↦ relativeSpecToBase A ⁻¹ᵁ W j)
    (hcov.comap (relativeSpecToBase A).base.hom)
    (fun j ↦ isAffineOpen_preimage_relativeSpecToBase A ⟨W j, hWaff j⟩)
    fun j ↦ module_finite_sections_preimage A G (W j) (hfin j)

/-- The quasi-coherent module on `Spec_X 𝒜` with direct image a given `𝒜`-module of finite type is
of finite type. -/
theorem isFiniteType_inverse_obj
    (N : (SheafOfModules.isQuasicoherent (AlgebraSheaf.ringSheaf A)).FullSubcategory)
    (hft : N.obj.IsFiniteType) :
    (((relativeSpecQcohEquivalence A).inverse.obj N).obj).IsFiniteType := by
  have : (((relativeSpecQcohEquivalence A).inverse.obj N).obj).IsQuasicoherent :=
    ((relativeSpecQcohEquivalence A).inverse.obj N).property
  have := hft
  refine isFiniteType_of_isFiniteType_pushforward A
    ((relativeSpecQcohEquivalence A).inverse.obj N).obj ?_
  have e : N.obj ≅ ((relativeSpecQcohEquivalence A).functor.obj
      ((relativeSpecQcohEquivalence A).inverse.obj N)).obj :=
    ((SheafOfModules.isQuasicoherent (AlgebraSheaf.ringSheaf A)).ι.mapIso
      ((relativeSpecQcohEquivalence A).counitIso.app N)).symm
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u} e

end

end DCAG.AffineAlgebraEquivalence
