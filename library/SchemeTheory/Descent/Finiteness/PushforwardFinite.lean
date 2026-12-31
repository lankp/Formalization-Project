/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Finiteness/PushforwardFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# Finite type and the direct image along a finite morphism

## Main results

* `AlgebraicGeometry.isFiniteType_iff_pushforward_isFiniteType`: a quasi-coherent module on the
  source of a finite morphism is of finite type if and only if its direct image is.

## References

* [Stacks Project, Tag 05B3](https://stacks.math.columbia.edu/tag/05B3)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

universe u

open CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- If the sections of `f_* F` on an affine open `V` are a finite module over `Γ(Y, V)`, then the
sections of `F` on `f ⁻¹ᵁ V` are a finite module over `Γ(X, f ⁻¹ᵁ V)`. -/
private theorem finite_sections_preimage_of_finite_pushforward (f : X ⟶ Y) [IsFinite f]
    (F : X.Modules) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : Module.Finite Γ(Y, V) Γ((Scheme.Modules.pushforward f).obj F, V)) :
    Module.Finite Γ(X, f ⁻¹ᵁ V) Γ(F, f ⁻¹ᵁ V) := by
  let _ : Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := (f.app V).hom.toAlgebra
  have : Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := f.finite_app V hV
  let _ : Module Γ(Y, V) Γ(F, f ⁻¹ᵁ V) :=
    inferInstanceAs (Module Γ(Y, V) Γ((Scheme.Modules.pushforward f).obj F, V))
  have : IsScalarTower Γ(Y, V) Γ(X, f ⁻¹ᵁ V) Γ(F, f ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite Γ(Y, V) Γ(F, f ⁻¹ᵁ V) := h
  exact Module.Finite.of_restrictScalars_finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V) Γ(F, f ⁻¹ᵁ V)

/-- If the direct image of a quasi-coherent module along a finite morphism is of finite type, then
so is the module. -/
theorem isFiniteType_of_pushforward_isFiniteType (f : X ⟶ Y) [IsFinite f] (F : X.Modules)
    [F.IsQuasicoherent]
    (h : ((Scheme.Modules.pushforward f).obj F).IsFiniteType) : F.IsFiniteType := by
  have hW (V : Y.affineOpens) : IsAffineOpen (f ⁻¹ᵁ (V : Y.Opens)) :=
    IsAffineHom.isAffine_preimage _ V.2
  refine CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn F
    (fun V : Y.affineOpens ↦ f ⁻¹ᵁ (V : Y.Opens))
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)) hW fun V ↦ ?_
  have hsec : Module.Finite Γ(X, f ⁻¹ᵁ (V : Y.Opens)) Γ(F, f ⁻¹ᵁ (V : Y.Opens)) :=
    finite_sections_preimage_of_finite_pushforward f F V.2
      (CoherentFinite.finite_sections ((Scheme.Modules.pushforward f).obj F) V.2)
  exact CoherentTFAE.isFiniteTildeOn_of_finite_specModule F _ (hW V)
    (Module.Finite.equiv (CoherentFinite.specSectionsEquiv F (hW V)).symm)

/-- A quasi-coherent module on the source of a finite morphism is of finite type if and only if
its direct image is of finite type. -/
@[stacks 05B3]
theorem isFiniteType_iff_pushforward_isFiniteType (f : X ⟶ Y) [IsFinite f] (F : X.Modules)
    [F.IsQuasicoherent] :
    F.IsFiniteType ↔ ((Scheme.Modules.pushforward f).obj F).IsFiniteType :=
  ⟨fun _ ↦ FiniteDirectImageCoherent.isFiniteType_pushforward_of_isFinite f F,
    isFiniteType_of_pushforward_isFiniteType f F⟩

end AlgebraicGeometry
