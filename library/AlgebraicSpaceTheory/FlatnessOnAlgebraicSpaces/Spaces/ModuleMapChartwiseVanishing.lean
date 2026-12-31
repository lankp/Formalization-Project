/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleMapChartwiseVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroQuasiCompact

/-!
# A morphism of modules that vanishes on affine étale charts is zero

## Main results

* `AlgebraicGeometry.Space.Modules.eq_zero_of_forall_app_isAffine_eq_zero`: a morphism of modules on
  an algebraic space is zero if it is zero on the sections over every affine scheme étale over the
  space.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Modules

/-- A morphism of modules on an algebraic space is zero if it is zero on the sections over every
affine scheme étale over the space. -/
theorem eq_zero_of_forall_app_isAffine_eq_zero {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N)
    (h : ∀ U : SmallEtale B S hS X.1, IsAffine (chartScheme U) → φ.val.app (op U) = 0) :
    φ = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
    (LinearMap.ext fun a ↦ ?_))
  obtain ⟨I, V, π, hV, hπ, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS X.1 U.unop
  refine ((Presieve.isSeparatedFor_iff_generate (R := Presieve.ofArrows V π)).2
    (DCAG.SheafOfModules.isSeparated_presheaf N _ hπ)).ext ?_
  rintro _ _ ⟨j⟩
  refine (PresheafOfModules.naturality_apply φ.val (π j).op a).symm.trans ?_
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h (V j) (hV j))) _).trans ?_
  exact (map_zero (N.val.presheaf.map (π j).op).hom).symm

end Modules

end AlgebraicGeometry.Space

end
