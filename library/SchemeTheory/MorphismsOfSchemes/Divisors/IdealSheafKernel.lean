/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/QuasicoherentIdealSheafData/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import SchemeTheory.ConstructionsOfSchemes.SheafComplexLocality.Basic

/-!
# Sheaves of ideals and the kernel of `𝒪_X ⟶ i_* 𝒪_Z`

## Main definitions

* `DCAG.Divisors.structureModuleHom`: the map `𝒪_X ⟶ i_* 𝒪_Z` of a morphism `i : Z ⟶ X`.
* `DCAG.Divisors.toIdealSheafOfKer`: the map from a sheaf of ideals on which it vanishes to its
  kernel.

## References

* [Stacks Project, Tag 01QQ](https://stacks.math.columbia.edu/tag/01QQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

section Ker

variable {Z : Scheme.{u}} (J : (SheafOfModules.unit X.ringCatSheaf).Submodule) (i : Z ⟶ X)

/-- The map `𝒪_X ⟶ i_* 𝒪_Z` of a morphism `i : Z ⟶ X`, as a map of sheaves of modules. -/
abbrev structureModuleHom : SheafOfModules.unit X.ringCatSheaf ⟶
    (SheafOfModules.pushforward i.toRingCatSheafHom).obj (SheafOfModules.unit Z.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

/-- For a sheaf of ideals `𝒥` on which `𝒪_X ⟶ i_* 𝒪_Z` vanishes, the map from `𝒥` to its kernel. -/
def toIdealSheafOfKer
    (hJ : ∀ (V : X.Opens) (s : Γ(X, V)), s ∈ J.obj (op V) → i.app V s = 0) :
    J.toSheafOfModules ⟶ kernel (structureModuleHom i) :=
  kernel.lift (structureModuleHom i) J.ι (by
    refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext (funext fun V ↦ ?_))
    exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ hJ V.unop y.1 y.2))

/-- The map `toIdealSheafOfKer` commutes with the inclusions in `𝒪_X`. -/
@[reassoc]
lemma toIdealSheafOfKer_ι
    (hJ : ∀ (V : X.Opens) (s : Γ(X, V)), s ∈ J.obj (op V) → i.app V s = 0) :
    toIdealSheafOfKer J i hJ ≫ kernel.ι (structureModuleHom i) = J.ι :=
  kernel.lift_ι _ _ _

end Ker

end DCAG.Divisors
