/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/ModulesStalkTensor.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.StalkComplexCriterion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorOnModels
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Basic
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# The stalk of a pulled back sheaf of modules, on germs

Let `f : X ⟶ Y` be a morphism of schemes, `N` a sheaf of modules on `Y` and `x` a point of `X`. The
isomorphism `𝒪_{X,x} ⊗ N_{f x} ≅ (f^*N)_x` sends `1 ⊗ a_{f x}` to the germ of the image of the
section `a` of `N` under the unit `N ⟶ f_* f^*N`. The stalk of a tensor product is
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped TensorProduct ChangeOfRings

universe u

namespace DCAG.ModuleSkyscraper

open AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-- The identification `𝒪_{X,x} ⊗ N_{f x} ≅ (f^*N)_x` sends `1 ⊗ germ a` to the germ of the image of
`a` under the unit of the pullback. -/
theorem pullbackStalkIso_hom_app_one_tmul (N : Y.Modules) (V : Y.Opens) (hV : f x ∈ V)
    (a : Γ(N, V)) :
    ((pullbackStalkIso f x).hom.app N).hom
        ((ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
          ((modulesStalkFunctor Y (f x)).obj N) ((N.presheaf.germ V (f x) hV) a)) =
      (((Scheme.Modules.pullback f).obj N).presheaf.germ (f ⁻¹ᵁ V) x hV)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).val.app (op V) a) := by
  have h := unit_conjugateEquiv_symm
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (modulesStalkSkyAdjunction X x))
    ((modulesStalkSkyAdjunction Y (f x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)) (pushSkyIso f x).hom N
  exact (congrFun (congrArg (fun ψ ↦ PresheafOfModules.Hom.app ψ.val (op V) a) h) ⟨hV⟩).symm

end DCAG.ModuleSkyscraper

namespace DCAG.ModuleSkyscraper

open AlgebraicGeometry DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X : Scheme.{u}} (x : X)

/-- The structure of a module over `𝒪_{X,x}` on the stalk at `x` of a sheaf of modules on a scheme.
-/
noncomputable local instance stalkModuleScheme (M : X.Modules) :
    Module (X.presheaf.stalk x) (grpStalk X.toRingedSpace M.val x) :=
  stalkModule X.toRingedSpace M.val x

end DCAG.ModuleSkyscraper
