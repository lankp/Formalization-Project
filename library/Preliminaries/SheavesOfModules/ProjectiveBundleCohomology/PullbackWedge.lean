/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/PullbackWedge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerWedgeQuotient
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SheavesOfModules.PullbackTensor.UniversalGradedAlgebra
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic

/-!
# Pullback of exterior powers and of the wedge maps

Let `f : X ⟶ Y` be a morphism of ringed spaces, `K ⟶ F` a morphism of sheaves of `𝒪_Y`-modules
and `K' ⟶ F'` one of `𝒪_X`-modules, identified with the pullback of the first by isomorphisms
`f^* K ≅ K'` and `f^* F ≅ F'`. The pullbacks of the exterior powers of `K` and `F` are the
exterior powers of `K'` and `F'`, compatibly with the induced maps on exterior powers, with the
products, and with the wedge maps `⋀ʳ K ⊗ F ⟶ ⋀ʳ⁺¹ F / ⋀ʳ⁺¹ K` of
`DCAG.SheafOfModules.WedgeQuotient`.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.extPullbackIso_extPowMap`: compatibility
  with the maps induced on exterior powers.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open SheafOfModules.GradedAlgebra
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The tensor product of two morphisms of sheaves of modules on a ringed space. -/
public abbrev tensorMap {Z : RingedSpace.{u, u}}
    {A A' B B' : _root_.SheafOfModules.{u} (structureRingSheaf Z)} (a : A ⟶ A') (b : B ⟶ B') :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Z.presheaf, Z.IsSheaf⟩)).obj
        (A, B) ⟶
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Z.presheaf, Z.IsSheaf⟩)).obj
        (A', B') :=
  (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Z.presheaf, Z.IsSheaf⟩)).map
    (X := (A, B)) (Y := (A', B')) (a, b)

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
