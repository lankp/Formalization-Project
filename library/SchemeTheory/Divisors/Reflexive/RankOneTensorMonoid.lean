/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneTensorMonoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank

/-!
# The fibre rank of a tensor product

Let `F` and `G` be `𝒪_X`-modules on a scheme `X`. At a point where the stalks of `F` and `G` are
free, the rank of the stalk of `F ⊗ G` is the product of their ranks.

## Main definitions

* `tensorModules`: the tensor product of two `𝒪_X`-modules on a scheme

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf toDoubleDual)

open DCAG.SheafOfModules.TensorStalkRingedSpace (tensorStalkIso)

universe u

namespace AlgebraicGeometry.CoherentReflexive

attribute [local instance_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

/-! ### The fibre rank of a tensor product at the generic point -/

/-- The tensor product of two `𝒪_X`-modules on a scheme. -/
noncomputable abbrev tensorModules {X : Scheme.{u}} (F G : X.Modules) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
    ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))

/-- The fibre rank of a tensor product is the product of the fibre ranks, at a point where both
stalks are free. -/
theorem finrank_stalk_tensorSheaf {X : Scheme.{u}} (F G : X.Modules) (x : X)
    (iF : Module (X.presheaf.stalk x) (F.presheaf.stalk x))
    (iG : Module (X.presheaf.stalk x) (G.presheaf.stalk x))
    (iT : Module (X.presheaf.stalk x)
      ((tensorModules F G).presheaf.stalk x))
    (hF : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x = iF)
    (hG : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace G.val x = iG)
    (hT : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
        ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))).val x = iT)
    (fF : @Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) _ _ iF)
    (fG : @Module.Free (X.presheaf.stalk x) (G.presheaf.stalk x) _ _ iG) :
    @Module.finrank _ _ _ _ iT =
      @Module.finrank _ _ _ _ iF * @Module.finrank _ _ _ _ iG := by
  subst hF
  subst hG
  subst hT
  have fF' : @Module.Free
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace F.val x) _ _
      (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x) := fF
  have fG' : @Module.Free
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace G.val x) _ _
      (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace G.val x) := fG
  exact (tensorStalkIso X.toRingedSpace x F G).finrank_eq.trans Module.finrank_tensorProduct

end AlgebraicGeometry.CoherentReflexive

end
