/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleThickeningDevissage/GradedUnitUngraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPullUnit
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The unit `A ⟶ v_* v^* A` of a graded algebra

Let `v : V ⟶ X` be a closed immersion and `A` a sheaf of graded `𝒪_X`-algebras.  The components of
the unit `A ⟶ v_* v^* A` are epimorphisms, and `v_* v^* A_n` is quasi-coherent if `A_n` is.

## Main definitions

* `DCAG.AmpleThickeningDevissage.pushforwardPullbackGradedAlgebra`: the graded algebra `v_* v^* A`.

## Main results

* `DCAG.AmpleThickeningDevissage.epi_gradedUnit_app_of_isClosedImmersion`: the components of the
  unit are epimorphisms.
* `DCAG.AmpleThickeningDevissage.isQuasicoherent_pushforwardPullbackGradedAlgebra_piece`: the pieces
  of `v_* v^* A` are quasi-coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01BG, 08KS, 09MS
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.AmpleThickeningDevissage

variable {V X : Scheme.{u}} (v : V ⟶ X)
  (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)

/-- The sheaf of graded `𝒪_X`-algebras `v_* v^* A`, for a morphism `v : V ⟶ X` of schemes. -/
def pushforwardPullbackGradedAlgebra : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf :=
  DCAG.PushforwardGradedAlgebra.pushforwardGradedAlgebra v.toLRSHom.toShHom
    (DCAG.PullbackGradedAlgebra.pullbackGradedAlgebra v.toLRSHom.toShHom A
      (structureSheafRing _).property)

/-- The component `A_n ⟶ v_* v^* A_n` of the unit is an epimorphism, for a closed immersion `v`. -/
theorem epi_gradedUnit_app_of_isClosedImmersion [IsClosedImmersion v] (n : ℤ) :
    Epi ((DCAG.PushforwardGradedAlgebra.gradedUnit v.toLRSHom.toShHom A).app n) := by
  rw [DCAG.PushforwardGradedAlgebra.pullbackPushforwardGradedAlgebraAdjunction_unit_app_app
    v.toLRSHom.toShHom A n]
  exact DCAG.ClosedImmersion.epi_unit_app v (A.piece n)

/-- If `A_n` is quasi-coherent, then so is `v_* v^* A_n`, for a closed immersion `v`. -/
theorem isQuasicoherent_pushforwardPullbackGradedAlgebra_piece [IsClosedImmersion v] (n : ℤ)
    (hA : (A.piece n).IsQuasicoherent) :
    ((pushforwardPullbackGradedAlgebra v A).piece n).IsQuasicoherent :=
  have : ((Scheme.Modules.pullback v).obj (A.piece n)).IsQuasicoherent :=
    @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent _ _ v.toLRSHom.toShHom
      (A.piece n) hA
  DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom v
    ((Scheme.Modules.pullback v).obj (A.piece n))

end DCAG.AmpleThickeningDevissage
