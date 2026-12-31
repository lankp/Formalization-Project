/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/Bound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.LinearAlgebra.DimensionOfExact
public import SchemeTheory.CohomologyOfSchemes.KunnethLowDegree.Edge
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.Dimension

/-!
# The dimension bound `h¹(X ×_k Y, 𝒪) ≤ h¹(X, 𝒪) + h¹(Y, 𝒪)`

For `X`, `Y` proper and geometrically integral over an algebraically closed field `k`, the
low-degree Leray sequence of the projection `π₂ : X ×_k Y ⟶ Y`,

`H¹(Y, π₂_* 𝒪) ⟶ H¹(X ×_k Y, 𝒪) ⟶ Γ(Y, R¹π₂_* 𝒪)`,

is exact, `π₂_* 𝒪 = 𝒪_Y` and `Γ(Y, R¹π₂_* 𝒪)` has dimension `h¹(X, 𝒪_X)`. This gives one inequality
of the Künneth formula in degree one ([Stacks, Tag 0BED]).

## Main definitions

* `DCAG.KunnethLowDegree.cohomologyOverFieldIso`: the cohomology over `k` as a restriction of
  scalars.

## Main results

* `DCAG.KunnethLowDegree.finrank_H1_pullback_le`: `H¹(X ×_k Y, 𝒪)` is finite dimensional and
  `h¹(X ×_k Y, 𝒪) ≤ h¹(X, 𝒪) + h¹(Y, 𝒪)`.

## References

* [Stacks Project, Tag 0BED](https://stacks.math.columbia.edu/tag/0BED)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 0BF3](https://stacks.math.columbia.edu/tag/0BF3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.KunnethLowDegree

variable {k : Type u} [Field k]

/-- The isomorphism between the cohomology `cohomologyOverField k p F n` over `k` and the `Γ(T,
𝒪_T)`-module `Hⁿ(T, F)` with scalars restricted along the homomorphism `kOf p : k → Γ(T, 𝒪_T)`. -/
def cohomologyOverFieldIso {T : Scheme.{u}} (p : T ⟶ Spec (.of k)) (F : T.Modules) (n : ℕ) :
    cohomologyOverField k p F n ≅
      (ModuleCat.restrictScalars (kOf p)).obj (((moduleGlobalSections T).rightDerived n).obj F) :=
  eqToIso (congrArg (fun φ ↦ (ModuleCat.restrictScalars φ).obj
      (((moduleGlobalSections T).rightDerived n).obj F)) (kOf_eq p))

/-- Let `X` and `Y` be proper and geometrically integral over an algebraically closed field `k`.
Then `H¹(X ×_k Y, 𝒪)` is finite dimensional and `h¹(X ×_k Y, 𝒪) ≤ h¹(X, 𝒪) + h¹(Y, 𝒪)`. -/
theorem finrank_H1_pullback_le [IsAlgClosed k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k))
    (fY : Y ⟶ Spec (.of k)) [IsProper fX] [IsProper fY] [GeometricallyIntegral fX]
    [GeometricallyIntegral fY] :
    FiniteDimensional k (cohomologyOverField k (pullback.snd fX fY ≫ fY)
      (SheafOfModules.unit (pullback fX fY).ringCatSheaf) 1) ∧
    Module.finrank k (cohomologyOverField k (pullback.snd fX fY ≫ fY)
      (SheafOfModules.unit (pullback fX fY).ringCatSheaf) 1) ≤
      Module.finrank k (cohomologyOverField k fX (SheafOfModules.unit X.ringCatSheaf) 1) +
        Module.finrank k (cohomologyOverField k fY (SheafOfModules.unit Y.ringCatSheaf) 1) := by
  have := flat_of_spec_field fX
  let π := pullback.snd fX fY
  let O := SheafOfModules.unit (pullback fX fY).ringCatSheaf
  let R := ModuleCat.restrictScalars (kOf fY)
  have : R.PreservesHomology := Functor.preservesHomologyOfExact _
  have hS : Function.Exact (R.map (leray₁ π O)).hom (R.map (leray₂ π O)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((exact_leray₁_leray₂ π O).map R)
  let eA : R.obj (((moduleGlobalSections Y).rightDerived 1).obj
      ((Scheme.Modules.pushforward π).obj O)) ≃ₗ[k]
      cohomologyOverField k fY (SheafOfModules.unit Y.ringCatSheaf) 1 :=
    (R.mapIso (((moduleGlobalSections Y).rightDerived 1).mapIso (pushforwardSndUnitIso fX fY)) ≪≫
      (cohomologyOverFieldIso fY _ 1).symm).toLinearEquiv
  let eB : R.obj ((ModuleCat.restrictScalars π.appTop.hom).obj
      (((moduleGlobalSections (pullback fX fY)).rightDerived 1).obj O)) ≃ₗ[k]
      cohomologyOverField k (π ≫ fY) O 1 :=
    ((ModuleCat.restrictScalarsComp'App _ _ (kOf (π ≫ fY)) rfl _).symm ≪≫
      (cohomologyOverFieldIso (π ≫ fY) O 1).symm).toLinearEquiv
  obtain ⟨hCfin, hC⟩ := finrank_globalSections_rightDerived_snd fX fY
  have := forall_finiteDimensional_cohomologyOverField_unit k fY 1
  have : FiniteDimensional k (R.obj (((moduleGlobalSections Y).rightDerived 1).obj
      ((Scheme.Modules.pushforward π).obj O))) := Module.Finite.equiv eA.symm
  have := Module.finiteDimensional_of_exact _ _ hS
  have hB := Module.finrank_le_add_of_exact hS
  refine ⟨Module.Finite.equiv eB, ?_⟩
  rw [← eB.finrank_eq, ← eA.finrank_eq]
  exact hB.trans_eq (by rw [add_comm, hC])

end DCAG.KunnethLowDegree
