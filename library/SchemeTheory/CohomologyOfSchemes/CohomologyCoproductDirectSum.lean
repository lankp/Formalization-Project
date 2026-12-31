/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyCoproductDirectSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.GradedProperCohomology.Basic
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses

/-!
# Cohomology of a direct sum

On a quasi-compact and quasi-separated scheme `X` there is an isomorphism
`Hᵖ(X, ⨁ₙ Fₙ) ≅ ⨁ₙ Hᵖ(X, Fₙ)` of modules over the global functions, for a sequence of modules `Fₙ`.

## Main definitions

* `cohomologyCoprodDirectSumIso`: this isomorphism.

## Main results

* `map_sigmaι_comp_cohomologyCoprodDirectSumIso_hom`: it is compatible with the inclusions of the
  summands.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01FF, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.AffineBase
open scoped DirectSum AlgebraicGeometry

universe u

namespace DCAG.Cohomology.CoproductDirectSum

section Cofan

variable {R : Type u} [Ring R] {ι : Type} [DecidableEq ι] (N : ι → ModuleCat.{u} R)

/-- The direct sum of a family of modules, with its inclusions, as a cofan. -/
def directSumCofan : Cofan N :=
  Cofan.mk (ModuleCat.of R (⨁ i, (N i : Type u)))
    fun i ↦ ModuleCat.ofHom (DirectSum.lof R ι (fun i ↦ (N i : Type u)) i)

/-- The direct sum of a family of modules is its coproduct. -/
def directSumCofanIsColimit : IsColimit (directSumCofan N) :=
  Cofan.IsColimit.mk _
    (fun t ↦ ModuleCat.ofHom
      (DirectSum.toModule R ι (t.pt : Type u) fun i ↦ (t.inj i).hom))
    (fun t i ↦ by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x ↦ ?_
      simp [directSumCofan, DirectSum.toModule_lof])
    (fun t m hm ↦ by
      apply ModuleCat.hom_ext
      dsimp only [directSumCofan, Cofan.mk_pt, ModuleCat.of_coe]
      refine LinearMap.ext fun z ↦ ?_
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of i x =>
          rw [← DirectSum.lof_eq_of R, ModuleCat.hom_ofHom, DirectSum.toModule_lof]
          exact congrArg (fun φ : N i ⟶ t.pt ↦ φ.hom x) (hm i)
      | add z z' hz hz' => rw [map_add, map_add, hz, hz'])

end Cofan

section Cohomology

variable (X : Scheme.{u}) [CompactSpace (X : Type u)] [QuasiSeparatedSpace (X : Type u)]
  (p : ℕ) (F : ℕ → X.Modules)

/-- On a quasi-compact and quasi-separated scheme cohomology commutes with countable direct sums. -/
theorem preservesColimitsOfShape_discrete_nat :
    PreservesColimitsOfShape (Discrete ℕ) ((moduleGlobalSections X).rightDerived p) :=
  have := open DCAG.AlgebraicGeometry.TopDegreeBaseChange in
    preservesColimitsOfShape_discrete_rightDerived_moduleGlobalSections X p (ULift.{u} ℕ)
  preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift : ULift.{u} ℕ ≃ ℕ)) _

/-- The direct sum `⨁ₙ Hᵖ(X, Fₙ)` as a cocone on the groups `Hᵖ(X, Fₙ)`. -/
def cohomologyDirectSumCocone :
    Cocone (Discrete.functor F ⋙ (moduleGlobalSections X).rightDerived p) :=
  (Cocone.precompose
    (Discrete.compNatIsoDiscrete F ((moduleGlobalSections X).rightDerived p)).hom).obj
      (directSumCofan fun n ↦ ((moduleGlobalSections X).rightDerived p).obj (F n))

/-- The direct sum `⨁ₙ Hᵖ(X, Fₙ)` is the coproduct of the groups `Hᵖ(X, Fₙ)`. -/
def cohomologyDirectSumCoconeIsColimit : IsColimit (cohomologyDirectSumCocone X p F) :=
  (IsColimit.precomposeHomEquiv
    (Discrete.compNatIsoDiscrete F ((moduleGlobalSections X).rightDerived p)) _).symm
      (directSumCofanIsColimit fun n ↦ ((moduleGlobalSections X).rightDerived p).obj (F n))

/-- The isomorphism `Hᵖ(X, ⨁ₙ Fₙ) ≅ ⨁ₙ Hᵖ(X, Fₙ)`. -/
def cohomologyCoprodDirectSumIso :
    ((moduleGlobalSections X).rightDerived p).obj (∐ F) ≅
      ModuleCat.of Γ(X, ⊤)
        (⨁ n : ℕ, (((moduleGlobalSections X).rightDerived p).obj (F n) : Type u)) := by
  haveI := preservesColimitsOfShape_discrete_nat X p
  exact IsColimit.coconePointUniqueUpToIso
    (isColimitOfPreserves ((moduleGlobalSections X).rightDerived p) (coproductIsCoproduct F))
    (cohomologyDirectSumCoconeIsColimit X p F)

/-- The isomorphism `Hᵖ(X, ⨁ₙ Fₙ) ≅ ⨁ₙ Hᵖ(X, Fₙ)` sends the image of `Hᵖ(X, Fₙ)` to the summand of
index `n`. -/
theorem map_sigmaι_comp_cohomologyCoprodDirectSumIso_hom (n : ℕ) :
    ((moduleGlobalSections X).rightDerived p).map (Sigma.ι F n) ≫
        (cohomologyCoprodDirectSumIso X p F).hom =
      ModuleCat.ofHom (DirectSum.lof Γ(X, ⊤) ℕ
        (fun n ↦ (((moduleGlobalSections X).rightDerived p).obj (F n) : Type u)) n) := by
  have := preservesColimitsOfShape_discrete_nat X p
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfPreserves ((moduleGlobalSections X).rightDerived p) (coproductIsCoproduct F))
    (cohomologyDirectSumCoconeIsColimit X p F) ⟨n⟩
  simpa [cohomologyCoprodDirectSumIso, cohomologyDirectSumCocone, directSumCofan] using h

end Cohomology

end DCAG.Cohomology.CoproductDirectSum
