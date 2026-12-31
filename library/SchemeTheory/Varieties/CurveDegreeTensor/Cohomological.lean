/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveDegreeTensor/Cohomological.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CurveTensorEulerUnit.IntegralDevissage
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Divisors.Reflexive.RankOneTensorMonoid
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantStalkRank
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import SchemeTheory.Varieties.EulerChar.ProperVanishing

/-!
# The degree of a tensor product on a proper curve

For finite locally free modules `ℰ` and `𝒱` of constant ranks `n` and `m` on a scheme, the tensor
product `ℰ ⊗ 𝒱` is finite locally free of constant rank `n · m`. On a proper curve over a field,

`deg(ℰ ⊗ 𝒱) = m · deg(ℰ) + n · deg(𝒱)`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf`: the rank of a tensor
  product is the product of the ranks.
* `AlgebraicGeometry.curveDegree_tensorSheaf_eq_add`: the degree of a tensor product on a proper
  curve.

## References

* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 0FDK](https://stacks.math.columbia.edu/tag/0FDK)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

/-- The tensor product of two sheaves of modules on the scheme `X`. -/
local macro:70 E:term:70 " ⊗ₘ[" X:term "] " F:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨(AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.presheaf,
      (AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.IsSheaf⟩).obj $E).obj $F)

namespace AlgebraicGeometry

/-- The fiber rank of a tensor product of finite locally free modules is the product of the fiber
ranks. -/
private theorem fiberRank_tensorSheaf {X : Scheme.{u}} (E V : X.Modules)
    [DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E]
    [DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) V]
    [DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) (E ⊗ₘ[X] V)]
    (x : X) :
    Scheme.Modules.fiberRank (E ⊗ₘ[X] V) x =
      Scheme.Modules.fiberRank E x * Scheme.Modules.fiberRank V x := by
  obtain ⟨_, hE, -⟩ :=
    Scheme.Modules.isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank E
  obtain ⟨_, hV, -⟩ :=
    Scheme.Modules.isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank V
  obtain ⟨_, hT, -⟩ :=
    Scheme.Modules.isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank (E ⊗ₘ[X] V)
  rw [Scheme.Modules.fiberRank_eq_finrank_stalk _ x (hT x),
    Scheme.Modules.fiberRank_eq_finrank_stalk E x (hE x),
    Scheme.Modules.fiberRank_eq_finrank_stalk V x (hV x)]
  exact CoherentReflexive.finrank_stalk_tensorSheaf E V x _ _ _
    (DCAG.SheafOfModules.stalkModule_eq X.toRingedSpace E.val x)
    (DCAG.SheafOfModules.stalkModule_eq X.toRingedSpace V.val x)
    (DCAG.SheafOfModules.stalkModule_eq X.toRingedSpace _ x) (hE x) (hV x)

/-- Let `ℰ` and `𝒱` be finite locally free modules of constant ranks `m` and `n` on a scheme. The
tensor product `ℰ ⊗ 𝒱` is finite locally free of constant rank `m · n`. -/
theorem SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf
    (X : Scheme.{u}) (E V : X.Modules) (m n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E m]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V n] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (E ⊗ₘ[X] V) (m * n) := by
  have hE : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E :=
    @DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree X E
      (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E m)
  have hV : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) V :=
    @DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree X V
      (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree V n)
  have hT : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
      (E ⊗ₘ[X] V) := isFiniteLocallyFree_tensorObj E V
  have : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) (E ⊗ₘ[X] V) :=
    DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree _
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq (E ⊗ₘ[X] V) (m * n)
    fun x ↦ ?_
  rw [fiberRank_tensorSheaf E V x,
    Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank E m x,
    Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank V n x]

/-- Let `ℰ` and `𝒱` be finite locally free modules of constant ranks `n` and `m` on a proper curve
over a field. Then `deg(ℰ ⊗ 𝒱) = m · deg(ℰ) + n · deg(𝒱)`. This is [Stacks, Tag 0AYX] on a curve. -/
theorem curveDegree_tensorSheaf_eq_add
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (E V : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m] :
    @curveDegree k _ X f _ hdim
        (E ⊗ₘ[X] V) (n * m)
        (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m) =
      (m : ℤ) * curveDegree k f hdim E n + (n : ℤ) * curveDegree k f hdim V m := by
  have hcV : SheafOfModules.IsCoherent V :=
    SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f V m
  have hO : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f _ 1
  obtain ⟨hT, hchi⟩ :=
    @exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add
      k _ X f _ _ E n _
      V hcV
  rw [Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank V m
    (genericPoint X)] at hchi
  have hchi' : @eulerCharacteristic k _ X f _
        (E ⊗ₘ[X] V) hT =
      (m : ℤ) * @curveDegree k _ X f _ hdim E n ‹_› +
        (n : ℤ) * eulerCharacteristic k f V := hchi
  rw [@curveDegree_eq_eulerCharacteristic_sub k _ X f _ hdim _ (n * m)
      (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m) hT hO,
    @curveDegree_eq_eulerCharacteristic_sub k _ X f _ hdim V m ‹_› hcV hO, hchi']
  push_cast
  ring

end AlgebraicGeometry
