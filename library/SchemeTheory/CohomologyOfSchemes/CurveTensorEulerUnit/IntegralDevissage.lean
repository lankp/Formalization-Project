/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/IntegralDevissage.lean,
StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; merged;
hypotheses that are theorems removed.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.IntegralGenericWitness
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Devissage
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.Varieties.TensorEulerZeroDim.FiniteRank
import Preliminaries.Tags.StacksAttribute

/-!
# The Euler characteristic of a tensor product on a proper curve

Let `X` be a proper curve over a field, `ℰ` a finite locally free sheaf of rank `n` on `X` and `ℱ` a
coherent sheaf whose fibre rank at the generic point is `r`. Then
`χ(X, ℰ ⊗ ℱ) = r · deg(ℰ) + n · χ(X, ℱ)`. This is proved by dévissage.

## Main results

* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_add_of_shortExact`: `χ(X, ℰ ⊗ -)` is additive
  along short exact sequences.
* `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add`: the
  formula for `χ(X, ℰ ⊗ ℱ)`.

## References

* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 01YI](https://stacks.math.columbia.edu/tag/01YI)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open _root_.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The tensor product of two sheaves of modules on `X`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj $M).obj $N)

attribute [local instance] isCoherent_sheafTensor

/-- Let `ℰ` be a finite locally free sheaf of constant rank on a proper curve over `k`. For a short
exact sequence
`0 ⟶ 𝒢₁ ⟶ 𝒢₂ ⟶ 𝒢₃ ⟶ 0` of coherent sheaves, `χ(X, ℰ ⊗ 𝒢₂) = χ(X, ℰ ⊗ 𝒢₁) + χ(X, ℰ ⊗ 𝒢₃)`. -/
theorem eulerCharacteristic_tensorSheaf_add_of_shortExact [IsCurve k f]
    [IsProper f] (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [SheafOfModules.IsCoherent S.X₁] [SheafOfModules.IsCoherent S.X₂]
    [SheafOfModules.IsCoherent S.X₃] :
    have := SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f E n
    eulerCharacteristic k f (E ⊗ₛ S.X₂) =
      eulerCharacteristic k f (E ⊗ₛ S.X₁) + eulerCharacteristic k f (E ⊗ₛ S.X₃) := by
  have hE := SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f E n
  have hfl : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E :=
    ⟨(SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E n).1⟩
  have hflat : AlgebraicGeometry.SheafOfModules.IsFlat (J := Opens.grothendieckTopology X.toTopCat)
      (O := X.sheaf) E := Scheme.Modules.isFlat_of_isFiniteLocallyFree E
  obtain ⟨h0, hse⟩ := DCAG.SheafOfModules.sheafTensorRight_shortExact_of_flat_factor S E hS hflat
  simp only [eulerCharacteristic_tensorSheaf_comm k f E]
  let F := (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj E
  let T : ShortComplex X.Modules := .mk (F.map S.f) (F.map S.g) h0
  have h₁ : SheafOfModules.IsCoherent T.X₁ := isCoherent_sheafTensor S.X₁ E
  have h₂ : SheafOfModules.IsCoherent T.X₂ := isCoherent_sheafTensor S.X₂ E
  have h₃ : SheafOfModules.IsCoherent T.X₃ := isCoherent_sheafTensor S.X₃ E
  exact eulerCharacteristic_add_of_shortExact_of_finiteDimensional k f (S := T) hse
    (finiteDimensional_cohomologyOverField_of_isProper k f _)
    (finiteDimensional_cohomologyOverField_of_isProper k f _)

/-- The difference `χ(X, ℰ ⊗ 𝒢) - (r · deg(ℰ) + n · χ(X, 𝒢))`, where `r` is the fibre rank of `𝒢` at
the generic point. -/
private def eulerTensorDefect [IsCurve k f] [IsProper f] (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] [SheafOfModules.IsCoherent E]
    (G : X.Modules) [SheafOfModules.IsCoherent G] : ℤ :=
  eulerCharacteristic k f (E ⊗ₛ G) -
    ((Scheme.Modules.fiberRank G (genericPoint X) : ℤ) *
        curveDegree k f (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := f))) E n +
      (n : ℤ) * eulerCharacteristic k f G)

/-- The defect of the formula for `χ(X, ℰ ⊗ 𝒢)` is additive along short exact sequences. -/
private theorem eulerTensorDefect_add_of_shortExact [IsCurve k f] [IsProper f] (E : X.Modules)
    (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsCoherent E]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [SheafOfModules.IsCoherent S.X₁] [SheafOfModules.IsCoherent S.X₂]
    [SheafOfModules.IsCoherent S.X₃] :
    eulerTensorDefect k f E n S.X₂ =
      eulerTensorDefect k f E n S.X₁ + eulerTensorDefect k f E n S.X₃ := by
  have hT := eulerCharacteristic_tensorSheaf_add_of_shortExact k f E n S hS
  have hχ := eulerCharacteristic_add_of_shortExact_of_finiteDimensional k f hS
    (finiteDimensional_cohomologyOverField_of_isProper k f _)
    (finiteDimensional_cohomologyOverField_of_isProper k f _)
  have hr := Scheme.Modules.fiberRank_genericPoint_add_of_shortExact S hS
  simp only [eulerTensorDefect, hT, hχ, hr, Nat.cast_add]
  ring

/-- The formula for `χ(X, ℰ ⊗ 𝒢)` holds if the support of `𝒢` is contained in a proper closed
subset, given the formula for zero-dimensional support. -/
private theorem eulerTensorDefect_eq_zero_of_supp_subset [IsCurve k f] [IsProper f]
    (E : X.Modules) (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsCoherent E] (G : X.Modules) [hG : SheafOfModules.IsCoherent G]
    (h : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0 →
      eulerCharacteristic k f (E ⊗ₛ G) = (n : ℤ) * eulerCharacteristic k f G)
    {Z : Set X} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) (hsub : _root_.SheafOfModules.supp G ⊆ Z) :
    eulerTensorDefect k f E n G = 0 := by
  have hft : G.IsFiniteType := hG.isFiniteType
  have hξ : genericPoint X ∉ _root_.SheafOfModules.supp G := fun h ↦
    notMem_of_isClosed_of_ne_univ Z hZ hne (hsub h)
  have hdim := topologicalKrullDim_le_zero_of_isClosed_of_ne_univ
    (IsCurve.topologicalKrullDim_eq_one (f := f)).le (_root_.SheafOfModules.supp G)
    (_root_.SheafOfModules.isClosed_supp G) fun he ↦ hξ (he ▸ Set.mem_univ _)
  rw [eulerTensorDefect, h hdim, Scheme.Modules.fiberRank_eq_zero_of_notMem_supp G _ hξ]
  ring

/-- Let `ℰ` be a finite locally free sheaf of rank `n` and `ℱ` a coherent sheaf on a proper curve
`X` over `k`. Then `ℰ ⊗ ℱ` is coherent and `χ(X, ℰ ⊗ ℱ) = r · deg(ℰ) + n · χ(X, ℱ)`, where `r` is
the fibre rank of `ℱ` at the generic point. -/
@[stacks 0AYV]
theorem exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add [IsCurve k f]
    [IsProper f] (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    (F : X.Modules) [SheafOfModules.IsCoherent F] :
    ∃ _ : SheafOfModules.IsCoherent (R := X.ringCatSheaf) (E ⊗ₛ F),
      eulerCharacteristic k f (E ⊗ₛ F) =
        (Scheme.Modules.fiberRank F (genericPoint X) : ℤ) *
            curveDegree k f (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := f))) E n +
          (n : ℤ) * eulerCharacteristic k f F := by
  have hE := SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f E n
  have hO := SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f
    (SheafOfModules.unit X.ringCatSheaf) 1
  have : IsNoetherian X :=
    DCAG.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field k f
  refine ⟨inferInstance, sub_eq_zero.1
    (DCAG.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_isIntegral X
    (fun G ↦ ∀ _ : SheafOfModules.IsCoherent G, eulerTensorDefect k f E n G = 0)
    (fun T hT _ _ _ ↦ ?_) (fun G Z hZ hne hsub hG ↦ ?_) (fun _ ↦ ?_) F inferInstance inferInstance)⟩
  · have h := eulerTensorDefect_add_of_shortExact k f E n T hT
    refine ⟨fun ⟨p, q⟩ _ ↦ ?_, fun ⟨p, q⟩ _ ↦ ?_, fun ⟨p, q⟩ _ ↦ ?_⟩ <;>
      linarith [p inferInstance, q inferInstance]
  · exact eulerTensorDefect_eq_zero_of_supp_subset k f E n G (fun h ↦
      (exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank k f E G n h).2)
      hZ hne hsub
  · exact sub_eq_zero.2 ((eulerCharacteristic_tensor_unit_eq_curveDegree_add k f _ E n).trans
      (by rw [Scheme.Modules.fiberRank_unit_eq_one, Nat.cast_one]))

end AlgebraicGeometry
