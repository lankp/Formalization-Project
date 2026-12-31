/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/PositivityZeroDim.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.NumericalIntersection

/-!
# The intersection number of a zero-dimensional subscheme is positive

This is the case `d = 0` of [Stacks, Tag 0BEV], the positivity of the intersection number of `d`
ample invertible modules with a closed subscheme of dimension `d`. The intersection number of a
zero-dimensional closed subscheme `Z` with no modules is the Euler characteristic `χ(Z, 𝒪_Z)`. The
higher cohomology of `𝒪_Z` vanishes by [Stacks, Tag 0AYT] (3), so this number is
`dim_k Γ(Z, 𝒪_Z)`, which is positive since `Z` is nonempty.

## Main results

* `AlgebraicGeometry.supp_unit_eq_univ`: the support of the structure sheaf is the whole space.
* `AlgebraicGeometry.topologicalKrullDim_supp_unit`: the support of the structure sheaf has the
  dimension of the scheme.
* `AlgebraicGeometry.finrank_cohomologyOverField_unit_zero_pos`: `H⁰(Z, 𝒪_Z)` is nonzero for `Z`
  nonempty and proper over a field.
* `AlgebraicGeometry.eulerCharacteristic_unit_pos_of_topologicalKrullDim_le_zero`:
  `0 < χ(Z, 𝒪_Z)` for `Z` nonempty, proper over a field and of dimension at most zero.
* `AlgebraicGeometry.intersectionNumber_pos_of_topologicalKrullDim_eq_zero`: the case `d = 0`
  of [Stacks, Tag 0BEV].

## References

* [Stacks Project, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The support of the structure sheaf of a scheme is the whole space. -/
theorem supp_unit_eq_univ (Z : Scheme.{u}) :
    _root_.SheafOfModules.supp (SheafOfModules.unit Z.ringCatSheaf) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).mpr
      (DCAG.Ample.unitStalkEquiv Z x).symm.injective.nontrivial

/-- The support of the structure sheaf has the Krull dimension of the scheme. -/
theorem topologicalKrullDim_supp_unit (Z : Scheme.{u}) :
    topologicalKrullDim (_root_.SheafOfModules.supp (SheafOfModules.unit Z.ringCatSheaf)) =
      topologicalKrullDim Z := by
  rw [supp_unit_eq_univ]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Z).isHomeomorph

/-- For a nonempty scheme `Z` proper over a field `k`, the `k`-vector space `H⁰(Z, 𝒪_Z)` has
positive dimension. -/
theorem finrank_cohomologyOverField_unit_zero_pos (k : Type u) [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsProper g] [Nonempty Z] :
    0 < Module.finrank k (cohomologyOverField k g (SheafOfModules.unit Z.ringCatSheaf) 0) := by
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨Classical.arbitrary Z, trivial⟩⟩
  have : Nontrivial Γ(SheafOfModules.unit Z.ringCatSheaf, ⊤) := Z.component_nontrivial ⊤
  have : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k g
  have : FiniteDimensional k
      (cohomologyOverField k g (SheafOfModules.unit Z.ringCatSheaf) 0) :=
    finiteDimensional_cohomologyOverField_of_isProper k g _ 0
  have : Nontrivial (cohomologyOverField k g (SheafOfModules.unit Z.ringCatSheaf) 0) :=
    (cohomologyOverFieldZeroEquivSections k g (SheafOfModules.unit Z.ringCatSheaf)).nontrivial
  exact Module.finrank_pos

/-- The Euler characteristic `χ(Z, 𝒪_Z)` of a nonempty scheme `Z` of dimension at most zero, proper
over a field, is positive. -/
theorem eulerCharacteristic_unit_pos_of_topologicalKrullDim_le_zero (k : Type u) [Field k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [IsProper g] [Nonempty Z]
    (hdim : topologicalKrullDim Z ≤ 0) [(SheafOfModules.unit Z.ringCatSheaf).IsCoherent] :
    0 < eulerCharacteristic k g (SheafOfModules.unit Z.ringCatSheaf) := by
  rw [eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero k g _
    ((topologicalKrullDim_supp_unit Z).le.trans hdim)]
  exact_mod_cast finrank_cohomologyOverField_unit_zero_pos k g

/-- The intersection number of a zero-dimensional closed subscheme `Z ⊂ X` with the empty family of
invertible modules is positive, for `X` proper over a field. This is the case `d = 0` of [Stacks,
Tag 0BEV]. -/
theorem intersectionNumber_pos_of_topologicalKrullDim_eq_zero (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (hdim : topologicalKrullDim Z = ((0 : ℕ) : WithBot ℕ∞)) (L : Fin 0 → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    0 < intersectionNumber k f i 0 hdim.le L := by
  have : Nonempty Z := by
    by_contra h
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty Z).2 (not_nonempty_iff.mp h)] at hdim
    exact absurd hdim (by simp)
  rw [intersectionNumber_zero]
  have := DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f)
  exact eulerCharacteristic_unit_pos_of_topologicalKrullDim_le_zero k (i ≫ f) (by simp [hdim])

end AlgebraicGeometry
