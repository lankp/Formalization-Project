/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PrescribedLowCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.PointTwistDown
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic

/-!
# The low cohomology of the kernel of a map to a sheaf with one section

Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of modules on a scheme `X` over a field `k`
with `H¹(X, ℱ₂) = 0` and `dim_k H⁰(X, ℱ₃) = 1`. If the map `H⁰(X, ℱ₂) ⟶ H⁰(X, ℱ₃)` is nonzero, then
`dim_k H⁰(X, ℱ₁) + 1 = dim_k H⁰(X, ℱ₂)` and `H¹(X, ℱ₁) = 0`. This is the induction step of
[Stacks, Tag 0B8Z], which constructs invertible modules with prescribed `H⁰` and vanishing `H¹` on a
proper curve.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_zero_add_one_eq_of_shortExact`: the dimension of
  `H⁰(X, ℱ₁)` and the vanishing of `H¹(X, ℱ₁)`.

## References

* [Stacks Project, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### A linear map hitting a nonzero vector of a line is surjective -/

/-- A nonzero linear map to a one-dimensional vector space is surjective. -/
private theorem surjective_of_finrank_eq_one {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (φ : M →ₗ[k] N) (hN : Module.finrank k N = 1) {a : M}
    (ha : φ a ≠ 0) : Function.Surjective φ := by
  intro y
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (φ a) ha).mp hN y
  exact ⟨c • a, by rw [map_smul, hc]⟩

/-! ### The cohomological step -/

/-- Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of modules on a scheme `X` over a field
`k`. Suppose that `H⁰(X, ℱ₂)` is finite-dimensional, that `H¹(X, ℱ₂) = 0`, that `dim_k H⁰(X, ℱ₃) =
1` and that some class of `H⁰(X, ℱ₂)` has nonzero image in `H⁰(X, ℱ₃)`. Then `dim_k H⁰(X, ℱ₁) + 1 =
dim_k H⁰(X, ℱ₂)`, `H¹(X, ℱ₁) = 0` and `H⁰(X, ℱ₁)` is finite-dimensional. This is the induction step
of [Stacks, Tag 0B8Z]. -/
theorem finrank_cohomologyOverField_zero_add_one_eq_of_shortExact
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hfd : FiniteDimensional k (cohomologyOverField k f S.X₂ 0))
    (hone : Module.finrank k (cohomologyOverField k f S.X₃ 0) = 1)
    (hvan : IsZero (cohomologyOverField k f S.X₂ 1))
    {a : cohomologyOverField k f S.X₂ 0} (ha : cohomologyOverFieldMap k f S.g 0 a ≠ 0) :
    Module.finrank k (cohomologyOverField k f S.X₁ 0) + 1
        = Module.finrank k (cohomologyOverField k f S.X₂ 0) ∧
      IsZero (cohomologyOverField k f S.X₁ 1) ∧
      FiniteDimensional k (cohomologyOverField k f S.X₁ 0) := by
  obtain ⟨d, hinj, hab, hbc, hca⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have _ := hfd
  have honto : Function.Surjective (cohomologyOverFieldMap k f S.g 0).hom :=
    surjective_of_finrank_eq_one k _ hone ha
  have hfd₁ : FiniteDimensional k (cohomologyOverField k f S.X₁ 0) :=
    .of_injective (cohomologyOverFieldMap k f S.f 0).hom hinj
  refine ⟨?_, ?_, hfd₁⟩
  · have hker : LinearMap.ker (cohomologyOverFieldMap k f S.g 0).hom
        = LinearMap.range (cohomologyOverFieldMap k f S.f 0).hom :=
      LinearMap.exact_iff.mp (hab 0)
    have hrk := LinearMap.finrank_range_add_finrank_ker (cohomologyOverFieldMap k f S.g 0).hom
    rw [LinearMap.range_eq_top.mpr honto, finrank_top, hker,
      LinearMap.finrank_range_of_inj hinj, hone] at hrk
    lia
  · have _ := ModuleCat.subsingleton_of_isZero hvan
    have key : ∀ z : (cohomologyOverField k f S.X₁ 1 : Type u), z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := (hca 0 z).1 (Subsingleton.elim _ _)
      obtain ⟨v, hv⟩ := honto w
      rw [← hw, ← hv]
      exact (hbc 0).apply_apply_eq_zero v
    exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun z z' ↦ by rw [key z, key z']⟩

end AlgebraicGeometry
