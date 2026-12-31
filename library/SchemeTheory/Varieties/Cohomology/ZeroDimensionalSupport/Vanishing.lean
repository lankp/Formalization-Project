/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/ZeroDimensionalSupport/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ClosedSupportFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import SchemeTheory.Varieties.EulerChar.HilbertPolynomialHighTwist

/-!
# The cohomology of a coherent module with zero-dimensional support

Let `k` be a field, let `f : X ⟶ Spec k` be proper and let `ℱ` be a coherent module on `X` whose
support has dimension at most zero. Then the scheme-theoretic support of `ℱ` is affine,
`Hⁱ(X, ℱ) = 0` for every `i > 0` and `χ(X, ℱ) = dim_k H⁰(X, ℱ)`.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `isAffine_subscheme_annihilatorIdeal_of_topologicalKrullDim_supp_le_zero`: the scheme-theoretic
  support of `ℱ` is an affine scheme.
* `subsingleton_stalk_of_notMem_supp`: the stalk of a module at a point outside its support is zero.
* `eq_zero_of_inter_supp_eq_empty`: a section over an open subset that misses the support is zero.
* `isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero`: `Hⁱ(X, ℱ) = 0` for `i > 0`.
* `eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero`:
  `χ(X, ℱ) = dim_k H⁰(X, ℱ)`.

## References

* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum
open DCAG.AlgebraicGeometry.CoherentTFAE

namespace AlgebraicGeometry

universe u

/-- Let `X` be proper over a field and let `F` be a coherent module on `X` whose support has
dimension at most zero. Then the scheme-theoretic support of `F` is an affine scheme. -/
theorem isAffine_subscheme_annihilatorIdeal_of_topologicalKrullDim_supp_le_zero (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent]
    (hF : topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 0) :
    IsAffine (annihilatorIdeal F).subscheme := by
  have hrange : Set.range (annihilatorIdeal F).subschemeι.base ⊆
      _root_.SheafOfModules.supp F := by
    rw [supp_eq_support_annihilatorIdeal F, ← (annihilatorIdeal F).range_subschemeι]
  have hdim : topologicalKrullDim ((annihilatorIdeal F).subscheme : Type u) ≤ 0 :=
    (topologicalKrullDim_le_of_range_subset _ _ hrange).trans hF
  have : IsFinite ((annihilatorIdeal F).subschemeι ≫ f) :=
    isFinite_of_isProper_of_topologicalKrullDim_le_zero _ hdim
  exact isAffine_of_isAffineHom ((annihilatorIdeal F).subschemeι ≫ f)

/-! ### Sections and stalks away from the support -/

/-- The underlying sheaf of abelian groups of an `𝒪_X`-module. -/
private noncomputable def abSheaf {X : Scheme.{u}} (F : X.Modules) : TopCat.Sheaf Ab.{u} X :=
  ⟨Scheme.Modules.presheaf F, F.isSheaf⟩

/-- The stalk of a module at a point outside its support is zero. -/
theorem subsingleton_stalk_of_notMem_supp {X : Scheme.{u}} (F : X.Modules) {x : X}
    (hx : x ∉ _root_.SheafOfModules.supp F) :
    Subsingleton ((Scheme.Modules.presheaf F).stalk x) := by
  refine ⟨fun a b ↦ ?_⟩
  have h : ∀ c : (Scheme.Modules.presheaf F).stalk x, c = 0 := fun c ↦ by
    by_contra hc
    exact hx ⟨c, hc⟩
  rw [h a, h b]

/-- A section of a module over an open subset that does not meet the support of the module is zero.
-/
theorem eq_zero_of_inter_supp_eq_empty {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)
    (hU : (U : Set X) ∩ _root_.SheafOfModules.supp F = ∅) (s : Γ(F, U)) : s = 0 :=
  TopCat.Presheaf.section_ext (abSheaf F) U s 0 fun x hx ↦
    (subsingleton_stalk_of_notMem_supp F
      (fun h ↦ Set.eq_empty_iff_forall_notMem.mp hU x ⟨hx, h⟩)).elim _ _

/-- **[Stacks, Tag 0AYT], (3).** Let `X` be proper over a field and let `F` be a coherent module on
`X` whose support has dimension at most zero. Then `Hⁱ(X, F) = 0` for every `i > 0`. -/
@[stacks 0AYT "(3)"]
theorem isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules) [F.IsCoherent]
    (hF : topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 0) (i : ℕ) (hi : 0 < i) :
    IsZero (cohomologyOverField k f F i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal F
  have _ : G.IsCoherent := hG
  have _ : G.IsQuasicoherent := (isQuasicoherent_isFiniteType_of_isCoherent G).1
  have _ : IsAffine (annihilatorIdeal F).subscheme :=
    isAffine_subscheme_annihilatorIdeal_of_topologicalKrullDim_supp_le_zero k f F hF
  have hvan : IsZero (cohomologyOverField k ((annihilatorIdeal F).subschemeι ≫ f) G i) :=
    (isZero_cohomologyOverField_iff_isZero_hgroup k _ G i).mpr
      (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen _ G ⊤
        (isAffineOpen_top _) i hi)
  exact hvan.of_iso
    ((cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k _ f G i).trans
      (cohomologyOverFieldIso k f e i)).symm

/-- **[Stacks, Tag 0AYT], (4).** Let `X` be proper over a field `k` and let `F` be a coherent module
on `X` whose support has dimension at most zero. Then `χ(X, F) = dim_k H⁰(X, F)`. -/
@[stacks 0AYT "(4)"]
theorem eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules)
    [F.IsCoherent] (hF : topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 0) :
    eulerCharacteristic k f F = (Module.finrank k (cohomologyOverField k f F 0) : ℤ) := by
  rw [eulerCharacteristic_eq_finsum]
  exact finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero k f F fun i hi ↦
    isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero k f F hF i hi

end AlgebraicGeometry
