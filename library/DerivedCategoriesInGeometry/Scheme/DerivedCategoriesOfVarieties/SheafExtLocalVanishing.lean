/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SheafExtLocalVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.LocalFreeChart
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SheafExtStalkVanishing
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk

/-!
# Vanishing of the sheaves Ext near a point

Let `X` be a locally Noetherian scheme, `G` an `𝒪_X`-module and `A` an `𝒪_X`-module that is coherent
near a point `y`. If the stalk `A_y` has projective dimension at most `e`, then `𝓔xt^q(A, G)`
vanishes on a neighbourhood of `y` that does not depend on `q`, for every `q > e`.

## Main results

* `DCAG.SheafHomInjective.exists_vanishesOn_homology_of_hasProjectiveDimensionLT`: this statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafHomInjective

variable {X : Scheme.{u}}

/-- A monomorphism whose cokernel vanishes near `y` is an isomorphism on stalks at `y`. -/
private theorem isIso_stalk_map_of_mono_of_vanishesOn_cokernel
    {E E' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)} (f : E ⟶ E')
    [Mono f] {U : X.Opens} (hc : VanishesOn (cokernel f) U) {y : X} (hy : y ∈ U) :
    IsIso ((stk y).map f) :=
  isIso_stalk_map_of_vanishesOn f (vanishesOn_of_isZero (isZero_kernel_of_mono f) U) hc hy

/-- Let `X` be locally Noetherian with coherent structure sheaf and `A` coherent on `W ∋ y` with
`A_y` projective. Then there is an open `U ∋ y` on which `𝓔xt^{q+1}(A, G)` vanishes for every `q`.
-/
private theorem exists_vanishesOn_homology_of_projective [IsLocallyNoetherian X]
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))]
    {G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)}
    (Res : InjectiveResolution G) {y : X}
    {A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)} {W : X.Opens}
    (hA : DCAG.SheafOfModules.IsCoherentOn A W) (hy : y ∈ W)
    (hprojA : Projective ((stk y).obj A)) :
    ∃ U : X.Opens, y ∈ U ∧
      ∀ q : ℕ, VanishesOn ((cx X.sheaf A Res.cocomplex).homology (q + 1)) U := by
  obtain ⟨U₀, hy₀, -, ι, hι, P, i, π, hi, hci, hcπ, -⟩ := exists_syzygy hA hy
  have hSi := isIso_stalk_map_of_mono_of_vanishesOn_cokernel i hci hy₀
  have hSπ : Epi ((stk y).map π) := (shortExact_stalk_kernel π hcπ hy₀).epi_g
  let p : (stk y).obj (SheafOfModules.free ι) ⟶ (stk y).obj A :=
    inv ((stk y).map i) ≫ (stk y).map π
  have hp : Epi p := epi_comp _ _
  obtain ⟨ρ, hρ, ⟨bas⟩⟩ := exists_basis_of_projective (basisStalkFree ι y) p hp hprojA
  obtain ⟨LP⟩ := nonempty_localPresentation_of_isCoherentOn (X := X.toTopCat) (O := X.sheaf)
    hA hy
  obtain ⟨U, hyU, ⟨eU⟩⟩ :=
    DCAG.SheafOfModules.nonempty_over_iso_free_of_localPresentation A y LP bas
  exact ⟨U, hyU, fun q ↦ vanishesOn_homology_of_over_iso_free Res eU q⟩

/-- Let `X` be locally Noetherian and `A` coherent on `W ∋ y` with `pd A_y ≤ e`. Then there is an
open `U ∋ y` on which `𝓔xt^{q+e+1}(A, G)` vanishes for every `q`. -/
theorem exists_vanishesOn_homology_of_hasProjectiveDimensionLT [IsLocallyNoetherian X]
    {G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)}
    (Res : InjectiveResolution G) (y : X) (e : ℕ) :
    ∀ (A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) (W : X.Opens),
      DCAG.SheafOfModules.IsCoherentOn A W → y ∈ W →
      HasProjectiveDimensionLT ((stk y).obj A) (e + 1) →
      ∃ U : X.Opens, y ∈ U ∧
        ∀ q : ℕ, VanishesOn ((cx X.sheaf A Res.cocomplex).homology (q + e + 1)) U := by
  have hO : SheafOfModules.IsCoherent
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X)
  induction e with
  | zero =>
    intro A W hA hy hpd
    exact exists_vanishesOn_homology_of_projective Res hA hy
      (projective_iff_hasProjectiveDimensionLT_one.2 hpd)
  | succ e ih =>
    intro A W hA hy hpd
    obtain ⟨U₀, hy₀, -, ι, hι, P, i, π, hi, hci, hcπ, hK⟩ := exists_syzygy hA hy
    have hSi := isIso_stalk_map_of_mono_of_vanishesOn_cokernel i hci hy₀
    have hP : Projective ((stk y).obj P) :=
      Projective.of_iso (asIso ((stk y).map i)).symm (projective_stalk_free ι y)
    have hS := shortExact_stalk_kernel π hcπ hy₀
    have hP' : HasProjectiveDimensionLT ((stk y).obj P) (e + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (e + 1) (by lia)
    have hKpd : HasProjectiveDimensionLT ((stk y).obj (kernel π)) (e + 1) :=
      hS.hasProjectiveDimensionLT_X₁ (e + 1) hP' hpd
    obtain ⟨U₁, hy₁, hU₁⟩ := ih (kernel π) U₀ hK hy₀ hKpd
    refine ⟨U₀ ⊓ U₁, ⟨hy₀, hy₁⟩, fun q ↦ ?_⟩
    rw [show q + (e + 1) + 1 = q + e + 1 + 1 by lia]
    exact vanishesOn_homology_succ_of_cokernel Res π (q + e + 1) (hcπ.mono inf_le_left)
      ((vanishesOn_homology_of_mono_free Res i hci (q + e + 1)).mono inf_le_left)
      ((hU₁ q).mono inf_le_right)

end DCAG.SheafHomInjective
