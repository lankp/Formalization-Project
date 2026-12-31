/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MorphismWeaklyAssociated/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# Weakly associated points of a direct image

Let `f : X ⟶ S` be a finite morphism of schemes and let `F` be a quasi-coherent `𝒪_X`-module. The
weakly associated points of `f_* F` are the images of those of `F` ([Stacks, Tag 05EZ]).

## Main results

* `AlgebraicGeometry.weaklyAssociatedPoints_pushforward_eq_image_of_isFinite`

## References

* [Stacks Project, Tag 05EZ](https://stacks.math.columbia.edu/tag/05EZ)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- Contracting a prime of the sections over `f ⁻¹ᵁ U` along `f.app U` gives the prime of the
image point. -/
private theorem comap_app_primeIdealOf
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] {U : S.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ f ⁻¹ᵁ U) :
    Ideal.comap (f.app U).hom ((hU.preimage f).primeIdealOf ⟨x, hx⟩).asIdeal =
      (hU.primeIdealOf ⟨f x, hx⟩).asIdeal := by
  have hc := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE U hU _ (hU.preimage f) le_rfl hx)
  change Ideal.comap _ _ = _ at hc
  simpa only [Scheme.Hom.app_eq_appLE] using hc

/-- A weakly associated prime of the sections of `F` over the preimage of an affine open `U`
which contracts to the prime of `s ∈ U` exhibits `s` as the image of a weakly associated point
of `F`. -/
private theorem mem_image_weaklyAssociatedPoints_of_comap_eq
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent]
    {U : S.Opens} (hU : IsAffineOpen U) {s : S} (hsU : s ∈ U) {q : Ideal Γ(X, f ⁻¹ᵁ U)}
    (hq : IsWeaklyAssociatedPrime Γ(X, f ⁻¹ᵁ U) Γ(F, f ⁻¹ᵁ U) q)
    (hqs : Ideal.comap (f.app U).hom q = (hU.primeIdealOf ⟨s, hsU⟩).asIdeal) :
    s ∈ f '' DCAG.Divisors.weaklyAssociatedPoints F := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let q' : Spec Γ(X, f ⁻¹ᵁ U) := ⟨q, hq.isPrime⟩
  let x : X := hV.fromSpec q'
  have hxV : x ∈ f ⁻¹ᵁ U := by
    have hx : hV.fromSpec q' ∈ Set.range hV.fromSpec := Set.mem_range_self q'
    rwa [hV.range_fromSpec] at hx
  have hqx : hV.primeIdealOf ⟨x, hxV⟩ = q' :=
    hV.fromSpec.isOpenEmbedding.injective (by rw [hV.fromSpec_primeIdealOf])
  refine ⟨x, ?_, ?_⟩
  · rwa [DCAG.Divisors.mem_weaklyAssociatedPoints_iff,
      ← isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F _ hV x hxV, hqx]
  · have hc := comap_app_primeIdealOf f hU hxV
    rw [hqx] at hc
    have he : hU.primeIdealOf ⟨f x, hxV⟩ = hU.primeIdealOf ⟨s, hsU⟩ :=
      PrimeSpectrum.ext (hc.symm.trans hqs)
    exact congrArg Subtype.val
      ((CategoryTheory.ConcreteCategory.bijective_of_isIso hU.isoSpec.hom.base).injective he)

/-- For a finite morphism, the weakly associated points of the pushforward of a quasi-coherent
module are the images of its weakly associated points ([Stacks, Tag 05EZ]). -/
@[stacks 05EZ]
theorem weaklyAssociatedPoints_pushforward_eq_image_of_isFinite
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (F : X.Modules) [F.IsQuasicoherent] :
    DCAG.Divisors.weaklyAssociatedPoints ((Scheme.Modules.pushforward f).obj F) =
      f '' DCAG.Divisors.weaklyAssociatedPoints F := by
  ext s
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let V : X.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let : Algebra Γ(S, U) Γ(X, V) := (f.app U).hom.toAlgebra
  let : Module Γ(X, V) Γ((Scheme.Modules.pushforward f).obj F, U) := by
    change Module Γ(X, V) Γ(F, V)
    infer_instance
  let : IsScalarTower Γ(S, U) Γ(X, V)
      Γ((Scheme.Modules.pushforward f).obj F, U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hfin : Module.Finite Γ(S, U) Γ(X, V) := f.finite_app U hU
  rw [DCAG.Divisors.mem_weaklyAssociatedPoints_iff,
    ← isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint
      ((Scheme.Modules.pushforward f).obj F) U hU s hsU,
    mem_weakAss_iff_exists_comap_of_finite
      (M := Γ((Scheme.Modules.pushforward f).obj F, U)) hfin]
  refine ⟨fun ⟨q, hq, hqs⟩ ↦ mem_image_weaklyAssociatedPoints_of_comap_eq f F hU hsU hq hqs, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hxV : x ∈ V := hsU
  refine ⟨(hV.primeIdealOf ⟨x, hxV⟩).asIdeal,
    (isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F V hV x hxV).2 hx, ?_⟩
  simpa only [RingHom.algebraMap_toAlgebra] using comap_app_primeIdealOf f hU hxV

end AlgebraicGeometry
