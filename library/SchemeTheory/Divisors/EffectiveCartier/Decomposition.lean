/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Decomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Regular.Flat
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.IdealSheafSections
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import Mathlib.Topology.GDelta.Basic
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization

/-!
# Writing an effective Cartier divisor as a sum of integral ones

Let `X` be a Noetherian scheme and `D ⊆ X` an effective Cartier divisor.  If the points of `D`
are covered by a family `Dᵢ` of *integral* effective Cartier divisors, then `D` is a finite
nonnegative combination `D = Σ aᵢ Dᵢ` of members of that family; in the ideal-sheaf presentation
used here, `ℐ_D = Π ℐ_{Dᵢ}^{aᵢ}`.  Such a covering family exists as soon as the local rings of `X`
along `D` are factorial, and in particular when `X` is regular.

## Main results

* `AlgebraicGeometry.isNowhereDense_supportSet_of_isEffectiveCartierDivisor`: the support of an
  effective Cartier divisor is nowhere dense.

## References

* [Stacks Project, Tag 0BCP](https://stacks.math.columbia.edu/tag/0BCP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- A nonzerodivisor of the sections over a nonempty compact open of a scheme has nonempty basic
open. -/
private theorem basicOpen_ne_bot_of_isRegular {X : Scheme.{u}} {U : X.Opens}
    (hU : IsCompact (U : Set X)) {f : Γ(X, U)} (hf : _root_.IsRegular f)
    (hne : U ≠ ⊥) : X.basicOpen f ≠ ⊥ := by
  intro hbot
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU f).mpr hbot
  have hone : (1 : Γ(X, U)) = 0 := (hf.left.pow n) (by simp [hn])
  exact hne (by rw [← X.basicOpen_one (U := U), hone, Scheme.basicOpen_zero])

/-- The restriction of a nonzerodivisor on an affine open to a basic open of it is a
nonzerodivisor. -/
private theorem isRegular_restrict_basicOpen {X : Scheme.{u}} {U W : X.affineOpens}
    (hUW : (W : X.Opens) ≤ (U : X.Opens)) (g f : Γ(X, U))
    (e : W.1 = X.basicOpen g) (hf : _root_.IsRegular f) :
    _root_.IsRegular ((X.presheaf.map (homOfLE hUW).op).hom f) := by
  let : Algebra (Γ(X, U)) (Γ(X, W)) := (X.presheaf.map (homOfLE hUW).op).hom.toAlgebra
  let : IsLocalization.Away g (Γ(X, W)) :=
    U.2.isLocalization_of_eq_basicOpen g (homOfLE hUW) e
  have hsmul : IsSMulRegular (Γ(X, W)) ((X.presheaf.map (homOfLE hUW).op).hom f) :=
    hf.isSMulRegular.of_isLocalization (Γ(X, W)) (.powers g)
  exact ⟨fun a b hab => hsmul (by simpa [Algebra.smul_def] using hab),
    fun a b hab => hsmul (by simpa [Algebra.smul_def, mul_comm] using hab)⟩

/-- The support of an effective Cartier divisor on a scheme is nowhere dense. -/
theorem isNowhereDense_supportSet_of_isEffectiveCartierDivisor
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) :
    IsNowhereDense (I.supportSet : Set X) := by
  rw [IsNowhereDense, I.isClosed_supportSet.closure_eq]
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hxInt => ?_
  have hx : x ∈ I.supportSet := interior_subset hxInt
  obtain ⟨U, hU, hxU, f, hf, e, he⟩ :=
    (isEffectiveCartierDivisor_iff_affineLocal I).mp hI x hx
  have hideal : I.ideal ⟨U, hU⟩ = Ideal.span {f} := ideal_eq_quotient_of_chart I U hU _ e he
  have hmiss : ∀ z : X, z ∈ (U : Set X) → z ∈ I.supportSet → z ∉ X.basicOpen f := by
    intro z hzU hz
    have hzero := (I.mem_supportSet_iff_of_mem (U := ⟨U, hU⟩) hzU).mp hz
    rwa [hideal, X.zeroLocus_span, X.zeroLocus_singleton] at hzero
  let V : X.Opens := ⟨interior (I.supportSet : Set X) ∩ (U : Set X), isOpen_interior.inter U.2⟩
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, ⟨hxInt, hxU⟩⟩ hxU
  have hWU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hle : X.basicOpen ((X.presheaf.map (homOfLE hWU).op).hom f) ≤
      X.basicOpen g ⊓ X.basicOpen f := le_of_eq (Scheme.basicOpen_res _ _ _)
  refine basicOpen_ne_bot_of_isRegular (hU.basicOpen g).isCompact
    (isRegular_restrict_basicOpen (U := ⟨U, hU⟩)
      (W := X.affineBasicOpen (U := ⟨U, hU⟩) g) hWU g f rfl hf)
    (fun hbot => by simp [hbot] at hxg)
    (le_antisymm (hle.trans fun z hz =>
      absurd hz.2 (hmiss z (hWU hz.1) (interior_subset (hgV hz.1).1))) bot_le)

end AlgebraicGeometry

end
