/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DiscreteValuationRing/RamificationIndex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.IntermediateRingNoetherian
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ramification index and residue degree of extensions of discrete valuation rings

Let `A ⊂ B` be an extension of discrete valuation rings, that is an injective local ring map, with
fraction fields `K ⊂ L`. The ramification index of `B` over `A` is the integer `e ≥ 1` with
`m_A B = m_B ^ e`; equivalently `e = v_B(π_A)` for a uniformizer `π_A` of `A`. If `K` has
characteristic `p > 0` and `L / K` is purely inseparable, then `e` is a power of `p`.

If moreover `L / K` is finite, then the residue field extension `κ_A ⊂ κ_B` is finite as well, and
its degree `f`, the *residue degree*, satisfies `e * f ≤ [L : K]`. Both `e` and `f` are
multiplicative in towers `A ⊂ B ⊂ C` of discrete valuation rings.

## Main definitions

* `DCAG.DiscreteValuationRing.Ramification.ramificationIdx`: the ramification index of the
  maximal ideal of `A` in `B`.

## Main results

* `DCAG.DiscreteValuationRing.Ramification.addVal_algebraMap_eq_ramificationIdx`: the
  `B`-valuation of the image of a
  uniformizer of `A` is the ramification index.
* `DCAG.DiscreteValuationRing.Ramification.one_le_ramificationIdx`: the ramification index is at
  least `1`.

## Implementation notes

The residue degree is `Ideal.inertiaDeg`, the dimension of the larger residue field over the
smaller one; for tag 09E5 it is spelled directly as that `Module.finrank`. Abstract fraction fields
and compatible scalar towers express the induced inclusion of fraction fields.

## References

* [Stacks Project, Tag 09E6](https://stacks.math.columbia.edu/tag/09E6)
* [Stacks Project, Tag 09E5](https://stacks.math.columbia.edu/tag/09E5)
* [Stacks Project, Tag 0BRL](https://stacks.math.columbia.edu/tag/0BRL)
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace DCAG.DiscreteValuationRing.Ramification

/-- The ramification index of `B` over `A`: the ramification index of the maximal ideal of `B`
over the maximal ideal of `A`. -/
@[sga "7 VIII 7.3.5"]
noncomputable def ramificationIdx (A B : Type*)
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B] : ℕ :=
  Ideal.ramificationIdx' (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)

/-- The ramification index of `B` over `A` is the ramification index of the maximal ideal of `A`
in the maximal ideal of `B`. -/
theorem ramificationIdx_def (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] : ramificationIdx A B =
      Ideal.ramificationIdx' (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B) := rfl

/-- For an extension of discrete valuation rings `A → B` and any uniformizer `π_A` of `A`, the
`B`-valuation of the image of `π_A` equals the ramification index of `B` over `A`. -/
theorem addVal_algebraMap_eq_ramificationIdx (A B : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
    [FaithfulSMul A B] (πA : A) (hπA : Irreducible πA) :
    IsDiscreteValuationRing.addVal B (algebraMap A B πA) = (ramificationIdx A B : ℕ∞) := by
  rw [ramificationIdx_def]
  set f := algebraMap A B
  obtain ⟨πB, hπB⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hπA.ne_zero) hπB
  have hval : IsDiscreteValuationRing.addVal B (f πA) = (n : ℕ∞) :=
    IsDiscreteValuationRing.addVal_def (f πA) u hπB n hn
  rw [hval]
  congr 1
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer πA).mp hπA,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer πB).mp hπB]
  symm
  apply Ideal.ramificationIdx'_spec <;>
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton]
  · exact hn ▸ Dvd.intro_left _ rfl
  · intro hdvd
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hval, hπB.addVal_pow] at hdvd
    exact n.not_succ_le_self (by exact_mod_cast hdvd)

/-- The ramification index of an extension of discrete valuation rings is at least `1`. -/
theorem one_le_ramificationIdx (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [FaithfulSMul A B]
    [IsLocalHom (algebraMap A B)] : 1 ≤ ramificationIdx A B := by
  obtain ⟨πA, hπA⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hne : IsDiscreteValuationRing.addVal B (algebraMap A B πA) ≠ 0 := fun h0 =>
    hπA.not_isUnit (isUnit_of_map_unit _ πA (IsDiscreteValuationRing.addVal_eq_zero_iff.mp h0))
  rw [addVal_algebraMap_eq_ramificationIdx A B πA hπA] at hne
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne)

end DCAG.DiscreteValuationRing.Ramification
