/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/DimensionDrop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal

/-!
# An effective Cartier divisor drops the local dimension

Let `S` be a scheme and `D ⊆ S` an effective Cartier divisor.  At a point `s ∈ D` at which the
local dimension of `S` is finite, the local dimension of `D` is strictly smaller.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_subscheme_lt`: an effective Cartier divisor has smaller
  local dimension at every point where the ambient local dimension is finite

## References

* [Stacks Project, Tag 056N](https://stacks.math.columbia.edu/tag/056N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

/-- The dimension of an affine open is the Krull dimension of its ring of sections. -/
private lemma topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen {X : Scheme.{u}} {W : X.Opens}
    (hW : IsAffineOpen W) : topologicalKrullDim (W : Set X) = ringKrullDim Γ(X, W) :=
  (IsHomeomorph.topologicalKrullDim_eq _ hW.isoSpec.hom.homeomorph.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, W))

/-- An effective Cartier divisor has smaller local dimension at every point where the ambient
local dimension is finite. -/
@[stacks 056N]
theorem topologicalKrullDimAt_subscheme_lt {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I)
    (x : I.subscheme)
    (hfin : topologicalKrullDimAt X (I.subschemeι x) < ⊤) :
    topologicalKrullDimAt I.subscheme x <
      topologicalKrullDimAt X (I.subschemeι x) := by
  obtain ⟨⟨O, hxO, hO, hOdim⟩, -⟩ := topologicalKrullDimAt_isLeast X (I.subschemeι x)
  obtain ⟨V, hV, hxV, f, hf, hspan⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI (I.subschemeι x)
  obtain ⟨g, hgO, hxg⟩ := hV.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨_, hxO⟩ hxV
  let W : X.affineOpens := ⟨X.basicOpen g, hV.basicOpen g⟩
  let a : Γ(X, W) := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom f
  have _ := hV.isLocalization_basicOpen g
  have ha : a ∈ nonZeroDivisors Γ(X, W) := IsLocalization.map_nonZeroDivisors_le (.powers g) _
    (Submonoid.mem_map_of_mem _ (isRegular_iff_mem_nonZeroDivisors.mp hf))
  have ha0 : (I.subschemeι.app W).hom a = 0 := by
    rw [← RingHom.mem_ker, I.ker_subschemeι_app W, ← I.map_ideal (V := ⟨V, hV⟩) (X.basicOpen_le g)]
    exact Ideal.mem_map_of_mem _ (hspan ▸ Ideal.mem_span_singleton_self f)
  have hle : topologicalKrullDimAt I.subscheme x + 1 ≤ topologicalKrullDimAt X (I.subschemeι x) :=
    calc
      _ ≤ topologicalKrullDim (I.subschemeι ⁻¹ᵁ W.1 : Set I.subscheme) + 1 := add_le_add_left
        ((topologicalKrullDimAt_isLeast I.subscheme x).2 ⟨_, hxg, (I.subschemeι ⁻¹ᵁ W.1).2, rfl⟩) 1
      _ ≤ topologicalKrullDim (W.1 : Set X) := by
        rw [topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen (W.2.preimage I.subschemeι),
          topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen W.2]
        exact ringKrullDim_succ_le_of_surjective _ (I.subschemeι_app_surjective W) ha ha0
      _ ≤ _ := (Topology.IsEmbedding.inclusion hgO).isInducing.topologicalKrullDim_le.trans hOdim.ge
  have hne : topologicalKrullDimAt X (I.subschemeι x) ≠ ⊥ := fun h =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty O).mp (hOdim.symm.trans h)).false ⟨_, hxO⟩
  revert hle hne hfin
  cases topologicalKrullDimAt X (I.subschemeι x) with
  | bot => exact fun _ _ h => absurd rfl h
  | coe n => cases n with
    | top => exact fun h _ _ => absurd rfl h.ne
    | coe n => exact fun _ h _ => ENat.WithBot.add_one_le_natCast_iff.mp h

end AlgebraicGeometry

end
