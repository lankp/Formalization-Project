/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr
public import SchemeTheory.Varieties.Smooth.SmoothLocus

import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothAtPoint
import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
import SchemeTheory.Varieties.Smooth.ConnectedRelativeDimension

/-!
# The smooth locus of a normal variety

Over a perfect field, the smooth locus of a normal integral scheme locally of finite type consists
of the regular points, contains the points of codimension at most one, and is smooth of relative
dimension the dimension of the scheme.

## Main results

* `AlgebraicGeometry.exists_opens_smoothOfRelativeDimension_of_isNormal`
-/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- The local rings of a locally Noetherian normal scheme at the points of codimension at
most one are regular. -/
theorem isRegularLocalRing_stalk_of_coheight_le_one {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] {z : Z} (hz : Order.coheight z ≤ 1) :
    IsRegularLocalRing (Z.presheaf.stalk z) := by
  rcases hz.lt_or_eq with h | h
  · have hdim : ringKrullDim (Z.presheaf.stalk z) = 0 := by
      rw [ringKrullDim_stalk_eq_coheight, Order.lt_one_iff.mp h, WithBot.coe_zero]
    have : Ring.KrullDimLE 0 (Z.presheaf.stalk z) := by
      rw [Ring.krullDimLE_iff, hdim, Nat.cast_zero]
    have := (Ring.KrullDimLE.isField_of_isDomain (R := Z.presheaf.stalk z)).isPrincipalIdealRing
    infer_instance
  · have := isDiscreteValuationRing_stalk_of_coheight_eq_one h
    infer_instance

/-- Let `Z` be a normal integral scheme of dimension `d`, locally of finite type over a perfect
field.  There is a nonempty open subset of `Z` that is smooth of relative dimension `d`, consists of
regular points and contains every point of codimension at most one. -/
theorem exists_opens_smoothOfRelativeDimension_of_isNormal {k : Type u} [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z] [LocallyOfFiniteType f]
    {d : ℕ} (hd : topologicalKrullDim Z = d) :
    ∃ V : Z.Opens, Nonempty V ∧ SmoothOfRelativeDimension d (V.ι ≫ f) ∧
      (∀ z ∈ V, IsRegularLocalRing (Z.presheaf.stalk z)) ∧
        ∀ z : Z, Order.coheight z ≤ 1 → z ∈ V := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨h, ho, hdense⟩ := smoothAt_locus_eq_regular_locus_and_isOpen_and_dense k f
  let V : Z.Opens := ⟨_, ho⟩
  have hV (z : Z) : z ∈ V ↔ IsRegularLocalRing (Z.presheaf.stalk z) := Set.ext_iff.mp h z
  have : Nonempty V := hdense.nonempty.to_subtype
  have : IrreducibleSpace V := V.ι.isOpenEmbedding.irreducibleSpace
  have : Smooth (V.ι ≫ f) :=
    (InfinitesimalLifting.smooth_iff_forall_smoothAt _).mpr fun x ↦
      (InfinitesimalLifting.smoothAt_comp_iff_of_etale V.ι f x).mpr x.2
  obtain ⟨e, he⟩ := exists_smoothOfRelativeDimension_of_connectedSpace (V.ι ≫ f)
  have hed : e = d := by
    have h₁ := topologicalKrullDim_eq_of_smoothOfRelativeDimension (V.ι ≫ f) e
    have h₂ := topologicalKrullDim_eq_of_isOpen k Z f V V.isOpen hdense.nonempty
    exact_mod_cast h₁.symm.trans (h₂.symm.trans hd)
  exact ⟨V, inferInstance, hed ▸ he, fun z hz ↦ (hV z).mp hz, fun z hz ↦
    (hV z).mpr (isRegularLocalRing_stalk_of_coheight_le_one hz)⟩

end AlgebraicGeometry
