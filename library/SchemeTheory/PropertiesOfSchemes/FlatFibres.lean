/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# Dimension and Cohen–Macaulayness along a flat morphism of schemes

Let $\varphi \colon A \to B$ be a flat morphism of locally Noetherian schemes.  The dimension of
$A$ is the supremum of $\dim \mathcal{O}_{B,b} + \dim A_b$ over the points $b$ of $B$, and $A$ is
Cohen–Macaulay if and only if $\mathcal{O}_{B,b}$ and the fibre $A_b$ are Cohen–Macaulay for every
$b$ with $A_b \neq \emptyset$.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_eq_iSup_add_topologicalKrullDim_fiber_of_flat`: the
  dimension.
* `AlgebraicGeometry.isMaximalCohenMacaulay_stalk_iff_of_flat`: the local statement at a point.
* `AlgebraicGeometry.forall_isMaximalCohenMacaulay_stalk_iff_of_flat`: the global statement.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.4 (4), (5), proof.
* [Stacks] The Stacks Project, Tags 00ON, 045J and 04MU.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If `x + f i ≤ c` for every member of a nonempty family `f` of extended natural numbers, then
`x + ⨆ i, f i ≤ c`. -/
private theorem _root_.WithBot.add_iSup_coe_le {ι : Type*} [Nonempty ι] {x c : WithBot ℕ∞}
    {f : ι → ℕ∞}
    (h : ∀ i, x + f i ≤ c) : x + ⨆ i, (f i : WithBot ℕ∞) ≤ c := by
  induction x with
  | bot => simp
  | coe x =>
    induction c with
    | bot => exact absurd (h (Classical.arbitrary ι)) (by simp [← WithBot.coe_add])
    | coe c =>
      rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithBot.coe_add, WithBot.coe_le_coe,
        ENat.add_iSup]
      exact iSup_le fun i ↦ by exact_mod_cast h i

variable {A B : Scheme.{u}} (φ : A ⟶ B) [Flat φ] [IsLocallyNoetherian A]

/-- **The dimension of the source of a flat morphism** of locally Noetherian schemes is the supremum
of the sums of the dimension of the local ring at a point of the target and of the dimension of the
fibre over it.  At each point this is AxiomMath's
`AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` (Stacks, Tag 00ON),
and the dimension of a scheme is the supremum of those of its local rings (Tag 04MU). -/
theorem topologicalKrullDim_eq_iSup_add_topologicalKrullDim_fiber_of_flat [IsLocallyNoetherian B] :
    topologicalKrullDim A = ⨆ b : B,
      ringKrullDim (B.presheaf.stalk b) + topologicalKrullDim (φ.fiber b) := by
  refine le_antisymm ?_ (iSup_le fun b ↦ ?_)
  · rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
    refine iSup_le fun a ↦ ?_
    refine (ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat φ a).trans_le ?_
    refine le_trans ?_ (le_iSup (fun b : B ↦
      ringKrullDim (B.presheaf.stalk b) + topologicalKrullDim (φ.fiber b)) (φ a))
    refine add_le_add_right ?_ _
    rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
    exact le_iSup (fun z ↦ ringKrullDim ((φ.fiber (φ a)).presheaf.stalk z)) _
  · cases isEmpty_or_nonempty (φ.fiber b) with
    | inl h => simp [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk (φ.fiber b)]
    | inr h =>
      have hd (z : φ.fiber b) : ∃ d : ℕ∞, ringKrullDim ((φ.fiber b).presheaf.stalk z) = d :=
        ⟨_, (WithBot.coe_unbot _ (ringKrullDim_eq_bot_iff_subsingleton.not.2
          (not_subsingleton _))).symm⟩
      choose d hd using hd
      rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk (φ.fiber b)]
      simp_rw [hd]
      refine WithBot.add_iSup_coe_le fun z ↦ ?_
      rw [← hd]
      obtain ⟨⟨a, rfl⟩, rfl⟩ := (φ.fiberHomeo b).symm.surjective z
      refine (ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat φ a).symm.trans_le ?_
      rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
      exact le_iSup (fun a ↦ ringKrullDim (A.presheaf.stalk a)) a

/-- **Cohen–Macaulay local rings along a flat morphism** (Stacks, Tag 045J): for a flat morphism
with locally Noetherian source, the local ring at `a` is Cohen–Macaulay if and only if the local
ring at the image and the local ring of the fibre at `a` are. -/
theorem isMaximalCohenMacaulay_stalk_iff_of_flat (a : A) :
    Module.IsMaximalCohenMacaulay (A.presheaf.stalk a) (A.presheaf.stalk a) ↔
      Module.IsMaximalCohenMacaulay (B.presheaf.stalk (φ a)) (B.presheaf.stalk (φ a)) ∧
        Module.IsMaximalCohenMacaulay ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a))
          ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a)) := by
  algebraize [(φ.stalkMap a).hom]
  have : Module.Flat (B.presheaf.stalk (φ a)) (A.presheaf.stalk a) := Flat.stalkMap φ a
  have : IsLocalHom (algebraMap (B.presheaf.stalk (φ a)) (A.presheaf.stalk a)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap a).hom)
  rw [Module.isMaximalCohenMacaulay_self_iff_of_flat (B.presheaf.stalk (φ a)) (A.presheaf.stalk a)]
  refine and_congr_right fun _ ↦ ?_
  let e := quotientStalkEquivFiberStalk φ a
  let J := (IsLocalRing.maximalIdeal (B.presheaf.stalk (φ a))).map
    (algebraMap (B.presheaf.stalk (φ a)) (A.presheaf.stalk a))
  have hJ : Function.Surjective (algebraMap (A.presheaf.stalk a) (A.presheaf.stalk a ⧸ J)) :=
    Ideal.Quotient.mk_surjective
  have : IsLocalRing (A.presheaf.stalk a ⧸ J) := e.symm.isLocalRing
  rw [← Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e, Module.IsMaximalCohenMacaulay,
    Module.depth_eq_depth_map_algebraMap hJ, IsLocalRing.map_maximalIdeal_of_surjective _ hJ]
  rfl

/-- **Cohen–Macaulayness of the source of a flat morphism** with locally Noetherian source: all
local rings of `A` are Cohen–Macaulay if and only if, for every point `b` of `B` with nonempty
fibre, the local ring at `b` and all local rings of the fibre are Cohen–Macaulay. -/
theorem forall_isMaximalCohenMacaulay_stalk_iff_of_flat :
    (∀ a : A, Module.IsMaximalCohenMacaulay (A.presheaf.stalk a) (A.presheaf.stalk a)) ↔
      ∀ b : B, Nonempty (φ.fiber b) →
        Module.IsMaximalCohenMacaulay (B.presheaf.stalk b) (B.presheaf.stalk b) ∧
          ∀ z : φ.fiber b, Module.IsMaximalCohenMacaulay ((φ.fiber b).presheaf.stalk z)
            ((φ.fiber b).presheaf.stalk z) := by
  refine ⟨fun h b ⟨z₀⟩ ↦ ⟨?_, fun z ↦ ?_⟩, fun h a ↦ ?_⟩
  · obtain ⟨⟨a, rfl⟩, -⟩ := (φ.fiberHomeo b).symm.surjective z₀
    exact ((isMaximalCohenMacaulay_stalk_iff_of_flat φ a).1 (h a)).1
  · obtain ⟨⟨a, rfl⟩, rfl⟩ := (φ.fiberHomeo b).symm.surjective z
    exact ((isMaximalCohenMacaulay_stalk_iff_of_flat φ a).1 (h a)).2
  · have hb := h (φ a) ⟨φ.asFiber a⟩
    exact (isMaximalCohenMacaulay_stalk_iff_of_flat φ a).2 ⟨hb.1, hb.2 _⟩

end AlgebraicGeometry
