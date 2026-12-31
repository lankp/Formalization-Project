/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/FlatSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SetTheory.Monomorphism
public import SchemeTheory.MorphismsOfSchemes.Flat.FaithfullyFlatSections

/-!
# The size of the target of a flat surjective morphism

## Main results

* `AlgebraicGeometry.Scheme.mk_sections_le_two_pow_size`: `#Γ(X, U) ≤ 2 ^ size X` for every open
  `U`.
* `AlgebraicGeometry.Scheme.size_le_of_flat_of_surjective`: `size V ≤ max (2 ^ #W) (2 ^ size W)` for
  a flat surjective morphism `W ⟶ V`.
* `AlgebraicGeometry.Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit`: if `size W < κ` for
  a strong limit cardinal `κ`, then `size V < κ`.
-/

@[expose] public section

open Cardinal CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme `X` has at most `2 ^ size X` sections over any open. -/
theorem Scheme.mk_sections_le_two_pow_size (X : Scheme.{u}) (U : X.Opens) :
    #Γ(X, U) ≤ 2 ^ X.size := by
  have hcov : ∀ x ∈ U, ∃ A : {A : X.affineOpens // A.1 ≤ U}, x ∈ (A.1.1 : X.Opens) :=
    fun x hx ↦ by
      obtain ⟨A, hA, hxA, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) hx
      exact ⟨⟨⟨A, hA⟩, hsub⟩, hxA⟩
  refine (mk_le_of_injective
    (X.sections_restrict_injective_of_cover _ U (fun A ↦ A.2) hcov)).trans ?_
  rw [mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ ↦ X.size)
    fun A : {A : X.affineOpens // A.1 ≤ U} ↦ X.mk_sections_le_size A.1).trans ?_
  rw [Cardinal.prod_const']
  calc X.size ^ #{A : X.affineOpens // A.1 ≤ U}
      ≤ X.size ^ X.size :=
        power_le_power_left (aleph0_pos.trans_le (X.aleph0_le_size)).ne'
          ((mk_subtype_le _).trans (X.mk_affineOpens_le_size))
    _ ≤ (2 ^ X.size) ^ X.size := power_le_power_right (cantor _).le
    _ = 2 ^ (X.size * X.size) := (power_mul ..).symm
    _ = 2 ^ X.size := by rw [mul_eq_self X.aleph0_le_size]

/-- Let `f : W ⟶ V` be a flat surjective morphism of schemes. Then
`size V ≤ max (2 ^ #W) (2 ^ size W)`. -/
theorem Scheme.size_le_of_flat_of_surjective {W V : Scheme.{u}} (f : W ⟶ V) [Flat f]
    [Surjective f] :
    V.size ≤ max (2 ^ #(W : Type u)) (2 ^ W.size) :=
  Scheme.size_le_of_bounds
    (le_max_of_le_right (W.aleph0_le_size.trans (cantor _).le))
    (le_max_of_le_left (V.mk_affineOpens_le_two_pow.trans
      (power_le_power_left two_ne_zero (mk_le_of_surjective f.surjective))))
    fun A ↦ le_max_of_le_right
      ((mk_le_of_injective (f.app_injective_of_flat_of_surjective A.1)).trans
        (W.mk_sections_le_two_pow_size _))

/-- Let `f : W ⟶ V` be a flat surjective morphism of schemes. Then `size V ≤ 2 ^ 2 ^ size W`. -/
theorem Scheme.size_le_two_pow_two_pow_size_of_flat_of_surjective {W V : Scheme.{u}} (f : W ⟶ V)
    [Flat f] [Surjective f] :
    V.size ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ W.size :=
  (Scheme.size_le_of_flat_of_surjective f).trans <| max_le
    (power_le_power_left two_ne_zero W.mk_le_two_pow_size)
    (power_le_power_left two_ne_zero (cantor _).le)

/-- If `size W < κ` for a strong limit cardinal `κ`, then `max (2 ^ #W) (2 ^ size W) < κ`. -/
theorem Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit {κ : Cardinal.{u}}
    (hsl : Cardinal.IsStrongPrelimit κ) {W : Scheme.{u}} (hW : W.size < κ) :
    max (2 ^ #(W : Type u)) (2 ^ W.size) < κ :=
  max_lt (hsl (W.mk_le_two_pow_size.trans_lt (hsl hW))) (hsl hW)

/-- Let `f : W ⟶ V` be a flat surjective morphism of schemes and `size W < κ` for a strong limit
cardinal `κ`. Then `size V < κ`. -/
theorem Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit {κ : Cardinal.{u}}
    (hsl : Cardinal.IsStrongPrelimit κ) {W V : Scheme.{u}} (f : W ⟶ V) [Flat f] [Surjective f]
    (hW : W.size < κ) :
    V.size < κ :=
  (Scheme.size_le_of_flat_of_surjective f).trans_lt
    (Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit hsl hW)

end AlgebraicGeometry
