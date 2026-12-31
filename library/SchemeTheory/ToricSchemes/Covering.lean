/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.AffineNeighbourhood
public import SchemeTheory.ToricSchemes.Sumihiro.Toric

/-!
# The covering of a toric variety by affine toric varieties

A normal toric variety over an algebraically closed field is covered by affine open subschemes that
are stable under the torus and contain it.  The ring of functions on such a subscheme is the
subalgebra $k[σ^∨ ∩ M]$ of $k[M]$ for exactly one strongly convex rational cone `σ`.

## Main results

* `DCAG.Toric.exists_isAffineOpen_isStable`: the covering.
* `DCAG.Toric.existsUnique_isRationalCone_of_iso`: the cone of an affine open subscheme.

## Implementation notes

A split torus `T` is isomorphic to the spectrum of the group algebra of a lattice.  The action of
`T` on `Z` is transported along such an isomorphism by restriction of scalars.

## References

* [David A. Cox, John B. Little and Henry K. Schenck, *Toric varieties*, 3.1]

## Tags

toric variety, affine covering, cone
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {S T Z : Over (Spec (.of k))} [GrpObj S] [GrpObj T] [ModObj T Z]

/-- An open subscheme is stable under `T` if and only if it is stable under a group scheme
isomorphic to `T`. -/
theorem isStable_scalarRestriction_iff (e : S ≅ T) [IsMonHom e.hom] {W : Z.left.Opens} :
    letI := Mod.scalarRestriction e.hom Z
    IsStable S W ↔ IsStable T W := by
  let := Mod.scalarRestriction e.hom Z
  have h1 : ModObj.smul (M := S) (X := Z) = e.hom ▷ Z ≫ ModObj.smul (M := T) (X := Z) := rfl
  have h2 : snd S Z = e.hom ▷ Z ≫ snd T Z := (whiskerRight_snd _ _).symm
  have h3 : Function.Surjective (e.hom ▷ Z).left :=
    (Scheme.homeoOfIso ((Over.forget _).mapIso (whiskerRightIso e Z))).surjective
  rw [IsStable, IsStable, h1, h2]
  exact ⟨fun h ↦ TopologicalSpace.Opens.ext (h3.preimage_injective (congrArg (·.1) h)),
    fun h ↦ congrArg ((e.hom ▷ Z).left ⁻¹ᵁ ·) h⟩

/-- A toric variety for the torus `T` is one for every group scheme isomorphic to `T`. -/
theorem isToricVariety_scalarRestriction (e : S ≅ T) [IsMonHom e.hom] (i : T ⟶ Z)
    [IsToricVariety i] :
    letI := Mod.scalarRestriction e.hom Z
    IsToricVariety (e.hom ≫ i) := by
  let := Mod.scalarRestriction e.hom Z
  have h1 : ModObj.smul (M := S) (X := Z) = e.hom ▷ Z ≫ ModObj.smul (M := T) (X := Z) := rfl
  exact
    { toIsVariety := IsToricVariety.toIsVariety i
      toIsNormal := IsToricVariety.toIsNormal i
      toIsOpenImmersion := by
        rw [Over.comp_left]
        infer_instance
      mul_comp := by
        rw [h1, IsMonHom.mul_hom_assoc, IsToricVariety.mul_comp, tensorHom_def', Category.assoc,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc,
          whisker_exchange_assoc, whisker_exchange_assoc] }

omit [ModObj T Z] [GrpObj S] [GrpObj T] in
/-- An open subscheme that contains the image of `S`, for an isomorphism of `S` with `T`, contains
the image of `T`. -/
theorem opensRange_le_of_top_le_preimage_comp (e : S ≅ T) (i : T ⟶ Z) [IsOpenImmersion i.left]
    {W : Z.left.Opens} (h : ⊤ ≤ (e.hom ≫ i).left ⁻¹ᵁ W) : i.left.opensRange ≤ W := by
  rintro _ ⟨x, rfl⟩
  have h1 : (e.hom ≫ i).left (e.inv.left x) = i.left x :=
    congr($(congrArg (fun f : T ⟶ Z ↦ f.left) (e.inv_hom_id_assoc i)) x)
  exact h1 ▸ h (TopologicalSpace.Opens.mem_top (e.inv.left x))

/-- **The covering of a toric variety.**  Every point of a normal toric variety over an
algebraically closed field lies in an affine open subscheme that is stable under the torus and
contains it. -/
theorem exists_isAffineOpen_isStable [IsAlgClosed k] [IsSplitTorus k T] (i : T ⟶ Z)
    [IsToricVariety i] (z : Z.left) :
    ∃ W : Z.left.Opens, z ∈ W ∧ IsAffineOpen W ∧ IsStable T W ∧ i.left.opensRange ≤ W := by
  obtain ⟨M, _, _, _, e, he⟩ := IsSplitTorus.exists_iso (k := k) (T := T)
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  let := Mod.scalarRestriction e.symm.hom Z
  have := isToricVariety_scalarRestriction e.symm i
  obtain ⟨W, hz, hW, hs⟩ := exists_isAffineOpen_isStable_splitTorus (e.symm.hom ≫ i) z
  exact ⟨W, hz, hW, (isStable_scalarRestriction_iff e.symm).1 hs,
    opensRange_le_of_top_le_preimage_comp e.symm i
      (top_le_preimage_of_isStable (e.symm.hom ≫ i) hs fun h ↦ by simp [h] at hz)⟩

/-- **The cone of an affine open subscheme.**  Let `Z` be a normal toric variety over an infinite
field for a torus `T` that is isomorphic to the spectrum of $k[M]$ for a lattice `M`, and let `W` be
an affine open subscheme that is stable under `T` and contains `T`.  Restriction to the torus is
injective on the ring of functions on `W`, and its image is $k[σ^∨ ∩ M]$ for exactly one strongly
convex rational cone `σ`. -/
theorem existsUnique_isRationalCone_of_iso [Infinite k] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (e : splitTorus k M ≅ T) [IsMonHom e.hom] (i : T ⟶ Z)
    [IsToricVariety i] {W : Z.left.Opens} (hW : IsAffineOpen W) (hs : IsStable T W)
    (hT : ⊤ ≤ (e.hom ≫ i).left ⁻¹ᵁ W) :
    Function.Injective (restrictTorus (e.hom ≫ i) W hT) ∧
    ∃! σ : PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M), IsRationalCone σ ∧
      (restrictTorus (e.hom ≫ i) W hT).range =
        (monoidSubalgebra k (dualMonoid σ)).toSubring := by
  let := Mod.scalarRestriction e.hom Z
  have := isToricVariety_scalarRestriction e i
  exact existsUnique_isRationalCone (e.hom ≫ i) hW ((isStable_scalarRestriction_iff e).2 hs) hT

end DCAG.Toric
