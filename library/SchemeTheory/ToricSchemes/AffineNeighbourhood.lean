/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.AffineOpen
public import SchemeTheory.ToricSchemes.BoundaryDivisor

/-!
# Translates of open subschemes of a toric variety

The translate of a basic open subset by a point of the torus, and the union of the translates of an
open subscheme.

## Main definitions

* `DCAG.Toric.orbitOpen`: the union of the translates of an open subscheme.

## Tags

toric variety, torus action
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]
  (i : splitTorus k M ⟶ Z) [IsToricVariety i]

include i in
theorem isSeparated_left : Z.left.IsSeparated := by
  have : IsSeparated Z.hom := inferInstance
  constructor
  rw [← Limits.terminal.comp_from Z.hom]
  infer_instance

/-- For a monomial that is regular on an open subscheme `V` stable under the translations, the set
of points of `V` where the monomial is invertible is stable under the translations. -/
theorem translateLeft_preimage_basicOpen {V : Z.left.Opens} [Nonempty V]
    (hV : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M, (translateLeft p).hom ⁻¹ᵁ V = V)
    {s : Γ(Z.left, V)} {u : M}
    (hs : Z.left.germToFunctionField V s = (chart i).toFunctionField (.single u 1))
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    (translateLeft p).hom ⁻¹ᵁ Z.left.basicOpen s = Z.left.basicOpen s := by
  have hu : (chart i).toFunctionField (.single u 1) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (toFunctionField_single_mul_neg i u)
  have hW {x : Z.left} (hx : x ∈ V) : x ∈ Z.left.basicOpen s ↔
      (chart i).toFunctionField (.single (-u) 1) ∈ Z.left.regularAt x := by
    rw [Scheme.mem_basicOpen_iff_inv_mem_regularAt hx, hs, inv_toFunctionField_single]
    exact and_iff_right hu
  have key (q : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (x : Z.left)
      (hx : (translateLeft q).hom x ∈ Z.left.basicOpen s) : x ∈ Z.left.basicOpen s := by
    have hxV : (translateLeft q).hom x ∈ V := Z.left.basicOpen_le s hx
    have hxV' : x ∈ V := (hV q).le hxV
    obtain ⟨t, rfl⟩ := torusPoint_surjective q
    have h1 := Scheme.functionFieldMap_mem_regularAt (translateLeft (torusPoint t)).hom
      ((hW hxV).1 hx)
    rw [functionFieldMap_translate_toFunctionField, AddMonoidAlgebra.rescale_single,
      _root_.mul_one] at h1
    have ht : t (.ofAdd (-u)) ≠ 0 := (t.toHomUnits (.ofAdd (-u))).ne_zero
    have h2 := Subring.mul_mem _ (algebraMap_mem_regularAt i (t (.ofAdd (-u)))⁻¹ x) h1
    rw [← map_mul, AddMonoidAlgebra.coe_algebraMap] at h2
    generalize t (.ofAdd (-u)) = c at ht h2
    refine (hW hxV').2 ?_
    convert h2 using 2
    simp [AddMonoidAlgebra.single_mul_single, ht]
  ext x
  refine ⟨key p x, fun hx ↦ key p⁻¹ _ ?_⟩
  rwa [← translateLeft_mul_apply, inv_mul_cancel, translateLeft_one_apply]

/-- The union of the translates of the open subscheme `B` by the points of the torus. -/
noncomputable def orbitOpen (B : Z.left.Opens) : Z.left.Opens :=
  ⨆ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M, (translateLeft p).hom ⁻¹ᵁ B

theorem mem_orbitOpen {B : Z.left.Opens} {x : Z.left} : x ∈ orbitOpen (M := M) B ↔
    ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M, (translateLeft p).hom x ∈ B :=
  TopologicalSpace.Opens.mem_iSup

theorem le_orbitOpen (B : Z.left.Opens) : B ≤ orbitOpen (M := M) B := fun x hx ↦
  mem_orbitOpen.2 ⟨1, by rwa [translateLeft_one_apply]⟩

/-- The union of the translates is stable under the translations. -/
theorem translateLeft_preimage_orbitOpen (B : Z.left.Opens)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    (translateLeft p).hom ⁻¹ᵁ orbitOpen (M := M) B = orbitOpen (M := M) B := by
  ext x
  refine Iff.trans (mem_orbitOpen (x := (translateLeft p).hom x))
    (Iff.trans ?_ mem_orbitOpen.symm)
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q * p, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q * p⁻¹, ?_⟩⟩
  · rwa [translateLeft_mul_apply]
  · rwa [← translateLeft_mul_apply, inv_mul_cancel_right]

end DCAG.Toric
