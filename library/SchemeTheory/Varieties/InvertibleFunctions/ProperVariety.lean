/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleFunctions/ProperVariety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.InvertibleFunctions.Basic

/-!
# Invertible functions on an open subscheme of a normal proper variety

Let `k` be an algebraically closed field.  The global functions on a proper variety over `k` are the
constants, and on an open subscheme of a normal proper variety over `k` the group of invertible
functions modulo `k^*` is finitely generated.

## Main results

* `AlgebraicGeometry.surjective_appTop_of_isAlgClosed`: the global functions on a proper variety
  over an algebraically closed field are the constants.
* `AlgebraicGeometry.forall_units_mem_range_of_isAlgClosed`: the invertible global functions are the
  nonzero constants.
* `AlgebraicGeometry.fg_units_quotient_of_isOpenImmersion_into_normal_properVariety`: the group of
  invertible functions on an open subscheme of a normal proper variety, modulo the constants, is
  finitely generated.

## References

* [Stacks Project, Tag 04L4](https://stacks.math.columbia.edu/tag/04L4)
* [Stacks Project, Tag 04L2](https://stacks.math.columbia.edu/tag/04L2)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 04L2 (4)** over an algebraically closed field: every global function on a
proper variety over an algebraically closed field `k` is a constant from `k`. -/
theorem surjective_appTop_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProperVariety k f] :
    Function.Surjective ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  let : Field Γ(X, ⊤) := (isField_of_universallyClosed k f).toField
  have : Module.Finite k Γ(X, ⊤) := by
    rw [← RingHom.finite_algebraMap]
    exact (finite_appTop_of_universallyClosed k f).comp
      (RingHom.Finite.of_surjective ((Scheme.ΓSpecIso (.of k)).inv.hom)
        (fun x ↦ ⟨(Scheme.ΓSpecIso (.of k)).hom.hom x, by simp⟩))
  have : Algebra.IsIntegral k Γ(X, ⊤) := Algebra.IsIntegral.of_finite k _
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))).surjective

/-- Every invertible global function on a proper variety over an algebraically closed field `k` is
the constant given by a unit of `k`. -/
theorem forall_units_mem_range_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProperVariety k f] (s : Γ(X, ⊤)ˣ) :
    s ∈ (Units.map (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).toMonoidHom).range := by
  let : Field Γ(X, ⊤) := (isField_of_universallyClosed k f).toField
  obtain ⟨c, hc⟩ := surjective_appTop_of_isAlgClosed k f (s : Γ(X, ⊤))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by simpa using hc.symm)
  exact ⟨Units.mk0 c hc0, Units.ext (by simpa using hc)⟩

/-- For a nonempty open subset `V` of a normal proper variety over an algebraically closed field
`k`, the group of invertible functions on `V` modulo `k^*` is finitely generated. -/
theorem fg_units_quotient_opens_of_normal_properVariety (k : Type u) [Field k] [IsAlgClosed k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [IsProperVariety k g]
    (hnorm : ∀ V : Z.affineOpens, IsIntegrallyClosed Γ(Z, V.1))
    (V : Z.Opens) (hV : (V : Set Z).Nonempty) :
    Group.FG (Γ(Z, V)ˣ ⧸ (Units.map
      ((Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toMonoidHom).range) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian Z := isNoetherian_of_locallyOfFiniteType g
  have hgen : genericPoint Z ∈ V :=
    (genericPoint_spec (α := Z)).mem_open_set_iff V.isOpen |>.mpr (by simpa using hV)
  exact fg_units_quotient_of_constant_globalUnits hnorm _
    (forall_units_mem_range_of_isAlgClosed k g) hgen

/-- For an open immersion `j : X ⟶ Z`, the restriction of global sections to the image of `j`,
followed by the isomorphism `Γ(Z, j(X)) ≅ Γ(X, ⊤)`, is the map induced by `j` on global sections. -/
private theorem map_le_top_comp_appIso {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j] :
    Z.presheaf.map (homOfLE (le_top : (j ''ᵁ (⊤ : X.Opens)) ≤ ⊤)).op ≫ (j.appIso ⊤).hom
      = j.appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE, Scheme.Hom.appTop]
  convert Category.comp_id (j.app ⊤) using 2
  rw [Subsingleton.elim (homOfLE (le_top.trans (Scheme.Hom.preimage_top j).ge))
    (𝟙 (⊤ : X.Opens))]
  simp

/-- **Stacks Project, Tag 04L4** for a normal proper variety.  Let `k` be an algebraically closed
field, let `Z` be a normal proper variety over `k` and let `j : X ⟶ Z` be an open immersion.  Then
the group of invertible functions on `X` modulo `k^*` is finitely generated. -/
theorem fg_units_quotient_of_isOpenImmersion_into_normal_properVariety
    (k : Type u) [Field k] [IsAlgClosed k] {X Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsProperVariety k g]
    (hnorm : ∀ V : Z.affineOpens, IsIntegrallyClosed Γ(Z, V.1))
    (j : X ⟶ Z) [IsOpenImmersion j] :
    Group.FG (Γ(X, ⊤)ˣ ⧸ (Units.map
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ g).appTop).hom).toMonoidHom).range) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · infer_instance
  let V : Z.Opens := j ''ᵁ ⊤
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ g).appTop).hom
  have hcomp : (j.appIso ⊤).inv.hom.comp φ =
      (Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Category.assoc, Category.assoc,
      Scheme.Hom.comp_appTop, Category.assoc, ← map_le_top_comp_appIso j, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hFG := fg_units_quotient_opens_of_normal_properVariety k g hnorm V ⟨j x, x, trivial, rfl⟩
  rw [← hcomp] at hFG
  exact Group.fg_units_quotient_of_injective φ (j.appIso ⊤).inv.hom
    (j.appIso ⊤).symm.commRingCatIsoToRingEquiv.injective

end AlgebraicGeometry

end
