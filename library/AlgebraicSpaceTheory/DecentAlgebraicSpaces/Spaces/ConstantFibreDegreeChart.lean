/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConstantFibreDegreeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification

/-!
# Étale charts of constant fibre degree

Let `V ⟶ Z` be a separated étale chart of an algebraic space whose fibre over every field-valued
point of `Z` is finite locally free of rank `d`. Then `V ×_Z V ⟶ V` is finite locally free of rank
`d`.

## Main results

* `AlgebraicGeometry.Space.property_fiberToSpecResidueField_map_snd`: the fibres of the base change
  of a morphism to a chart are fibres of the morphism
* `AlgebraicGeometry.Space.isFiniteLocallyFreeOfRank_map_snd_self_of_forall_fieldValuedPoint`:
  `V ×_Z V ⟶ V` is finite locally free of rank `d`
* `AlgebraicGeometry.Space.isFiniteLocallyFreeOfRank_map_snd_fieldMorphism_of_degree_eq`: a fibre
  whose degree is at least `d` and not at least `d + 1` is finite locally free of rank `d`

## References

* [Stacks Project, Tag 03JI](https://stacks.math.columbia.edu/tag/03JI)
* [Stacks Project, Tag 086T](https://stacks.math.columbia.edu/tag/086T)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Fibres of the base change to a chart -/

/-- Let `f : W ⟶ X` and `V ⟶ X` be morphisms from schemes to an algebraic space, and let `P` be a
property of morphisms of schemes that respects isomorphisms. If the fibre of `f` over every
field-valued point of `X` has `P`, then so do the fibres of `W ×_X V ⟶ V`. -/
theorem property_fiberToSpecResidueField_map_snd (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {W V : BigFppfOver B S hS} (f : yoneda.obj W ⟶ X) (ψ : yoneda.obj V ⟶ X)
    (hP : ∀ p : FieldValuedPoint B S hS X,
      P ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd
          (yonedaEquiv.symm p.value))))
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    P (((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd
        ψ)).fiberToSpecResidueField v) := by
  have h : P ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX f).snd (fieldMorphism B S hS X _))) :=
    hP (FieldValuedPoint.map B S hS (yoneda.obj V) ψ (schemePointRepresentative B S hS V v))
  rw [fieldMorphism_map_yoneda B S hS X ψ] at h
  have h' := (property_map_snd_yoneda_map_comp_iff B S hS P _ ψ
    ((schemePointRepresentative B S hS V v).siteHom B S hS)).1 h
  rwa [toScheme_map_siteHom_schemePointRepresentative B S hS V v] at h'

/-! ### Constant fibre degree on a chart -/

/-- Let `V ⟶ Z` be a separated étale chart of an algebraic space whose fibre over every field-valued
point of `Z` is finite locally free of rank `d`. Then `V ×_Z V ⟶ V` is finite locally free of rank
`d`. -/
theorem isFiniteLocallyFreeOfRank_map_snd_self_of_forall_fieldValuedPoint
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    {V : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ Z)
    (hψ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hsep : IsSeparated B S hS ψ) (d : ℕ)
    (hrank : ∀ p : FieldValuedPoint B S hS Z,
      IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd
          (yonedaEquiv.symm p.value))) d) :
    IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd ψ)) d := by
  obtain ⟨hflat, hfp, hsepScheme, -⟩ :=
    baseChange_properties_of_etale_chart B S hS (f := ψ) ψ hZ hψ
      (isFlat_of_presheafEtale B S hS hψ)
      (isLocallyOfFinitePresentation_of_presheafEtale B S hS hψ) hsep
      (isLocallyQuasiFinite_of_presheafEtale B S hS hψ)
  let := hflat
  let := hfp
  let := hsepScheme
  exact rank_of_constant_fiber_rank _ d fun v =>
    property_fiberToSpecResidueField_map_snd B S hS
      (IsFiniteLocallyFreeOfRank.property.{u} d) hZ ψ ψ hrank v

/-- Let `V ⟶ Z` be a separated étale chart of an algebraic space whose fibre over every field-valued
point of `Z` is finite locally free of rank `d`. Then `V ×_Z V ⟶ V` is finite locally free. -/
theorem isFiniteLocallyFree_map_snd_self_of_forall_fieldValuedPoint
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    {V : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ Z)
    (hψ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hsep : IsSeparated B S hS ψ) (d : ℕ)
    (hrank : ∀ p : FieldValuedPoint B S hS Z,
      IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd
          (yonedaEquiv.symm p.value))) d) :
    IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd ψ)) :=
  have := isFiniteLocallyFreeOfRank_map_snd_self_of_forall_fieldValuedPoint B S hS hZ ψ hψ
    hsep d hrank
  IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ d

/-- Let `V ⟶ Z` be an étale chart of an algebraic space with `V` separated, whose fibre over every
field-valued point of `Z` is finite locally free of rank `d`. Then `V ×_Z V ⟶ V` is finite locally
free. -/
theorem isFiniteLocallyFree_map_snd_self_of_isSeparated_scheme
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    {V : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ Z)
    (hψ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hV : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj V)) (d : ℕ)
    (hrank : ∀ p : FieldValuedPoint B S hS Z,
      IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd
          (yonedaEquiv.symm p.value))) d) :
    IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd ψ)) :=
  isFiniteLocallyFree_map_snd_self_of_forall_fieldValuedPoint B S hS hZ ψ hψ
    (isSeparated_of_scheme_isSeparated B S hS hV ψ) d hrank

/-! ### The rank of a fibre of known degree -/

/-- A fibre of `V ⟶ Z` whose degree is at least `d` and not at least `d + 1` is finite locally free
of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_map_snd_fieldMorphism_of_degree_eq
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    {V : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ Z) (d : ℕ)
    (p : FieldValuedPoint B S hS Z)
    (hge : ¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
            (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.fst (yonedaEquiv.symm p.value) ψ) ∨
      ∃ r : ℕ, d ≤ r ∧
        (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
          (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.fst (yonedaEquiv.symm p.value) ψ))
    (hlt : ¬ (¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
            (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.fst (yonedaEquiv.symm p.value) ψ) ∨
      ∃ r : ℕ, d + 1 ≤ r ∧
        (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
          (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.fst (yonedaEquiv.symm p.value) ψ))) :
    IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ).snd
        (yonedaEquiv.symm p.value))) d := by
  obtain ⟨hfin, hno⟩ := not_or.1 hlt
  rcases hge with hnf | ⟨r, hdr, hr⟩
  · exact absurd (not_not.1 hfin) hnf
  obtain rfl : r = d := le_antisymm (not_lt.1 fun h => hno ⟨r, h, hr⟩) hdr
  exact (presheaf_pullback_fst_iff_property_snd B S hS
    (P := IsFiniteLocallyFreeOfRank.property.{u} r)
    (relativelyRepresentable_of_isAlgebraicSpace B S hS hZ ψ)
    (yonedaEquiv.symm p.value)).1 hr

end AlgebraicGeometry.Space

end
