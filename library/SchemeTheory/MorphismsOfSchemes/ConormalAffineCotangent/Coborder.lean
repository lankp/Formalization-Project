/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAffineCotangent/Coborder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Factorization

/-!
# Opens over which an immersion is closed

If an immersion `i : Z ⟶ X` is a closed immersion over an open `V`, then `V` is contained in
`i.coborderRange`. This holds for an affine `V` with `Z ×_X V ≅ Spec (Γ(X, V) ⧸ I)`.

## Main results

* `DCAG.Conormal.AffineCotangent.le_coborderRange_of_isClosedImmersion_restrict`: the statement for
  a closed immersion `i ∣_ V`.
* `DCAG.Conormal.AffineCotangent.le_coborderRange_of_isoSpecQuotient`: the statement for an affine
  `V`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Conormal.AffineCotangent

/-- The image of `i ∣_ V` in `X` is the part of the image of `i` in `V`. -/
theorem image_range_morphismRestrict {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens) :
    V.ι.base '' Set.range (i ∣_ V).base = Set.range i.base ∩ (V : Set X) := by
  rw [← Set.range_comp]
  have h : ⇑V.ι ∘ ⇑(i ∣_ V) = ⇑i ∘ ⇑(i ⁻¹ᵁ V).ι :=
    funext fun z ↦ congr($(morphismRestrict_ι i V) z)
  rw [h, Set.range_comp, Scheme.Opens.range_ι]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, hz⟩
  · rintro ⟨⟨z, rfl⟩, hx⟩
    exact ⟨z, hx, rfl⟩

/-- If `i ∣_ V` is a closed immersion, the closure of the image of `i` meets `V` only in the image
of `i`. -/
theorem closure_inter_subset_range {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    [IsClosedImmersion (i ∣_ V)] :
    closure (Set.range i.base) ∩ (V : Set X) ⊆ Set.range i.base := by
  have hcl : IsClosed (Set.range (i ∣_ V).base) :=
    (i ∣_ V).isClosedEmbedding.isClosed_range
  have hind : Topology.IsInducing V.ι.base := V.ι.isOpenEmbedding.isInducing
  rintro x ⟨hxc, hxV⟩
  -- `x` lies in the closure of `range i ∩ V`, because `V` is open.
  have hx1 : x ∈ closure (Set.range i.base ∩ (V : Set X)) := by
    refine Set.inter_comm _ _ ▸ ?_
    exact V.2.inter_closure ⟨hxV, hxc⟩
  rw [← image_range_morphismRestrict i V] at hx1
  -- Name `x` inside `V` and pull the membership back along the inducing `V.ι`.
  obtain ⟨a, rfl⟩ : x ∈ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hxV
  have ha : a ∈ closure (Set.range (i ∣_ V).base) := by
    rw [hind.closure_eq_preimage_closure_image]
    exact hx1
  rw [hcl.closure_eq] at ha
  exact (image_range_morphismRestrict i V ▸ Set.mem_image_of_mem _ ha).1

/-- If an immersion `i` is a closed immersion over `V`, then `V ≤ i.coborderRange`. -/
theorem le_coborderRange_of_isClosedImmersion_restrict {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (V : X.Opens) [IsClosedImmersion (i ∣_ V)] :
    V ≤ i.coborderRange :=
  subset_coborder_of_closure_inter_subset (closure_inter_subset_range i V)

/-- If `Z ×_X V` is `Spec (Γ(X, V) ⧸ I)` over an affine open `V`, then `i ∣_ V` is a closed
immersion. -/
theorem isClosedImmersion_morphismRestrict_of_isoSpecQuotient {Z X : Scheme.{u}} (i : Z ⟶ X)
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    IsClosedImmersion (i ∣_ V) := by
  have hq : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hcomp : IsClosedImmersion (pullback.snd i V.ι ≫ hV.isoSpec.hom) := by
    rw [he]; infer_instance
  have hsnd : IsClosedImmersion (pullback.snd i V.ι) :=
    (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion
      (pullback.snd i V.ι) hV.isoSpec.hom).mp hcomp
  rw [show i ∣_ V = (pullbackRestrictIsoRestrict i V).inv ≫ pullback.snd i V.ι from rfl]
  infer_instance

/-- If `Z ×_X V` is `Spec (Γ(X, V) ⧸ I)` over an affine open `V`, for an immersion `i : Z ⟶ X`, then
`V ≤ i.coborderRange`. -/
theorem le_coborderRange_of_isoSpecQuotient {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    V ≤ i.coborderRange :=
  have := isClosedImmersion_morphismRestrict_of_isoSpecQuotient i V hV I e he
  le_coborderRange_of_isClosedImmersion_restrict i V

end DCAG.Conormal.AffineCotangent
