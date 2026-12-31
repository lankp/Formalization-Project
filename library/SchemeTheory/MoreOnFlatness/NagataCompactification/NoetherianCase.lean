/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NagataCompactification/NoetherianCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.Compactification.TwoOpens
public import SchemeTheory.PropertiesOfSchemes.ChowNoetherian.DenseAffineCover

/-!
# Nagata compactification over a Noetherian base

## Main results

* `AlgebraicGeometry.hasCompactification_of_isNoetherian`: a separated morphism of finite type to a
  Noetherian scheme has a compactification.

## References

* [Stacks Project, Tag 0F40](https://stacks.math.columbia.edu/tag/0F40)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `V ≤ W` be opens of `X`.  If `V` has a compactification over `S`, then so has the inverse
image of `V` in `W`. -/
private theorem hasCompactification_restrict_of_le {X S : Scheme.{u}} (f : X ⟶ S) {V W : X.Opens}
    (hVW : V ≤ W) [QuasiCompact (Scheme.Opens.isoOfLE hVW).hom]
    (h : HasCompactification (V.ι ≫ f)) :
    HasCompactification ((W.ι ⁻¹ᵁ V).ι ≫ (W.ι ≫ f)) := by
  refine HasCompactification.of_eq ?_
    (HasCompactification.of_isOpenImmersion (Scheme.Opens.isoOfLE hVW).hom h)
  rw [← Category.assoc, Scheme.Opens.isoOfLE_hom_ι, Category.assoc]

/-- If two opens with dense intersection have a compactification, then so has their union. -/
private theorem hasCompactification_sup {X S : Scheme.{u}} (f : X ⟶ S) [IsNoetherian S]
    [IsNoetherian X] [LocallyOfFiniteType f] [IsSeparated f] {V W : X.Opens}
    (hd : Dense ((V ⊓ W : X.Opens) : Set X)) (hV : HasCompactification (V.ι ≫ f))
    (hW : HasCompactification (W.ι ≫ f)) : HasCompactification ((V ⊔ W).ι ≫ f) :=
  hasCompactification_of_two_opens ((V ⊔ W).ι ≫ f) ((V ⊔ W).ι ⁻¹ᵁ V) ((V ⊔ W).ι ⁻¹ᵁ W)
    (eq_top_iff.mpr fun x _ ↦ x.2) (hd.preimage (V ⊔ W).ι.isOpenEmbedding.isOpenMap)
    (hasCompactification_restrict_of_le f le_sup_left hV)
    (hasCompactification_restrict_of_le f le_sup_right hW)

/-- A separated morphism of finite type to a Noetherian scheme has a compactification.  See also
[SGA, 4½ Arcata 4.5.1]. -/
@[sga "4 XVII 3.2.2" "(ii)", sga "7 XIII 2.1.6"]
theorem hasCompactification_of_isNoetherian {X S : Scheme.{u}} (f : X ⟶ S) [IsNoetherian S]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] : HasCompactification f := by
  have := isNoetherian_of_locallyOfFiniteType f
  obtain ⟨F, U, hF, hFX, hUF, hU⟩ := exists_finite_dense_affine_open_cover (X := X)
  have h : F.sup id = ⊥ ∨ U ≤ F.sup id ∧ HasCompactification ((F.sup id).ι ≫ f) := by
    refine Finset.sup_induction (p := fun V ↦ V = ⊥ ∨ U ≤ V ∧ HasCompactification (V.ι ≫ f))
      (Or.inl rfl) ?_ fun V hV ↦ ?_
    · rintro V (rfl | ⟨hUV, hV⟩) W (rfl | ⟨hUW, hW⟩)
      · exact Or.inl (bot_sup_eq _)
      · exact Or.inr (by rw [bot_sup_eq]; exact ⟨hUW, hW⟩)
      · exact Or.inr (by rw [sup_bot_eq]; exact ⟨hUV, hV⟩)
      · exact Or.inr ⟨le_sup_of_le_left hUV,
          hasCompactification_sup f (hU.mono (le_inf hUV hUW)) hV hW⟩
    · have : IsAffine V.toScheme := hF V hV
      exact Or.inr ⟨hUF V hV, HasCompactification.of_isQuasiAffine (V.ι ≫ f)⟩
  have hX : F.sup id = ⊤ := eq_top_iff.mpr fun x _ ↦
    let ⟨V, hV, hx⟩ := hFX x
    Finset.le_sup (f := id) hV hx
  rw [hX] at h
  rcases h with h | ⟨-, h⟩
  · have : IsEmpty X := ⟨fun x ↦ (h ▸ TopologicalSpace.Opens.mem_top x : x ∈ (⊥ : X.Opens))⟩
    exact HasCompactification.of_isQuasiAffine f
  · refine HasCompactification.of_eq ?_ (HasCompactification.of_isOpenImmersion X.topIso.inv h)
    rw [← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]

end AlgebraicGeometry
