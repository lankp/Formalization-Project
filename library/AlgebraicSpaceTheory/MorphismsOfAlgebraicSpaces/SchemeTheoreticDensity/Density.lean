/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticDensity/Density.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.OpenSubspaceCharts

/-!
# Scheme-theoretic density of an open subspace of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.schemeTheoreticClosure`: the scheme-theoretic closure of a subspace.
* `AlgebraicGeometry.Space.IsSchemeTheoreticallyDense`: scheme-theoretic density of a subspace.

## Main results

* `AlgebraicGeometry.Space.isSchemeTheoreticallyDense_iff_forall_chart`: density is tested on the
  étale charts.
* `AlgebraicGeometry.Space.isSchemeTheoreticallyDense_iff_forall_chart_mono_c`: an open subspace is
  dense if and only if the structure sheaf maps of its inverse images in the étale charts are
  monomorphisms.
* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_comp_of_epi`: the scheme-theoretic image
  does not change under composition with an epimorphism.

## References

* [Stacks Project, Tag 0834](https://stacks.math.columbia.edu/tag/0834)
* [Stacks Project, Tag 0836](https://stacks.math.columbia.edu/tag/0836)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The scheme-theoretic image of a morphism does not change under composition with an epimorphism
to its source. -/
theorem schemeTheoreticImageSubfunctor_comp_of_epi {W X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : W ⟶ X) [Epi e] (f : X ⟶ Y) :
    schemeTheoreticImageSubfunctor B S hS (e ≫ f) = schemeTheoreticImageSubfunctor B S hS f := by
  rw [schemeTheoreticImageSubfunctor, schemeTheoreticImageSubfunctor, Subfunctor.range_comp,
    Subfunctor.range_eq_top, Subfunctor.image_top]

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The scheme-theoretic closure of a subspace is the scheme-theoretic image of its inclusion. -/
@[stacks 0834 "part (1): the scheme-theoretic closure of an open subspace"]
abbrev schemeTheoreticClosure (U : Subfunctor X) : Subfunctor X :=
  schemeTheoreticImageSubfunctor B S hS U.ι

/-- A subspace `U` of an algebraic space `X` is scheme-theoretically dense if, for every étale
morphism `V ⟶ X` of algebraic spaces, the scheme-theoretic closure of $U \times_X V$ is `V`. -/
@[stacks 0834 "part (2): scheme-theoretic density of an open subspace",
  ega "IV 11.10.2" "single open subspace"]
def IsSchemeTheoreticallyDense (U : Subfunctor X) : Prop :=
  ∀ {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS V → ∀ φ : V ⟶ X,
    IsEtale B S hS φ → schemeTheoreticClosure B S hS (U.preimage φ) = ⊤

/-- The scheme-theoretic closure of `U` is `X` if this holds for the inverse image of `U` in a
surjective étale chart of `X`. -/
private lemma schemeTheoreticImageSubfunctor_eq_top_of_preimage_eq_top
    (hX : IsAlgebraicSpace B S hS X) (U : Subfunctor X) (V : BigFppfOver B S hS)
    (ψ : yoneda.obj V ⟶ X)
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hetale : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hclosure : schemeTheoreticImageSubfunctor B S hS (U.preimage ψ).ι = ⊤) :
    schemeTheoreticImageSubfunctor B S hS U.ι = ⊤ := by
  have hsq : (U.preimage ψ).ι ≫ ψ = U.fromPreimage ψ ≫ U.ι :=
    (Subfunctor.isPullback_preimage ψ U).w.symm
  have hle := schemeTheoreticImageSubfunctor_le_preimage B S hS
    (isAlgebraicSpace_yoneda B S hS V) hX hsq
  rw [hclosure] at hle
  exact subfunctor_eq_top_of_isSurjective_isEtale_preimage B S hS hX _
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS U.ι hX).1.isSheaf V ψ hsurj
    hetale (le_antisymm le_top hle)

/-- A subspace is scheme-theoretically dense if and only if the scheme-theoretic closure of its
inverse image in every étale chart by a scheme is the chart. -/
lemma isSchemeTheoreticallyDense_iff_forall_chart (U : Subfunctor X) :
    IsSchemeTheoreticallyDense B S hS U ↔
      ∀ V : SmallEtale B S hS X,
        schemeTheoreticImageSubfunctor B S hS (U.preimage V.1.hom).ι = ⊤ := by
  constructor
  · intro h V
    exact h (isAlgebraicSpace_yoneda B S hS V.1.left) V.1.hom
      (isEtale_of_presheaf_etale B S hS V.2)
  · intro h W hW φ hφ
    obtain ⟨V, ψ, hsurj, hetale⟩ := hW.exists_atlas
    have hcomp : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (ψ ≫ φ) := hφ V ψ hetale
    have hchart0 := h ⟨CostructuredArrow.mk (ψ ≫ φ), hcomp⟩
    refine schemeTheoreticImageSubfunctor_eq_top_of_preimage_eq_top B S hS hW _ V ψ hsurj hetale ?_
    rw [← Subfunctor.preimage_comp U ψ φ]
    exact hchart0

/-- An open subspace is scheme-theoretically dense if and only if, for every étale chart, the
structure sheaf map of the open immersion that is its inverse image is a monomorphism [Stacks
Project, Tag 0836]. -/
@[stacks 0836 "on étale charts"]
theorem isSchemeTheoreticallyDense_iff_forall_chart_mono_c (U : Subfunctor X)
    (hU : IsOpenImmersion B S hS U.ι) :
    IsSchemeTheoreticallyDense B S hS U ↔
      ∀ V : SmallEtale B S hS X,
        Mono ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).c := by
  rw [isSchemeTheoreticallyDense_iff_forall_chart,
    forall_mono_c_iff_forall_isSchemeTheoreticallyDominant B S hS hU]
  exact forall_congr' fun V ↦
    schemeTheoreticImageSubfunctor_preimage_eq_top_iff B S hS hU V.1.hom

end AlgebraicGeometry.Space

end
