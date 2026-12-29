/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticDensity/Density.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.OpenSubspaceCharts

/-!
# Scheme-theoretic density of an open subspace of an algebraic space

The scheme-theoretic closure and scheme-theoretic density of an open subspace of an algebraic
space (Stacks 0834), the criterion by injectivity of the structure-sheaf map of the inclusion
(Stacks 0836), intersections of dense open subspaces (Stacks 0837), and the part of Stacks 0833
that holds for the bare equality of the scheme-theoretic closure with the chart. See
`StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.SchemeTheoreticDensity` for an overview.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Scheme-theoretic density of an open subspace -/

section Density

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0834, part (1).** The *scheme-theoretic closure* of a subspace `U` of an algebraic
space `X` over `S` is the scheme-theoretic image of Stacks 082X of its inclusion. -/
@[stacks 0834 "part (1): the scheme-theoretic closure of an open subspace"]
abbrev schemeTheoreticClosure (U : Subfunctor X) : Subfunctor X :=
  schemeTheoreticImageSubfunctor B S hS U.ι

/-- **Stacks 0834, part (2).** An open subspace `U` of an algebraic space `X` over `S` is
*scheme-theoretically dense in `X`* when, for every étale morphism `φ : V ⟶ X` of algebraic
spaces over `S`, the scheme-theoretic closure of `U ×_X V` in `V` is all of `V`.

This is the first of the equivalent conditions of Stacks 0833, and is in general strictly
stronger than the scheme-theoretic closure of `U` itself being all of `X`. -/
@[stacks 0834 "part (2): scheme-theoretic density of an open subspace",
  ega "IV 11.10.2" "single open subspace"]
def IsSchemeTheoreticallyDense (U : Subfunctor X) : Prop :=
  ∀ {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS V → ∀ φ : V ⟶ X,
    IsEtale B S hS φ → schemeTheoreticClosure B S hS (U.preimage φ) = ⊤

/-- If the scheme-theoretic image of the inverse image of `U` along a surjective étale
morphism `ψ` from a representable presheaf is all of the source, then the scheme-theoretic image
of `U` is all of `X`. -/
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

/-- Scheme-theoretic density of an open subspace may be tested on the étale scheme charts
alone: the scheme-theoretic closure of `U ×_X V` is all of `V` for every étale morphism
`V ⟶ X` of algebraic spaces as soon as it is so for every étale scheme chart of `X`.

Every étale morphism from an algebraic space admits a surjective étale scheme chart, whose
composite with it is again an étale scheme chart of `X`; the scheme-theoretic closure of the
inverse image in that chart is contained in the inverse image of the scheme-theoretic closure
downstairs, by Stacks 0CP2, so the latter has everything as inverse image and
`AlgebraicGeometry.Space.subfunctor_eq_top_of_isSurjective_isEtale_preimage` identifies it
with `⊤`. -/
lemma isSchemeTheoreticallyDense_iff_forall_chart (U : Subfunctor X) :
    IsSchemeTheoreticallyDense B S hS U ↔
      ∀ V : SmallEtale B S hS X,
        schemeTheoreticImageSubfunctor B S hS (U.preimage V.1.hom).ι = ⊤ := by
  constructor
  · intro h V
    exact h (isAlgebraicSpace_yoneda B S hS V.1.left) V.1.hom
      (isEtale_of_presheafEtale B S hS V.1.hom V.2)
  · intro h W hW φ hφ
    obtain ⟨V, ψ, hsurj, hetale⟩ := hW.exists_atlas
    have hcomp : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (ψ ≫ φ) := hφ V ψ hetale
    have hchart0 := h ⟨CostructuredArrow.mk (ψ ≫ φ), hcomp⟩
    refine schemeTheoreticImageSubfunctor_eq_top_of_preimage_eq_top B S hS hW _ V ψ hsurj hetale ?_
    rw [← Subfunctor.preimage_comp U ψ φ]
    exact hchart0

/-- **Scheme-theoretic density of an open subspace, read on the étale scheme charts.** An open
subspace `U ⊆ X` is scheme-theoretically dense in `X` exactly when, for every étale scheme
chart `V` of `X`, the structure-sheaf map of the morphism of schemes representing `U ×_X V` is
a monomorphism.

This is Stacks 0836 read chartwise: density may be tested on the charts alone by
`AlgebraicGeometry.Space.isSchemeTheoreticallyDense_iff_forall_chart`, where it says that the
morphism of schemes representing `U ×_X V` is scheme-theoretically dominant for every chart,
and over all the charts that is the same as its structure-sheaf map being a monomorphism. For
an open immersion of schemes the latter is scheme-theoretic density of its image, by Stacks
01RE, `AlgebraicGeometry.isSchemeTheoreticallyDense_opensRange_iff_mono`. -/
theorem isSchemeTheoreticallyDense_iff_forall_chart_mono_c (U : Subfunctor X)
    (hU : IsOpenImmersion B S hS U.ι) :
    IsSchemeTheoreticallyDense B S hS U ↔
      ∀ V : SmallEtale B S hS X,
        Mono ((BigFppfOver.toScheme B S hS).map (hU.rep.snd V.1.hom)).c := by
  rw [isSchemeTheoreticallyDense_iff_forall_chart,
    forall_mono_c_iff_forall_isSchemeTheoreticallyDominant B S hS hU]
  exact forall_congr' fun V =>
    schemeTheoreticImageSubfunctor_preimage_eq_top_iff B S hS hU V.1.hom

end Density

end Space

end AlgebraicGeometry

end
