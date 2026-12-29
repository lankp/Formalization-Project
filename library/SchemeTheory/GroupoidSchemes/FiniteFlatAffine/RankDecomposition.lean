/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/RankDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange

/-!
# The rank decomposition of a groupoid scheme with finite locally free source

If the source map of a groupoid scheme is finite locally free, its object scheme is the
disjoint union of invariant open subschemes on which the source map has constant rank. On the
restricted groupoid attached to the piece of rank `r`, both the source and the target map are
finite locally free of rank `r`, and the piece of rank zero is empty.

The pieces are those of the degree decomposition of the source map; what has to be proved is
that they are invariant. An arrow whose source lies in the piece of rank `r` and whose target
lies in the piece of rank `d` forces `r = d`, because both ranks are the rank of one and the
same morphism to the spectrum of the residue field of that arrow.

## Main results

* `AlgebraicGeometry.GroupoidScheme.restriction_arrows_iso_source_open`: the arrow scheme of
  the restriction to an invariant open is the fibre product of the source map with that open.
  This is how the restriction to an invariant affine open is seen to be an affine groupoid.

## Implementation notes

The family is indexed by all natural numbers, with the rank-zero member empty. Pairwise
disjointness together with the supremum being the whole object scheme expresses the disjoint
union; each member is then closed as well as open. The restricted groupoid is the canonical
restriction `AlgebraicGeometry.GroupoidScheme.restrict` along the open immersion of the piece.

The degree decomposition of
`DCAG.Morphisms.exists_isClopenDecomposition_isFiniteLocallyFreeOfRank` is stated for
`AlgebraicGeometry.Scheme.Hom.morphismRestrict`; it is transported here to the chosen fibre
product, which is the shape in which the arrow scheme of the restricted groupoid appears.

## References

* [Stacks Project, Tag 03BI](https://stacks.math.columbia.edu/tag/03BI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open TopologicalSpace
open scoped Function nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### Invariance of the rank strata -/

/-- For an invariant open `U`, the arrow scheme of the restricted groupoid is the fibre product
of the source map with `U`, compatibly with the source maps.

This is what makes the restriction of a groupoid to an invariant *affine* open an affine
groupoid: the source map of a finite locally free groupoid is an affine morphism, so the fibre
product is affine, and the isomorphism transports that to the restricted arrow scheme. -/
theorem restriction_arrows_iso_source_open {S : Scheme.{u}} (G : GroupoidScheme S)
    (U : G.objects.left.Opens) (hInv : IsInvariantOpen G U)
    (g : Over.mk (U.ι ≫ G.objects.hom) ⟶ G.objects) (hg : g.left = U.ι) :
    ∃ e : (restrictionArrows G g).left ≅ pullback G.source.left U.ι,
      e.hom ≫ pullback.snd G.source.left U.ι = (restrictionSource G g).left := by
  have hpre : G.source.left ⁻¹ᵁ U = G.target.left ⁻¹ᵁ U := by
    ext z
    refine ⟨hInv z, fun hz => ?_⟩
    have hs : G.source.left (G.inverse.left z) = G.target.left z := by
      have h : G.inverse.left ≫ G.source.left = G.target.left := by
        simpa only [Over.comp_left] using congrArg Over.Hom.left G.source_inverse
      exact congrArg (fun f : G.arrows.left ⟶ G.objects.left => f z) h
    have ht : G.target.left (G.inverse.left z) = G.source.left z := by
      have h : G.inverse.left ≫ G.target.left = G.source.left := by
        simpa only [Over.comp_left] using congrArg Over.Hom.left G.target_inverse
      exact congrArg (fun f : G.arrows.left ⟶ G.objects.left => f z) h
    have hsi : G.source.left (G.inverse.left z) ∈ U := by simpa [hs] using hz
    simpa [ht] using hInv (G.inverse.left z) hsi
  let tpre := pullback.snd g G.target
  let spre := pullback.fst G.source g
  let htp := (overFibreProduct_isPullback g G.target).isoPullback
  let hsp := (overFibreProduct_isPullback G.source g).isoPullback
  let canT := pullback.snd g.left G.target.left
  let canS := pullback.fst G.source.left g.left
  have : IsOpenImmersion g.left := by rw [hg]; infer_instance
  have : IsOpenImmersion canT := inferInstance
  have : IsOpenImmersion canS := inferInstance
  have hgRange : g.left.opensRange = U := by simp only [hg, Scheme.Opens.opensRange_ι]
  let arr := (restrictionArrowsToArrows G g).left
  have htp' : htp.hom ≫ canT = tpre.left :=
    (overFibreProduct_isPullback g G.target).isoPullback_hom_snd
  have hsp' : hsp.hom ≫ canS = spre.left :=
    (overFibreProduct_isPullback G.source g).isoPullback_hom_fst
  let hpa := (overFibreProduct_isPullback tpre spre).isoPullback
  let m := pullback.map tpre.left spre.left canT canS htp.hom hsp.hom (𝟙 G.arrows.left)
    (by simpa using htp'.symm) (by simpa using hsp'.symm)
  let ePB := hpa ≪≫ asIso m
  let canonicalArr := pullback.fst canT canS ≫ canT
  have hpaFst : hpa.hom ≫ pullback.fst tpre.left spre.left =
      (pullback.fst tpre spre).left :=
    (overFibreProduct_isPullback tpre spre).isoPullback_hom_fst
  have hmFst : m ≫ pullback.fst canT canS = pullback.fst tpre.left spre.left ≫ htp.hom := by
    dsimp only [m, pullback.map]
    simp only [pullback.lift_fst]
  have harrMid : ePB.hom ≫ canonicalArr = (pullback.fst tpre spre).left ≫ tpre.left := by
    calc
      ePB.hom ≫ canonicalArr = hpa.hom ≫ m ≫ pullback.fst canT canS ≫ canT := by
        simp [ePB, canonicalArr, Category.assoc]
      _ = hpa.hom ≫ (m ≫ pullback.fst canT canS) ≫ canT := by simp [Category.assoc]
      _ = hpa.hom ≫ (pullback.fst tpre.left spre.left ≫ htp.hom) ≫ canT := by rw [hmFst]
      _ = (hpa.hom ≫ pullback.fst tpre.left spre.left) ≫ htp.hom ≫ canT := by
        simp [Category.assoc]
      _ = (pullback.fst tpre spre).left ≫ tpre.left := by rw [hpaFst, htp']
  have harrEnd : (pullback.fst tpre spre).left ≫ tpre.left = arr := by
    change (pullback.fst tpre spre).left ≫ tpre.left =
      (pullback.fst tpre spre ≫ pullback.snd g G.target).left
    rw [Over.comp_left]
  have harrFac : ePB.hom ≫ canonicalArr = arr := harrMid.trans harrEnd
  have htrangeCan : Set.range canT = G.target.left ⁻¹ᵁ U := by
    change Set.range (pullback.snd g.left G.target.left) = G.target.left ⁻¹ᵁ U
    rw [IsOpenImmersion.range_pullbackSnd, hgRange]
  have hsrangeCan : Set.range canS = G.source.left ⁻¹ᵁ U := by
    change Set.range (pullback.fst G.source.left g.left) = G.source.left ⁻¹ᵁ U
    rw [IsOpenImmersion.range_pullbackFst]
    simp only [hgRange]
  have hrange : Set.range arr = Set.range (pullback.fst G.source.left U.ι) := by
    calc
      Set.range arr = Set.range canonicalArr := by
        rw [← harrFac]
        change Set.range (canonicalArr ∘ ePB.hom) = Set.range canonicalArr
        exact ePB.hom.surjective.range_comp canonicalArr
      _ = Set.range canT ∩ Set.range canS :=
        IsOpenImmersion.range_pullback_to_base_of_left canT canS
      _ = Set.range (pullback.fst G.source.left U.ι) := by
        rw [htrangeCan, hsrangeCan, ← hpre, Set.inter_self]
        simpa only [Scheme.Opens.opensRange_ι] using
          (IsOpenImmersion.range_pullbackFst U.ι G.source.left).symm
  have harrOpen : IsOpenImmersion arr := by
    have : IsOpenImmersion canonicalArr := inferInstance
    have : IsIso ePB.hom := inferInstance
    have h : IsOpenImmersion (ePB.hom ≫ canonicalArr) := inferInstance
    rwa [harrFac] at h
  let eFinal := IsOpenImmersion.isoOfRangeEq arr (pullback.fst G.source.left U.ι) hrange
  have hfinalFac : eFinal.hom ≫ pullback.fst G.source.left U.ι = arr := by
    simp [eFinal, IsOpenImmersion.isoOfRangeEq_hom_fac arr _ hrange]
  have hcomp₁ : eFinal.hom ≫ pullback.snd G.source.left U.ι ≫ U.ι = arr ≫ G.source.left := by
    rw [← hfinalFac, Category.assoc, pullback.condition]
  have hcomp₂ : (restrictionSource G g).left ≫ U.ι = arr ≫ G.source.left := by
    have hcond : restrictionSource G g ≫ g = restrictionArrowsToArrows G g ≫ G.source := by
      unfold restrictionSource restrictionArrowsToArrows restrictionArrows
      simp only [Category.assoc]
      rw [← pullback.condition, ← pullback.condition_assoc]
    simpa only [Over.comp_left, hg, arr] using congrArg Over.Hom.left hcond
  exact ⟨eFinal, (cancel_mono U.ι).1 (hcomp₁.trans hcomp₂.symm)⟩

end AlgebraicGeometry.GroupoidScheme

end

end
