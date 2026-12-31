/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorClosedImmersion.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of two files in one; names
of modules, texts, proofs.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.WeilRestriction
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ProperSupport
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Basic
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.IdealSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The locus where a Hilbert family lies in a closed subscheme

Let $Z$ be a Hilbert family in $X$ over $T$, and $C$ a closed subscheme of $X \times_S T$. The
schemes over $T$ over which $Z$ lies in $C$ are those that map into a certain closed subscheme of
$T$: the Weil restriction of $Z \cap C$ along $Z \to T$.

## Main results

* `DCAG.Hilbert.HilbertFamily.exists_isClosedImmersion_comp_eq_iff`: the closed subscheme of $T$.

## References

* [Stacks Project, Tag 0B97](https://stacks.math.columbia.edu/tag/0B97)
* [Stacks Project, Tag 07AI](https://stacks.math.columbia.edu/tag/07AI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Hilbert

/-- **The Weil restriction of a closed subscheme of a finite locally free scheme** [Stacks, Tag
07AI]: for `p : Z ⟶ B` finite locally free and `i : Z' ⟶ Z` a closed immersion there is a closed
subscheme of `B` through which `t : T ⟶ B` factors if and only if `Z ×_B T ⟶ Z` factors through `i`.
-/
@[sga "3 VIB 6.5.2" "(i), special case"]
private theorem exists_isClosedImmersion_hom_iff {B Z Z' : Scheme.{u}} (i : Z' ⟶ Z)
    [IsClosedImmersion i] (p : Z ⟶ B) (d : ℕ) [DCAG.Morphisms.IsFiniteLocallyFreeOfRank p d] :
    ∃ W : Over B, IsClosedImmersion W.hom ∧ ∀ T : Over B,
      Nonempty (T ⟶ W) ↔ ∃ l : pullback p T.hom ⟶ Z', l ≫ i = pullback.fst p T.hom := by
  obtain ⟨_, _, _⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mp
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ d)
  obtain ⟨W, hW, ⟨e⟩⟩ :=
    DCAG.Flatness.exists_closedImmersion_representableBy_weilRestrictionFunctor i p
      fun s D _ _ ↦ AlgebraicGeometry.isSchemeUniversallyPureRelative_of_isProper _ s D
  refine ⟨W, hW, fun T ↦ ?_⟩
  exact (Iff.intro (fun ⟨g⟩ ↦ (e.homEquiv g).down) fun h ↦ ⟨e.homEquiv.symm ⟨h⟩⟩).trans <|
    (DCAG.Flatness.WeilRestriction.isIso_closedSubschemeBaseChange_iff_isIso_pullbackSnd
      i p T).trans (isIso_pullback_snd_iff_exists_comp_eq i _)

/-- **The locus where a Hilbert family lies in a closed subscheme**: for a Hilbert family `Z` in `X`
over `T` and a closed immersion `c : C ⟶ X ×_S T` there is a closed subscheme of `T` through which
`g : T' ⟶ T` factors if and only if the base change of `Z` along `g` lies in the inverse image of
`C`. -/
theorem HilbertFamily.exists_isClosedImmersion_comp_eq_iff {S : Scheme.{u}} {X T : Over S} {d : ℕ}
    (Z : HilbertFamily X T d) {C : Scheme.{u}} (c : C ⟶ ((Over.pullback T.hom).obj X).left)
    [IsClosedImmersion c] :
    ∃ (W : Over S) (j : W ⟶ T), IsClosedImmersion j.left ∧ ∀ (T' : Over S) (g : T' ⟶ T),
      (∃ h : T' ⟶ W, h ≫ j = g) ↔
        c.ker.comap (familyBaseChangeMap X g) ≤ (baseChange X g Z).ideal := by
  have := Z.isFiniteLocallyFreeOfRank
  obtain ⟨W, hW, h⟩ := exists_isClosedImmersion_hom_iff (pullback.snd c Z.ideal.subschemeι)
    (Z.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom) d
  refine ⟨Over.mk (W.hom ≫ T.hom), Over.homMk W.hom rfl, hW, fun T' g ↦ ?_⟩
  have h₁ : (∃ h : T' ⟶ Over.mk (W.hom ≫ T.hom), h ≫ Over.homMk W.hom rfl = g) ↔
      Nonempty (Over.mk g.left ⟶ W) :=
    ⟨fun ⟨h, hh⟩ ↦ ⟨Over.homMk h.left (congrArg CommaMorphism.left hh)⟩, fun ⟨h⟩ ↦
      ⟨Over.homMk h.left (by simp [reassoc_of% Over.w h]), Over.OverMorphism.ext (Over.w h)⟩⟩
  have sq := isPullback_familyBaseChangeMap_subschemeι X g Z.ideal
  rw [h₁, h, ← Scheme.IdealSheafData.le_map_iff_comap_le]
  change _ ↔ c.ker ≤ ((baseChange X g Z).ideal.subschemeι ≫ familyBaseChangeMap X g).ker
  rw [← IsClosedImmersion.exists_comp_eq_iff_ker_le]
  have hι := Scheme.IdealSheafData.comapIso_hom_snd_subschemeι (familyBaseChangeMap X g) Z.ideal
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨sq.isoPullback.hom ≫ l ≫ pullback.fst _ _, ?_⟩, fun ⟨l, hl⟩ ↦
    ⟨pullback.lift (sq.isoPullback.inv ≫ l) (pullback.fst _ _) ?_, pullback.lift_snd _ _ _⟩⟩
  · have h := (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.ideal.subschemeι) hl)))
    exact (Category.assoc _ _ _).trans ((congrArg (sq.isoPullback.hom ≫ ·) h).trans
      ((sq.isoPullback_hom_fst_assoc _).trans hι))
  · refine (Category.assoc _ _ _).trans ((congrArg (sq.isoPullback.inv ≫ ·) hl).trans ?_)
    refine (Iso.inv_comp_eq sq.isoPullback).2 ?_
    exact ((sq.isoPullback_hom_fst_assoc _).trans hι).symm

end DCAG.Hilbert

end
