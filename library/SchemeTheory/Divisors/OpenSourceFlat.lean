/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/OpenSourceFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorsionFree
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.OpenRestriction
public import SchemeTheory.Divisors.Quasicoherent
public import SchemeTheory.Divisors.Transform.Flat
public import SchemeTheory.MoreOnFlatness.BaseChangeTransition
public import SchemeTheory.MoreOnFlatness.Flattening.FreeRankLocusPullback
public import SchemeTheory.MoreOnMorphisms.FiberRank.FlatFibreFiniteFree

/-!
# The strict transform of a module near a point where it is free

Let `f : X ⟶ S` be a flat morphism of schemes and `F` a quasi-coherent module on `X`. If `F` is free
of rank `r` near a point of `X`, then the strict transform of `F` along a blowup of `S` is free of
rank `r` near the points above it, since it is the pullback of `F` there.

## Main results

* `AlgebraicGeometry.freeAtPointOfRank_strictTransformSheaf`

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080F](https://stacks.math.columbia.edu/tag/080F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (I : S.IdealSheafData) (W : X.Opens)

/-- The open immersion of the base change of an open `W` of `X` in the base change of `X`. -/
private abbrev openBaseChange :
    DCAG.StrictTransform.baseChange (W.ι ≫ f) (blowUpToBase I) ⟶
      DCAG.StrictTransform.baseChange f (blowUpToBase I) :=
  pullback.map (W.ι ≫ f) (blowUpToBase I) f (blowUpToBase I) W.ι (𝟙 (blowUp I)) (𝟙 S)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)

private lemma openBaseChange_fst :
    openBaseChange f I W ≫ pullback.fst f (blowUpToBase I) =
      pullback.fst (W.ι ≫ f) (blowUpToBase I) ≫ W.ι :=
  pullback.lift_fst _ _ _

private lemma openBaseChange_snd :
    openBaseChange f I W ≫ pullback.snd f (blowUpToBase I) =
      pullback.snd (W.ι ≫ f) (blowUpToBase I) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private instance isOpenImmersion_openBaseChange : IsOpenImmersion (openBaseChange f I W) :=
  Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _

/-- The base change of `W` contains the points over `W`. -/
private lemma exists_openBaseChange_eq
    (z : DCAG.StrictTransform.baseChange f (blowUpToBase I))
    (hz : (pullback.fst f (blowUpToBase I)).base z ∈ W) :
    ∃ z₀, (openBaseChange f I W).base z₀ = z := by
  let V : (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens :=
    pullback.fst f (blowUpToBase I) ⁻¹ᵁ W
  have hrange : Set.range (V.ι ≫ pullback.fst f (blowUpToBase I)).base ⊆ Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    exact v.2
  let m : V.toScheme ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι (V.ι ≫ pullback.fst f (blowUpToBase I)) hrange
  have hm : m ≫ W.ι = V.ι ≫ pullback.fst f (blowUpToBase I) :=
    IsOpenImmersion.lift_fac _ _ hrange
  let k : V.toScheme ⟶ DCAG.StrictTransform.baseChange (W.ι ≫ f) (blowUpToBase I) :=
    pullback.lift m (V.ι ≫ pullback.snd f (blowUpToBase I))
      (by rw [← Category.assoc, hm, Category.assoc, Category.assoc, pullback.condition])
  have hk : k ≫ openBaseChange f I W = V.ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, openBaseChange_fst, ← Category.assoc, pullback.lift_fst, hm]
    · rw [Category.assoc, openBaseChange_snd, pullback.lift_snd]
  exact ⟨k.base ⟨z, hz⟩, congrArg (fun q : V.toScheme ⟶ _ ↦ q.base ⟨z, hz⟩) hk⟩

/-- If `F` is finite locally free on `W`, then its strict transform and its pullback agree on the
base change of `W`. -/
private lemma nonempty_pullback_openBaseChange_iso [Flat f] (F : X.Modules) [F.IsQuasicoherent]
    (hF : SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback W.ι).obj F)) :
    Nonempty ((Scheme.Modules.pullback (openBaseChange f I W)).obj
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) ≅
      (Scheme.Modules.pullback (openBaseChange f I W)).obj
        ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F)) := by
  let G := (Scheme.Modules.pullback W.ι).obj F
  have hπ := isIso_strictTransformSheaf_quotient_of_flat_at_exceptional (W.ι ≫ f) I G
    fun x _ ↦ VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree (W.ι ≫ f) G x
  have hZ : DCAG.StrictTransform.exceptionalPreimage (W.ι ≫ f) (blowUpToBase I)
        (exceptionalIdeal I) =
      (openBaseChange f I W).base ⁻¹' DCAG.StrictTransform.exceptionalPreimage f
        (blowUpToBase I) (exceptionalIdeal I) :=
    congrArg (fun k : DCAG.StrictTransform.baseChange (W.ι ≫ f) (blowUpToBase I) ⟶ blowUp I ↦
      k.base ⁻¹' ((exceptionalIdeal I).support : Set (blowUp I))) (openBaseChange_snd f I W).symm
  let eF : (Scheme.Modules.pullback (pullback.fst (W.ι ≫ f) (blowUpToBase I))).obj G ≅
      (Scheme.Modules.pullback (openBaseChange f I W)).obj
        ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F) :=
    (Scheme.Modules.pullbackComp _ _).app F ≪≫
      (Scheme.Modules.pullbackCongr (openBaseChange_fst f I W).symm).app F ≪≫
      ((Scheme.Modules.pullbackComp _ _).app F).symm
  exact ⟨(DCAG.StrictTransform.sheafRestrictIso f (blowUpToBase I) (exceptionalIdeal I)
      (W.ι ≫ f) (blowUpToBase I) (exceptionalIdeal I) (openBaseChange f I W) hZ F G eF).symm ≪≫
    (asIso (DCAG.StrictTransform.π (W.ι ≫ f) (blowUpToBase I) (exceptionalIdeal I) G)).symm ≪≫
    eF⟩

/-- Let `f : X ⟶ S` be flat and `F` a quasi-coherent module that is free of rank `r` near the image
in `X` of a point `z` of the base change to the blowup of `S`. Then the strict transform of `F` is
free of rank `r` near `z`. -/
theorem freeAtPointOfRank_strictTransformSheaf {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (I : S.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent]
    (z : DCAG.StrictTransform.baseChange f (blowUpToBase I)) (r : ℕ)
    (hz : FreeAtPointOfRank F ((pullback.fst f (blowUpToBase I)).base z) r) :
    FreeAtPointOfRank
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) z r := by
  have hpull := freeAtPointOfRank_pullback (pullback.fst f (blowUpToBase I)) F z r hz
  obtain ⟨W, hzW, hdata⟩ := hz
  have hrank : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback W.ι).obj F) r :=
    { exists_isFiniteLocallyFreeOfRankData := hdata.exists_isFiniteLocallyFreeOfRankData }
  obtain ⟨e⟩ := nonempty_pullback_openBaseChange_iso f I W F
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ r)
  obtain ⟨z₀, rfl⟩ := exists_openBaseChange_eq f I W z hzW
  exact freeAtPointOfRank_of_isOpenImmersion _ _ z₀ r
    (freeAtPointOfRank_of_moduleIso e.symm (freeAtPointOfRank_pullback _ _ _ r hpull))

end AlgebraicGeometry

end
