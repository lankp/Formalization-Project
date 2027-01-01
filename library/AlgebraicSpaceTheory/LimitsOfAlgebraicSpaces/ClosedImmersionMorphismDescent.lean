/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/ClosedImmersionMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the charts are in
`MorphismDescentTargetChart`.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Monomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.MorphismDescentTargetChart
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties

/-!
# Descent of closed immersions in a limit of algebraic spaces

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms, and
`f₀ : X₀ ⟶ Y₀` a morphism of quasi-compact and quasi-separated algebraic spaces over a stage `B₀`.
If `f₀` is locally of finite type and its base change to `B` is a closed immersion, so is its base
change to some `B_i`.

## Main results

* `exists_isClosedImmersion_mapAt_of_siteContainsBaseChangeLimits`, in the namespace
  `AlgebraicGeometry.Space.MorphismDescentSituation`

## References

* [Stacks Project, Tag 0850](https://stacks.math.columbia.edu/tag/0850)
* [Stacks Project, Tag 01ZP](https://stacks.math.columbia.edu/tag/01ZP)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace MorphismDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  {D : MorphismDescentSituation B S hS I}

/-- Let `w : W ⟶ V_k` be a morphism of finite type from a quasi-compact and quasi-separated scheme.
If its base change to `V = lim V_i` is a closed immersion, so is its base change to some `V_i`. -/
private theorem TargetChart.exists_isClosedImmersion_map_snd (T : TargetChart D)
    {k : Over (op D.initial)} {W : BigFppfOver B S hS} (w : W ⟶ T.system.siteDiagram.obj k)
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map w)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj W)]
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj W)]
    (h : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map
      (pullback.snd w (T.bridge.cone.π.app k)))) :
    ∃ (j : Over (op D.initial)) (g : j ⟶ k), _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (pullback.snd w (T.system.siteDiagram.map g))) := by
  let P : MorphismProperty Scheme.{u} := @_root_.AlgebraicGeometry.IsClosedImmersion
  have : Nonempty I := ⟨D.initial⟩
  have {a b : Over (op D.initial)} (g : a ⟶ b) := T.system.isAffineHom_map g
  have : IsAffine (T.system.schemeDiagram.obj k) := T.system.isAffine_obj k
  let f : Over.mk ((BigFppfOver.toScheme B S hS).map w) ⟶
      Over.mk (𝟙 (T.system.schemeDiagram.obj k)) :=
    Over.homMk ((BigFppfOver.toScheme B S hS).map w)
  have : CompactSpace (Over.mk ((BigFppfOver.toScheme B S hS).map w)).left := ‹_›
  have : QuasiSeparatedSpace (Over.mk ((BigFppfOver.toScheme B S hS).map w)).left := ‹_›
  have : CompactSpace (Over.mk (𝟙 (T.system.schemeDiagram.obj k))).left :=
    inferInstanceAs (CompactSpace (T.system.schemeDiagram.obj k))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (T.system.schemeDiagram.obj k))).left :=
    inferInstanceAs (QuasiSeparatedSpace (T.system.schemeDiagram.obj k))
  have : LocallyOfFiniteType f.left := ‹_›
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((Over.pullback
      (((BigFppfOver.toScheme B S hS).mapCone T.bridge.cone).π.app k)).map f).left :=
    (prop_overPullback_map_toScheme_iff P w _).2 h
  obtain ⟨j, g, hg⟩ := exists_isClosedImmersion_baseChange_of_isLimit T.system.schemeDiagram _
    T.bridge.schemeIsLimit k _ _ f
  exact ⟨j, g, (prop_overPullback_map_toScheme_iff P w _).1 hg⟩

/-- If `f₀` is locally of finite type and `f_k` is a monomorphism, the base change of `f_k` to `V_k`
is a morphism `w : W ⟶ V_k` of schemes. -/
private theorem TargetChart.exists_isPullback_yoneda (T : TargetChart D)
    (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) (k : Over (op D.initial))
    (hmono : Mono (D.mapAt k.left.unop (leOfHom k.hom.unop))) :
    ∃ (W : BigFppfOver B S hS) (w : W ⟶ T.system.siteDiagram.obj k)
      (a : yoneda.obj W ⟶ D.source₀),
      Mono (yoneda.map w) ∧ IsPullback a (yoneda.map w) D.map₀ (T.toTarget k) := by
  obtain ⟨c, a, -, -, hc⟩ := T.exists_isPullback_mapAt k
  obtain ⟨hsep, hqf⟩ := isSeparated_isLocallyQuasiFinite_of_isLocallyOfFiniteType_mono B S hS _
    ⟨D.isLocallyOfFiniteType_mapAt hf₀ _ (leOfHom k.hom.unop), hmono⟩
  have hrep := relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS _
    (D.sourceAt_isAlgebraicSpace _ _) (D.targetAt_isAlgebraicSpace _ _) hqf hsep
  exact ⟨_, _, (hrep.isPullback c).isoPullback.hom ≫ a,
    (hrep.isPullback c).mono_snd_of_mono hmono, hc.of_iso (hrep.isPullback c).isoPullback.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)⟩

/-- Let `w : W ⟶ V_k` be the base change of `f₀`.  A base change of `f₀` along `Z ⟶ V_k ⟶ Y₀` is a
closed immersion if and only if the base change of `w` along `h : Z ⟶ V_k` is one. -/
private theorem TargetChart.isClosedImmersion_iff {T : TargetChart D} {k : Over (op D.initial)}
    {W Z : BigFppfOver B S hS} {w : W ⟶ T.system.siteDiagram.obj k}
    {a : yoneda.obj W ⟶ D.source₀} (hw : IsPullback a (yoneda.map w) D.map₀ (T.toTarget k))
    (h : Z ⟶ T.system.siteDiagram.obj k) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {q : X ⟶ yoneda.obj Z} {b : X ⟶ D.source₀}
    (hb : IsPullback b q D.map₀ (yoneda.map h ≫ T.toTarget k)) :
    IsClosedImmersion B S hS q ↔ _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (pullback.snd w h)) :=
  (prop_snd_iff_of_isPullback _ hb
    (((IsPullback.of_hasPullback w h).map yoneda).paste_horiz hw)).trans
      (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _)

/-- Let `f₀` be locally of finite type and let the limits of the affine charts of the `B_i` lie in
the site.  If the base change of `f₀` to `B = lim B_i` is a closed immersion, so is its base change
to some `B_i`. -/
@[stacks 0850 "under the site convention", sga "3 VIB 10.1" "partial"]
theorem exists_isClosedImmersion_mapAt_of_siteContainsBaseChangeLimits
    (D : MorphismDescentSituation B S hS I)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    (hf : IsClosedImmersion B S hS D.mapLimit) (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) :
    ∃ (i : I) (hi : D.initial ≤ i), IsClosedImmersion B S hS (D.mapAt i hi) := by
  obtain ⟨T⟩ := D.nonempty_targetChart hconv
  obtain ⟨i, hi, hmono⟩ := D.exists_mono_mapAt_of_siteContainsBaseChangeLimits hconv
    (mono_of_isClosedImmersion B S hS _ hf) hf₀
  let k : Over (op D.initial) := Over.mk (homOfLE hi).op
  obtain ⟨W, w, a, hmw, hw⟩ := T.exists_isPullback_yoneda hf₀ k hmono
  have hV : IsAffine ((BigFppfOver.toScheme B S hS).obj (T.system.siteDiagram.obj k)) :=
    T.system.isAffine_obj k
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map w) :=
    (isLocallyOfFiniteType_yoneda_map_iff B S hS w).1 <| IsLocallyOfFiniteType.of_isPullback B S hS
      hw.flip D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace hf₀
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj W) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS <| isQuasiCompactSpace_of_iso B S hS
      hw.isoPullback.symm <| isQuasiCompactSpace_pullback B S hS _ (T.toTarget k)
        D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace D.source₀_quasiCompact
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hV) D.target₀_quasiSeparated
  have : Mono w := yoneda.mono_of_mono_map hmw
  have : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj W) :=
    quasiSeparatedSpace_of_quasiSeparated ((BigFppfOver.toScheme B S hS).map w)
  obtain ⟨c, b, hb⟩ := T.exists_isPullback_mapLimit k
  have hc := (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (IsPullback.of_hasPullback D.mapLimit c) hf
  obtain ⟨j, g, hg⟩ := T.exists_isClosedImmersion_map_snd w
    ((TargetChart.isClosedImmersion_iff hw _ hb).1 hc)
  obtain ⟨c, b, hs, he, hb⟩ := T.exists_isPullback_mapAt j
  rw [← T.map_comp_toTarget g] at hb
  exact ⟨j.left.unop, leOfHom j.hom.unop,
    (isAlgebraicSpace_and_isClosedImmersion_of_surjectiveEtaleChart
      (D.sourceAt_isAlgebraicSpace _ _).isSheaf (D.targetAt_isAlgebraicSpace _ _) hs he
        ((TargetChart.isClosedImmersion_iff hw _ hb).2 hg)).2⟩

end MorphismDescentSituation

end AlgebraicGeometry.Space
