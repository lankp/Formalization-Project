/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/ProperMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.MorphismDescentTargetChart
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDiagonalDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperYoneda
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.PhCoveringSeparatedFiniteType
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Descent of proper morphisms in a limit of algebraic spaces

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms, and
`f₀ : X₀ ⟶ Y₀` a morphism of quasi-compact and quasi-separated algebraic spaces over a stage `B₀`.
If `f₀` is locally of finite type and its base change to `B` is proper, so is its base change to
some `B_i`.

## Main results

* `exists_isProper_mapAt_of_siteContainsBaseChangeLimits`, in the namespace
  `AlgebraicGeometry.Space.MorphismDescentSituation`

## References

* [Stacks Project, Tag 08K1](https://stacks.math.columbia.edu/tag/08K1)
* [Stacks Project, Tag 081F](https://stacks.math.columbia.edu/tag/081F)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `p : W ⟶ Y` be the composite of `ρ : W ⟶ X` and a base change `q : X ⟶ Y` of `f₀` along
`t : Y ⟶ Y₀`.  Then the base change of `p` along `h : Z ⟶ Y` is the composite of a base change of
`ρ` and the base change of `f₀` along `h ≫ t`. -/
private theorem exists_isPullback_comp {C : Type*} [Category* C]
    {W X Y Z X₀ Y₀ X' W' : C} {f₀ : X₀ ⟶ Y₀} {t : Y ⟶ Y₀} {a : X ⟶ X₀} {q : X ⟶ Y}
    (hq : IsPullback a q f₀ t) (ρ : W ⟶ X) {h : Z ⟶ Y} {a' : X' ⟶ X₀} {q' : X' ⟶ Z}
    (hq' : IsPullback a' q' f₀ (h ≫ t)) {b : W' ⟶ W} {r : W' ⟶ Z}
    (hr : IsPullback b r (ρ ≫ q) h) :
    ∃ (ρ' : W' ⟶ X') (c : X' ⟶ X), IsPullback b ρ' ρ c ∧ ρ' ≫ q' = r := by
  obtain ⟨c, hc⟩ : ∃ c, IsPullback c q' q h := ⟨_, IsPullback.of_right' hq' hq⟩
  exact ⟨_, c, IsPullback.of_bot' hr hc, hc.lift_snd _ _ _⟩

/-- A base change of a proper morphism of algebraic spaces is proper. -/
private theorem isProper_of_isPullback {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback a b f g) (hf : IsProper B S hS f) :
    IsProper B S hS b :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback
    (IsPullback.of_map_of_faithful (F := ObjectProperty.ι (IsAlgebraicSpace B S hS))
      (W := ⟨W, hW⟩) (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩)
      (f := ObjectProperty.homMk a) (g := ObjectProperty.homMk b)
      (h := ObjectProperty.homMk f) (i := ObjectProperty.homMk g) sq) hf

namespace MorphismDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- Let `w : W ⟶ V_k` be a separated morphism of finite type.  If its base change to `V = lim V_i`
is proper, so is its base change to some `V_i`. -/
private theorem TargetChart.exists_isProper_yoneda_map_snd
    {D : MorphismDescentSituation B S hS I} (T : TargetChart D) {k : Over (op D.initial)}
    {W : BigFppfOver B S hS}
    (w : W ⟶ T.system.siteDiagram.obj k) (hsep : IsSeparated B S hS (yoneda.map w))
    (hft : IsFiniteType B S hS (yoneda.map w))
    (h : IsProper B S hS (yoneda.map (pullback.snd w (T.bridge.cone.π.app k)))) :
    ∃ (j : Over (op D.initial)) (g : j ⟶ k),
      IsProper B S hS (yoneda.map (pullback.snd w (T.system.siteDiagram.map g))) := by
  let P : MorphismProperty Scheme.{u} := @_root_.AlgebraicGeometry.IsProper
  have : Nonempty I := ⟨D.initial⟩
  have {a b : Over (op D.initial)} (g : a ⟶ b) := T.system.isAffineHom_map g
  have : IsAffine (T.system.schemeDiagram.obj k) := T.system.isAffine_obj k
  let f : Over.mk ((BigFppfOver.toScheme B S hS).map w) ⟶
      Over.mk (𝟙 (T.system.schemeDiagram.obj k)) :=
    Over.homMk ((BigFppfOver.toScheme B S hS).map w)
  have : LocallyOfFiniteType f.left := (isLocallyOfFiniteType_yoneda_map_iff B S hS w).1 hft.1
  have : _root_.AlgebraicGeometry.IsSeparated f.left :=
    (isSeparated_yoneda_map_iff B S hS w).1 hsep
  have : CompactSpace (Over.mk ((BigFppfOver.toScheme B S hS).map w)).left :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS <|
      isQuasiCompactSpace_source_of_isQuasiCompact B S hS (isAlgebraicSpace_yoneda B S hS _)
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (T.system.isAffine_obj k)) hft.2
  have : CompactSpace (Over.mk (𝟙 (T.system.schemeDiagram.obj k))).left :=
    inferInstanceAs (CompactSpace (T.system.schemeDiagram.obj k))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (T.system.schemeDiagram.obj k))).left :=
    inferInstanceAs (QuasiSeparatedSpace (T.system.schemeDiagram.obj k))
  have : QuasiSeparatedSpace (Over.mk ((BigFppfOver.toScheme B S hS).map w)).left :=
    quasiSeparatedSpace_of_quasiSeparated f.left
  have : _root_.AlgebraicGeometry.IsProper ((Over.pullback
      (((BigFppfOver.toScheme B S hS).mapCone T.bridge.cone).π.app k)).map f).left :=
    (prop_overPullback_map_toScheme_iff P w _).2 ((isProper_yoneda_map_iff B S hS _).1 h)
  obtain ⟨j, g, hg⟩ := exists_isProper_baseChange_of_isLimit T.system.schemeDiagram _ k
    T.bridge.schemeIsLimit _ _ f
  exact ⟨j, g, (isProper_yoneda_map_iff B S hS _).2
    ((prop_overPullback_map_toScheme_iff P w _).1 hg)⟩

/-- Let `f₀` be locally of finite type and `f_k` separated.  There is a separated morphism of finite
type `w : W ⟶ V_k` from a scheme such that for every `h : Z ⟶ V_k` the base change of `w` along `h`
is the composite of a proper surjective morphism and the base change of `f₀` along
`Z ⟶ V_k ⟶ Y₀`. -/
private theorem TargetChart.exists_proper_cover {D : MorphismDescentSituation B S hS I}
    (T : TargetChart D) (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) (k : Over (op D.initial))
    (hsep : IsSeparated B S hS (D.mapAt k.left.unop (leOfHom k.hom.unop))) :
    ∃ (W : BigFppfOver B S hS) (w : W ⟶ T.system.siteDiagram.obj k),
      IsSeparated B S hS (yoneda.map w) ∧ IsFiniteType B S hS (yoneda.map w) ∧
      ∀ {Z : BigFppfOver B S hS} (h : Z ⟶ T.system.siteDiagram.obj k)
        {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (_ : IsAlgebraicSpace B S hS X) {a : X ⟶ D.source₀}
        {q : X ⟶ yoneda.obj Z} (_ : IsPullback a q D.map₀ (yoneda.map h ≫ T.toTarget k)),
        ∃ ρ : yoneda.obj (pullback w h) ⟶ X, IsProper B S hS ρ ∧ IsSurjective B S hS ρ ∧
          ρ ≫ q = yoneda.map (pullback.snd w h) := by
  obtain ⟨c, a, -, -, hq⟩ := T.exists_isPullback_mapAt k
  have hY := D.targetAt_isAlgebraicSpace k.left.unop (leOfHom k.hom.unop)
  have hX := D.sourceAt_isAlgebraicSpace k.left.unop (leOfHom k.hom.unop)
  have hV := isAlgebraicSpace_yoneda B S hS (T.system.siteDiagram.obj k)
  have hP := isAlgebraicSpace_pullback B S hS (D.mapAt _ _) c hX hV hY
  have hqs := isSeparated_pullback B S hS _ c hsep
  have hqf := IsFiniteType.of_isPullback B S hS (IsPullback.of_hasPullback _ c).flip hX hY
    (D.isFiniteType_mapAt hf₀ k.left.unop (leOfHom k.hom.unop))
  obtain ⟨W, ρ, hρ, hρs⟩ :=
    exists_isProper_isSurjective_yoneda_hom B S hS _
      (T.system.isAffine_obj k) hP _ hqs hqf
  have hW := isAlgebraicSpace_yoneda B S hS W
  obtain ⟨w, hw⟩ := yoneda.map_surjective (ρ ≫ pullback.snd _ c)
  refine ⟨W, w, hw ▸ isSeparated_comp B S hS _ _ hρ.1 hqs,
    hw ▸ isFiniteType_comp B S hS hW hP hV _ _ hρ.2.1 hqf, fun {Z} h {X} hX' {_ _} hq' ↦ ?_⟩
  obtain ⟨ρ', c', hρ', h'⟩ := exists_isPullback_comp hq ρ hq'
    (hw ▸ (IsPullback.of_hasPullback w h).map yoneda)
  exact ⟨ρ', isProper_of_isPullback (isAlgebraicSpace_yoneda B S hS _) hW hX' hP hρ' hρ,
    surjective_pointsMap_of_isPullback B S hS hρ' hρs, h'⟩

/-- If `f_i` is separated, so is `f_j` for `j ≥ i`. -/
private theorem isSeparated_mapAt_of_le {i j : I} (hi : D.initial ≤ i) (hij : i ≤ j)
    (h : IsSeparated B S hS (D.mapAt i hi)) : IsSeparated B S hS (D.mapAt j (hi.trans hij)) := by
  obtain ⟨α, β, hpb⟩ := D.exists_isPullback_mapAt_of_le hi hij
  rw [← hpb.isoPullback_hom_snd]
  exact isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS _)
    (isSeparated_pullback B S hS (D.mapAt i hi) β h)

/-- If the base change of `f_i` to `V_i` is universally closed, so is `f_i`. -/
private theorem universallyClosed_mapAt {i : I} {hi : D.initial ≤ i} {V : BigFppfOver B S hS}
    (c : yoneda.obj V ⟶ D.targetAt i hi)
    (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (h : UniversallyClosed B S hS (pullback.snd (D.mapAt i hi) c)) :
    UniversallyClosed B S hS (D.mapAt i hi) := by
  refine universallyClosed_of_etale_atlas B S hS (D.targetAt_isAlgebraicSpace i hi) _ V c
    (isSurjective_of_presheafSurjective B S hS c hs) (isEtale_of_presheaf_etale B S hS he) ?_
  rw [← pullbackSymmetry_hom_comp_snd]
  exact universallyClosed_comp B S hS (isAlgebraicSpace_pullback B S hS _ _
    (D.sourceAt_isAlgebraicSpace i hi) (isAlgebraicSpace_yoneda B S hS V)
      (D.targetAt_isAlgebraicSpace i hi)) (isAlgebraicSpace_yoneda B S hS V) _ _
    (universallyClosed_of_isIso B S hS _) h

/-- Let `f₀` be locally of finite type and let the limits of the affine charts of the `B_i` lie in
the site.  If the base change of `f₀` to `B = lim B_i` is proper, so is its base change to some
`B_i`. -/
@[sga "3 VIB 10.1" "Properness case of 10.1"]
theorem exists_isProper_mapAt_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) (hf : IsProper B S hS D.mapLimit)
    (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) :
    ∃ (i : I) (hi : D.initial ≤ i), IsProper B S hS (D.mapAt i hi) := by
  obtain ⟨T⟩ := D.nonempty_targetChart hconv
  obtain ⟨i, hi, hsep⟩ := D.exists_isSeparated_mapAt_of_siteContainsBaseChangeLimits hconv hf.1
  obtain ⟨W, w, hws, hwf, hw⟩ := T.exists_proper_cover hf₀ (.mk (homOfLE hi).op) hsep
  have hV (Z : BigFppfOver B S hS) := isAlgebraicSpace_yoneda B S hS Z
  obtain ⟨c, a, ha⟩ := T.exists_isPullback_mapLimit (.mk (homOfLE hi).op)
  have hP := isAlgebraicSpace_pullback B S hS D.mapLimit c D.sourceLimit_isAlgebraicSpace (hV _)
    D.targetLimit_isAlgebraicSpace
  obtain ⟨ρ, hρ, -, hρw⟩ := hw _ hP ha
  obtain ⟨j, g, hg⟩ := T.exists_isProper_yoneda_map_snd w hws hwf
    (hρw ▸ isProper_comp B S hS (hV _) hP (hV _) _ _ hρ (isProper_of_isPullback hP
      D.sourceLimit_isAlgebraicSpace (hV _) D.targetLimit_isAlgebraicSpace
        (IsPullback.of_hasPullback _ c) hf))
  obtain ⟨c, a, hs, he, ha⟩ := T.exists_isPullback_mapAt j
  rw [← T.map_comp_toTarget g] at ha
  have hP := isAlgebraicSpace_pullback B S hS (D.mapAt _ _) c
    (D.sourceAt_isAlgebraicSpace _ _) (hV _) (D.targetAt_isAlgebraicSpace _ _)
  obtain ⟨ρ, -, hρ, hρw⟩ := hw _ hP ha
  exact ⟨j.left.unop, leOfHom j.hom.unop, D.isSeparated_mapAt_of_le hi (leOfHom g.left.unop) hsep,
    D.isFiniteType_mapAt hf₀ _ _, D.universallyClosed_mapAt c hs he <|
      universallyClosed_of_isSurjective_comp B S hS ρ _ (hρw ▸ hg).2.2 hρ⟩

end MorphismDescentSituation

end AlgebraicGeometry.Space
