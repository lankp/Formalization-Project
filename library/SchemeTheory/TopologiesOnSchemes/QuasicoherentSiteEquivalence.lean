/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport

/-!
# Quasi-coherence along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of categories under which the topologies `J'` and `J` correspond,
and `R` a sheaf of rings on `(C, J)`. A sheaf of `R`-modules is quasi-coherent if and only if its
reindexing along `e` is.

## Main definitions

* `DCAG.SheafOfModules.overSiteEquivalence`: the equivalence between the slices of the two sites.

## Main results

* `DCAG.SheafOfModules.hasGlobalPresentation_reindex`,
  `DCAG.SheafOfModules.hasGlobalPresentation_of_reindex`: global presentations are preserved and
  reflected.
* `DCAG.SheafOfModules.isQuasicoherentOnSite_reindex_iff`: so is quasi-coherence.

## References

* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

variable (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w})

/-- Reindexing along an equivalence of sites preserves global presentations. -/
theorem hasGlobalPresentation_reindex (M : SheafOfModules.{w} R)
    (h : M.HasGlobalPresentation) :
    ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M).HasGlobalPresentation := by
  let φ : reindexRing J' e R ⟶
      (e.functor.sheafPushforwardContinuous RingCat.{w} J' J).obj R := 𝟙 _
  let F₀ := SheafOfModules.pushforward.{w} φ
  let eHi : SheafOfModules.{max u v w} R ≌ SheafOfModules.{max u v w} (reindexRing J' e R) :=
    reindexEquivalence e R
  let F := eHi.functor
  let : F.IsLeftAdjoint := eHi.isLeftAdjoint_functor
  let : F.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hU : F₀.obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit (reindexRing J' e R) := Iso.refl _
  have hη₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      (SheafOfModules.unit R)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit (reindexRing J' e R)) :=
    pushforwardUliftIso.{u, v, w, w, max u v w} φ (SheafOfModules.unit R) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{u, v, w, w, max u v w} hU
  exact hasGlobalPresentation_map (F₀ := F₀) (F := F) M hη₁
    (pushforwardUliftIso.{u, v, w, w, max u v w} φ M) h

/-- Reindexing along an equivalence of sites reflects global presentations. -/
theorem hasGlobalPresentation_of_reindex (M : SheafOfModules.{w} R)
    (h : ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).HasGlobalPresentation) : M.HasGlobalPresentation := by
  let S := reindexRing J' e R
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} J J').obj S :=
    reindexBackSharp e R
  let F₀ := SheafOfModules.pushforward.{w} ψ
  let eHi : SheafOfModules.{max u v w} R ≌ SheafOfModules.{max u v w} S :=
    reindexEquivalence e R
  let F := eHi.inverse
  let : F.IsLeftAdjoint := eHi.symm.isLeftAdjoint_functor
  let : F.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hU : F₀.obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
    ((reindexEquivalence.{w, w, u, v, u, v} e R).unitIso.app (SheafOfModules.unit R)).symm
  have hη₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      (SheafOfModules.unit S)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (SheafOfModules.unit R) :=
    pushforwardUliftIso.{u, v, w, w, max u v w} ψ (SheafOfModules.unit S) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{u, v, w, w, max u v w} hU
  have hηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      ((SheafOfModules.pushforward.{w} (𝟙 S)).obj M)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (F₀.obj ((SheafOfModules.pushforward.{w} (𝟙 S)).obj M)) :=
    pushforwardUliftIso.{u, v, w, w, max u v w} ψ ((SheafOfModules.pushforward.{w} (𝟙 S)).obj M)
  exact SheafOfModules.HasGlobalPresentation.of_iso
    ((reindexEquivalence.{w, w, u, v, u, v} e R).unitIso.app M).symm
    (hasGlobalPresentation_map (F₀ := F₀) (F := F)
      ((SheafOfModules.pushforward.{w} (𝟙 S)).obj M) hη₁ hηM h)

section Slice

variable [e.inverse.IsDenseSubsite J J']

/-- The localization of an equivalence of sites at an object is an equivalence of sites. -/
instance overPost_isDenseSubsite (V : C') :
    (Over.post (X := V) e.functor).IsDenseSubsite (J'.over V) (J.over (e.functor.obj V)) where
  functorPushforward_mem_iff := by
    intro X S
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact e.functor.functorPushforward_mem_iff J' J

/-- The equivalence of slices induced by an equivalence of sites. An abbreviation, so that the
functor `Over.post e.functor` is seen. -/
noncomputable abbrev overSiteEquivalence (V : C') : Over V ≌ Over (e.functor.obj V) :=
  (Over.post (X := V) e.functor).asEquivalence

/-- The inverse of the equivalence of slice sites identifies the two localized topologies. -/
instance (V : C') : (overSiteEquivalence e V).inverse.IsDenseSubsite
    (J.over (e.functor.obj V)) (J'.over V) :=
  letI : ((overSiteEquivalence e V).symm).inverse.IsDenseSubsite (J'.over V)
      (J.over (e.functor.obj V)) :=
    inferInstanceAs ((Over.post (X := V) e.functor).IsDenseSubsite _ _)
  inferInstanceAs (((overSiteEquivalence e V).symm).functor.IsDenseSubsite _ _)

omit [e.inverse.IsContinuous J J'] in
/-- The restriction to `V` of a reindexed sheaf of modules is the reindexing of the restriction to
`e.functor.obj V`. -/
theorem over_reindex_eq (M : SheafOfModules.{w} R) (V : C') :
    ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M).over V =
      (SheafOfModules.pushforward.{w}
        (𝟙 (reindexRing (J'.over V) (overSiteEquivalence e V)
          (R.over (e.functor.obj V))))).obj (M.over (e.functor.obj V)) := rfl

/-- A family of arrows covering `E.functor.obj U` is carried by `E.inverse` to a covering family
of `U`. -/
private theorem ofArrows_inverse_mem (E : C' ≌ C) [E.functor.IsCocontinuous J' J] {U : C'}
    {I : Type*} {W : I → C} {g : ∀ i, W i ⟶ E.functor.obj U}
    (hcov : Sieve.ofArrows W g ∈ J (E.functor.obj U)) :
    Sieve.ofArrows (fun i ↦ E.inverse.obj (W i))
      (fun i ↦ E.inverse.map (g i) ≫ (E.unitIso.app U).inv) ∈ J' U := by
  apply J'.superset_covering _ (E.functor.cover_lift J' J hcov)
  intro Z h hh
  replace hh : (Sieve.ofArrows W g).arrows (E.functor.map h) := hh
  rw [Sieve.mem_ofArrows_iff] at hh ⊢
  obtain ⟨i, a, ha⟩ := hh
  refine ⟨i, (E.unitIso.app Z).hom ≫ E.inverse.map a, ?_⟩
  have hnat := E.unit.naturality h
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at hnat
  have key : E.inverse.map a ≫ E.inverse.map (g i) = E.inverse.map (E.functor.map h) := by
    rw [← Functor.map_comp, ha]
  simp only [Category.assoc]
  rw [← Category.assoc (E.inverse.map a), key, ← Category.assoc,
    show (E.unitIso.app Z).hom = E.unit.app Z from rfl, ← hnat]
  simp

omit [e.inverse.IsContinuous J J'] in
/-- Reindexing along an equivalence of sites preserves quasi-coherence. -/
theorem isQuasicoherentOnSite_reindex (M : SheafOfModules.{w} R)
    [hM : M.IsQuasicoherentOnSite] :
    ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).IsQuasicoherentOnSite := by
  constructor
  intro V
  obtain ⟨I, W, g, hcov, hpres⟩ := hM.locally_hasGlobalPresentation (e.functor.obj V)
  refine ⟨I, fun i ↦ e.inverse.obj (W i),
    fun i ↦ e.inverse.map (g i) ≫ (e.unitIso.app V).inv, ?_, fun i ↦ ?_⟩
  · exact ofArrows_inverse_mem e hcov
  · rw [over_reindex_eq]
    exact hasGlobalPresentation_reindex (overSiteEquivalence e _) _ _
      (hasGlobalPresentation_overMap M (e.counitIso.app (W i)).hom (hpres i))

omit [e.inverse.IsContinuous J J'] in
/-- Reindexing along an equivalence of sites reflects quasi-coherence. -/
theorem isQuasicoherentOnSite_of_reindex (M : SheafOfModules.{w} R)
    (hN : ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).IsQuasicoherentOnSite) : M.IsQuasicoherentOnSite := by
  constructor
  intro U
  obtain ⟨I, V, f, hcov, hpres⟩ := hN.locally_hasGlobalPresentation (e.inverse.obj U)
  refine ⟨I, fun i ↦ e.functor.obj (V i),
    fun i ↦ e.functor.map (f i) ≫ (e.counitIso.app U).hom, ?_, fun i ↦ ?_⟩
  · have : e.symm.functor.IsCocontinuous J J' := inferInstanceAs (e.inverse.IsCocontinuous J J')
    exact ofArrows_inverse_mem e.symm hcov
  · have h := hpres i
    rw [over_reindex_eq] at h
    exact hasGlobalPresentation_of_reindex (overSiteEquivalence e (V i)) _ _ h

omit [e.inverse.IsContinuous J J'] in
/-- A sheaf of modules is quasi-coherent if and only if its reindexing along an equivalence of sites
is. -/
@[stacks 03DM "quasi-coherence, for an equivalence of sites"]
theorem isQuasicoherentOnSite_reindex_iff (M : SheafOfModules.{w} R) :
    ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).IsQuasicoherentOnSite ↔ M.IsQuasicoherentOnSite :=
  ⟨isQuasicoherentOnSite_of_reindex e R M, fun _ ↦ isQuasicoherentOnSite_reindex e R M⟩

end Slice

end DCAG.SheafOfModules
