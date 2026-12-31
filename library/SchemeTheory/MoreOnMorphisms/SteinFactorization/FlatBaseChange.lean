/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.AffinePreimageGluing
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The Stein factorization and flat base change

Let `f : X ⟶ S` be universally closed and quasi-separated, with factorization `X ⟶ S' ⟶ S`, `S' =
f.normalization`.

## Main results

* `DCAG.AlgebraicGeometry.isIso_app_of_isPullback_of_flat`,
  `DCAG.AlgebraicGeometry.isIso_c_of_isPullback_of_flat`: the condition `a_* 𝒪 = 𝒪` on a
  quasi-compact quasi-separated morphism is stable under flat base change.
* `DCAG.SteinFactorization.isIso_normalizationPullback`: the factorization is compatible with flat
  base change.

## References

* [Stacks Project, Tag 03GY](https://stacks.math.columbia.edu/tag/03GY)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry

variable {W Z W' Z' : Scheme.{u}} {v : W' ⟶ W} {a' : W' ⟶ Z'} {a : W ⟶ Z} {u : Z' ⟶ Z}

/-- Let `a' : W' ⟶ Z'` be the base change of a quasi-compact quasi-separated morphism `a : W ⟶ Z`
with `a_* 𝒪_W = 𝒪_Z` along a flat morphism `u`.  Then `Γ(Z', V') ⟶ Γ(W', a'⁻¹ V')` is an isomorphism
for each affine open `V'` over an affine open of `Z`. -/
public theorem isIso_app_of_isPullback_of_flat (H : IsPullback v a' a u)
    [QuasiCompact a] [QuasiSeparated a] [Flat u] (hc : IsIso a.c)
    {V : Z.Opens} (hV : IsAffineOpen V) {V' : Z'.Opens} (hV' : IsAffineOpen V')
    (hle : V' ≤ u ⁻¹ᵁ V) :
    IsIso (a'.app V') := by
  have hUY : a' ⁻¹ᵁ V' = v ⁻¹ᵁ (a ⁻¹ᵁ V) ⊓ a' ⁻¹ᵁ V' := by
    simp_rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hle]
  have hps := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hle (le_refl (a ⁻¹ᵁ V))
    hUY hV hV' (a.isCompact_preimage hV.isCompact)
    (a.isQuasiSeparated_preimage hV.isQuasiSeparated)
  have hleft : IsIso (a.appLE V (a ⁻¹ᵁ V) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]
    infer_instance
  have hinr : IsIso (pushout.inr (a.appLE V (a ⁻¹ᵁ V) le_rfl) (u.appLE V V' hle)) :=
    (IsPushout.of_hasPushout _ _).isIso_inr_of_isIso
  have heq : pushout.inr (a.appLE V (a ⁻¹ᵁ V) le_rfl) (u.appLE V V' hle) ≫
      pushoutSection H hle (le_refl (a ⁻¹ᵁ V)) hUY = a'.app V' := by
    rw [Scheme.Hom.app_eq_appLE]
    exact pushout.inr_desc _ _ _
  rw [← heq]
  infer_instance

/-- Let `a' : W' ⟶ Z'` be the base change of a quasi-compact quasi-separated morphism `a : W ⟶ Z`
with `a_* 𝒪_W = 𝒪_Z` along a flat morphism.  Then `a'_* 𝒪_{W'} = 𝒪_{Z'}`.  See also [EGA III,
4.3.4]. -/
public theorem isIso_c_of_isPullback_of_flat (H : IsPullback v a' a u)
    [QuasiCompact a] [QuasiSeparated a] [Flat u] (hc : IsIso a.c) :
    IsIso a'.c := by
  refine isIso_c_of_isIso_app_basicOpen a'
    (ι := Σ V : Z.affineOpens, { V' : Z'.affineOpens // V'.1 ≤ u ⁻¹ᵁ V.1 })
    (fun p ↦ p.2.1.1) (fun p ↦ p.2.1.2) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨V, hV, hxV, -⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
      (show u.base x ∈ (⊤ : Z.Opens) from trivial)
    obtain ⟨V', hV', hxV', hle⟩ := Opens.isBasis_iff_nbhd.mp Z'.isBasis_affineOpens
      (show x ∈ u ⁻¹ᵁ V from hxV)
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨⟨V', hV'⟩, hle⟩⟩, hxV'⟩
  · intro p r
    exact isIso_app_of_isPullback_of_flat H hc p.1.2 (p.2.1.2.basicOpen r)
      ((Z'.basicOpen_le r).trans p.2.2)

end DCAG.AlgebraicGeometry

namespace DCAG.SteinFactorization

variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) [UniversallyClosed f] [QuasiSeparated f]

/-- The base change `X ×_S T ⟶ S' ×_S T` of the first morphism of the factorization of `f`. -/
private noncomputable def toNormalizationBaseChange :
    pullback f g ⟶ pullback f.fromNormalization g :=
  pullback.map f g f.fromNormalization g f.toNormalization (𝟙 T) (𝟙 S) (by simp) (by simp)

/-- The morphism `X ×_S T ⟶ S' ×_S T` lies over `T`. -/
private theorem toNormalizationBaseChange_comp_snd :
    toNormalizationBaseChange f g ≫ pullback.snd f.fromNormalization g = pullback.snd f g :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The morphism `X ×_S T ⟶ S' ×_S T` is compatible with the projections to `X` and `S'`. -/
private theorem toNormalizationBaseChange_comp_fst :
    toNormalizationBaseChange f g ≫ pullback.fst f.fromNormalization g =
      pullback.fst f g ≫ f.toNormalization :=
  pullback.lift_fst _ _ _

/-- The morphism `X ×_S T ⟶ S' ×_S T` is the base change of `X ⟶ S'` along the projection to `S'`.
-/
private theorem isPullback_toNormalizationBaseChange :
    IsPullback (pullback.fst f g) (toNormalizationBaseChange f g) f.toNormalization
      (pullback.fst f.fromNormalization g) := by
  have hs : IsPullback (pullback.fst f g)
      (toNormalizationBaseChange f g ≫ pullback.snd f.fromNormalization g)
      (f.toNormalization ≫ f.fromNormalization) g := by
    rw [toNormalizationBaseChange_comp_snd, Scheme.Hom.toNormalization_fromNormalization]
    exact IsPullback.of_hasPullback f g
  exact hs.of_bot (toNormalizationBaseChange_comp_fst f g).symm
    (IsPullback.of_hasPullback f.fromNormalization g)

/-- The first morphism of the factorization of `X ×_S T ⟶ T`, followed by the comparison morphism,
is `X ×_S T ⟶ S' ×_S T`. -/
private theorem toNormalization_normalizationPullback :
    (pullback.snd f g).toNormalization ≫ f.normalizationPullback g =
      toNormalizationBaseChange f g := by
  rw [toNormalizationBaseChange]
  simp [Scheme.Hom.normalizationPullback]

variable [Flat g]

/-- The structure sheaf of `S' ×_S T` is the pushforward of that of `X ×_S T`, for `g` flat.  See
also [EGA III, 4.3.4]. -/
private theorem isIso_c_toNormalizationBaseChange :
    IsIso (toNormalizationBaseChange f g).c :=
  DCAG.AlgebraicGeometry.isIso_c_of_isPullback_of_flat
    (isPullback_toNormalizationBaseChange f g) (isIso_c_toNormalization f)

/-- The comparison morphism is an isomorphism on the sections over the inverse image of an affine
open of `T`. -/
private theorem isIso_normalizationPullback_app (V : T.affineOpens) :
    IsIso ((f.normalizationPullback g).app
      (pullback.snd f.fromNormalization g ⁻¹ᵁ V.1)) := by
  have hpre : f.normalizationPullback g ⁻¹ᵁ (pullback.snd f.fromNormalization g ⁻¹ᵁ V.1) =
      (pullback.snd f g).fromNormalization ⁻¹ᵁ V.1 := by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.normalizationPullback_snd]
  have hfst : IsIso ((pullback.snd f g).toNormalization.app
      (f.normalizationPullback g ⁻¹ᵁ (pullback.snd f.fromNormalization g ⁻¹ᵁ V.1))) := by
    rw [hpre]
    exact isIso_app_toNormalization (pullback.snd f g) V.2
  have hbc : IsIso ((toNormalizationBaseChange f g).app
      (pullback.snd f.fromNormalization g ⁻¹ᵁ V.1)) :=
    have := isIso_c_toNormalizationBaseChange f g
    inferInstance
  have hmap : ∀ {V₁ V₂ : (pullback f g).Opens} (h : V₁ = V₂),
      IsIso ((pullback f g).presheaf.map (eqToHom h).op) := fun _ ↦ inferInstance
  have hcomp : IsIso ((f.normalizationPullback g).app
      (pullback.snd f.fromNormalization g ⁻¹ᵁ V.1) ≫
        (pullback.snd f g).toNormalization.app
          (f.normalizationPullback g ⁻¹ᵁ (pullback.snd f.fromNormalization g ⁻¹ᵁ V.1))) := by
    rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app (toNormalization_normalizationPullback f g)]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hbc (hmap _)
  exact IsIso.of_isIso_comp_right _ ((pullback.snd f g).toNormalization.app _)

/-- Let `f` be universally closed and quasi-separated, and `g : T ⟶ S` flat.  Then the normalization
of `T` in `X ×_S T` is the base change to `T` of the normalization of `S` in `X`.  See also [EGA
III, 4.3.4]. -/
@[stacks 03GY "flat_base_change"]
public instance isIso_normalizationPullback : IsIso (f.normalizationPullback g) := by
  have hcov : ⨆ V : T.affineOpens, pullback.snd f.fromNormalization g ⁻¹ᵁ V.1 = ⊤ :=
    (pullback.snd f.fromNormalization g).iSup_preimage_eq_top (iSup_affineOpens_eq_top T)
  have h : MorphismProperty.isomorphisms Scheme.{u} (f.normalizationPullback g) := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme.{u}) _ hcov]
    intro V
    exact (isIso_morphismRestrict_iff_isIso_app (f.normalizationPullback g)
      (V.2.preimage (pullback.snd f.fromNormalization g))).mpr
      (isIso_normalizationPullback_app f g V)
  exact h

end DCAG.SteinFactorization
