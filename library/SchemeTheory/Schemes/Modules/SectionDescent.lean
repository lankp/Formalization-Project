/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.PicardSequenceSplitExact.DescentGluing
public import SchemeTheory.DiscriminantsAndDifferents.TheDifferent.QuasiFiniteGorenstein
public import SchemeTheory.MorphismsOfSchemes.DeRham.LineBundle.LaurentChartDictionary
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoreticFlatPullback
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Affine
import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated.Basic

/-!
# Descent of sheaves supported on a section

Let $p \colon P \to Z$ be a morphism of schemes and $\mathcal{G}$ a quasi-coherent sheaf of finite
type on $P$.  Suppose that after a flat, surjective and quasi-compact base change
$t \colon Z' \to Z$ the sheaf $\mathcal{G}$ becomes the direct image of an invertible sheaf along
a section of $p$.  Then $\mathcal{G}$ is the direct image of an invertible sheaf along a section
of $p$, and the section over $Z'$ is the base change of that section.

## Main results

* `AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport_eq_ker_of_iso_pushforward`: the
  scheme-theoretic support of the direct image of an invertible sheaf along a closed immersion.
* `AlgebraicGeometry.Scheme.Modules.exists_section_iso_pushforward_of_isPullback`: the descent.

## References

* [Stacks, Tags 05JU, 07T9, 02L4, 02KH, 05B2]
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Z Z' P P' : Scheme.{u}}

/-- The scheme-theoretic support of the direct image of an invertible sheaf along a closed
immersion `s` is the closed subscheme given by `s`. -/
theorem schemeTheoreticSupport_eq_ker_of_iso_pushforward (s : Z ⟶ P) [IsClosedImmersion s]
    (F : P.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (L : Z.Modules)
    (hL : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L)
    (e : F ≅ (pushforward s).obj L) : schemeTheoreticSupport F = s.ker := by
  have : DCAG.Ample.IsInvertibleModule Z L := hL
  have := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have hinv := (DCAG.Discriminant.isInvertible_iff_forall_module_invertible L).1
    ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hL)
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  have := hinv ⟨s ⁻¹ᵁ U.1, U.2.preimage s⟩
  rw [schemeTheoreticSupport_ideal, Scheme.Hom.ker_apply,
    (sectionsLinearEquivOfIso e U.1).annihilator_eq]
  ext a
  rw [Module.mem_annihilator, RingHom.mem_ker]
  constructor
  · intro h
    refine (Module.Invertible.toModuleEnd_bijective Γ(Z, s ⁻¹ᵁ U.1) Γ(L, s ⁻¹ᵁ U.1)).1
      (LinearMap.ext fun m ↦ ?_)
    rw [map_zero]
    exact h m
  · intro h m
    change (s.app U.1).hom a • (show Γ(L, s ⁻¹ᵁ U.1) from m) = 0
    rw [h, zero_smul]

/-- A closed immersion `s' : Z' ⟶ P'` and a closed subscheme `I` of `P` with
$I \cdot \mathcal{O}_{P'} = \ker(s')$ for a morphism `t' : P' ⟶ P`: the closed subscheme given by
`s'` is the base change of that given by `I`. -/
theorem exists_isPullback_subschemeι_of_comap_eq_ker (t' : P' ⟶ P) (s' : Z' ⟶ P')
    [IsClosedImmersion s'] (I : P.IdealSheafData) (h : I.comap t' = s'.ker) :
    ∃ u : Z' ⟶ I.subscheme, IsPullback s' u t' I.subschemeι := by
  obtain ⟨e, he⟩ : ∃ e : Z' ≅ (I.comap t').subscheme, e.hom ≫ (I.comap t').subschemeι = s' := by
    rw [h]
    exact ⟨asIso s'.toImage, s'.toImage_imageι⟩
  have h₁ : (e ≪≫ I.comapIso t').hom ≫ Limits.pullback.fst _ _ = s' := by simp [he]
  refine ⟨(e ≪≫ I.comapIso t').hom ≫ Limits.pullback.snd _ _,
    IsPullback.of_iso_pullback ⟨?_⟩ (e ≪≫ I.comapIso t') h₁ rfl⟩
  rw [← h₁, Category.assoc, Category.assoc, Limits.pullback.condition]

/-- Invertibility of a quasi-coherent sheaf descends along a flat, surjective and quasi-compact
morphism: the sheaf is finite locally free by [Stacks, Tag 05B2], and of rank one. -/
theorem isInvertible_of_isInvertible_pullback (t : Z' ⟶ Z) [Flat t] [Surjective t]
    [QuasiCompact t] (L : Z.Modules) [hq : L.IsQuasicoherent]
    (h : SheafOfModules.IsInvertible Z'.presheaf Z'.ringCatSheaf.property ((pullback t).obj L)) :
    SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L :=
  let 𝒰 : Z.Cover.{0} Scheme.fpqcPrecoverage :=
    { I₀ := PUnit
      X := fun _ ↦ Z'
      f := fun _ ↦ t
      mem₀ := by
        have ht := t.singleton_mem_fpqcPrecoverage
        rwa [← Presieve.ofArrows_pUnit.{0}] at ht }
  (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1
    (DCAG.Picard.isInvertible_of_pullback_fpqcCover L hq 𝒰
      fun _ ↦ (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 h)

/-- Let `t : Z' ⟶ Z` be flat, surjective and quasi-compact, `p : P ⟶ Z` quasi-compact and
quasi-separated with base change `p' : P' ⟶ Z'`, and `F` a quasi-coherent sheaf on `P` whose
pullback to `P'` is the direct image of an invertible sheaf along a section of `p'`.  Then $p_*F$
is invertible. -/
theorem isInvertible_pushforward_of_isPullback {t' : P' ⟶ P} {p' : P' ⟶ Z'} {p : P ⟶ Z}
    {t : Z' ⟶ Z} (h : IsPullback t' p' p t) [Flat t] [Surjective t] [QuasiCompact t]
    [QuasiCompact p] [QuasiSeparated p] (F : P.Modules) [F.IsQuasicoherent]
    (s' : Z' ⟶ P') (hs' : s' ≫ p' = 𝟙 Z') (L' : Z'.Modules)
    (hL' : SheafOfModules.IsInvertible Z'.presheaf Z'.ringCatSheaf.property L')
    (e : (pullback t').obj F ≅ (pushforward s').obj L') :
    SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property ((pushforward p).obj F) := by
  have := DCAG.AlgebraicGeometry.FlatBaseChange.isQuasicoherent_pushforward_of_qcqs p F
  have := DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat h F
  let f : (pullback t).obj ((pushforward p).obj F) ≅ L' :=
    asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h.w).app F) ≪≫
      (pushforward p').mapIso e ≪≫ (pushforwardComp s' p').app L' ≪≫
      (pushforwardCongr hs').app L' ≪≫ (pushforwardId Z').app L'
  exact isInvertible_of_isInvertible_pullback t _
    ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (DCAG.Picard.isInvertible_of_iso f.symm
        ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hL')))

/-- Let `t : Z' ⟶ Z` be flat, surjective and quasi-compact, `p : P ⟶ Z` quasi-compact and
separated with base change `p' : P' ⟶ Z'`, and `F` a quasi-coherent sheaf of finite type on `P`
whose pullback to `P'` is the direct image of an invertible sheaf along a section `s'` of `p'`.
Then there is a section `s` of `p` with base change `s'` such that `F` is the direct image of
$p_*F$ along `s`, and $p_*F$ is invertible. -/
theorem exists_section_iso_pushforward_of_isPullback {t' : P' ⟶ P} {p' : P' ⟶ Z'} {p : P ⟶ Z}
    {t : Z' ⟶ Z} (h : IsPullback t' p' p t) [Flat t] [Surjective t] [QuasiCompact t]
    [QuasiCompact p] [IsSeparated p] (F : P.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (s' : Z' ⟶ P') (hs' : s' ≫ p' = 𝟙 Z') (L' : Z'.Modules)
    (hL' : SheafOfModules.IsInvertible Z'.presheaf Z'.ringCatSheaf.property L')
    (e : (pullback t').obj F ≅ (pushforward s').obj L') :
    ∃ s : Z ⟶ P, s ≫ p = 𝟙 Z ∧ t ≫ s = s' ≫ t' ∧
      SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property ((pushforward p).obj F) ∧
      Nonempty (F ≅ (pushforward s).obj ((pushforward p).obj F)) := by
  have : Flat t' := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsSeparated p' := MorphismProperty.of_isPullback h inferInstance
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section p' s' hs'
  let I := schemeTheoreticSupport F
  obtain ⟨u, hu⟩ := exists_isPullback_subschemeι_of_comap_eq_ker t' s' I
    ((schemeTheoreticSupport_pullback t' F).symm.trans
      (schemeTheoreticSupport_eq_ker_of_iso_pushforward s' _ L' hL' e))
  have hu' : IsPullback (𝟙 Z') u t (I.subschemeι ≫ p) := hs' ▸ (hu.flip.paste_vert h).flip
  have : IsIso (I.subschemeι ≫ p) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hu' ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (inferInstance : IsIso (𝟙 Z'))
  refine ⟨inv (I.subschemeι ≫ p) ≫ I.subschemeι, by simp, ?_, ?_, ⟨?_⟩⟩
  · have ht : t = u ≫ I.subschemeι ≫ p := by simpa using hu'.w
    calc t ≫ inv (I.subschemeι ≫ p) ≫ I.subschemeι
        = (u ≫ I.subschemeι ≫ p) ≫ inv (I.subschemeι ≫ p) ≫ I.subschemeι := by rw [← ht]
      _ = s' ≫ t' := by simp [hu.w]
  · exact isInvertible_pushforward_of_isPullback h F s' hs' L' hL' e
  · let N := (pullback I.subschemeι).obj F
    let f : (pushforward I.subschemeι).obj N ≅ F := pushforwardPullbackSchemeTheoreticSupportIso F
    let s := inv (I.subschemeι ≫ p) ≫ I.subschemeι
    have hs : (I.subschemeι ≫ p) ≫ s = I.subschemeι := by simp [s]
    exact f.symm ≪≫ (pushforwardCongr hs.symm).app N ≪≫
      ((pushforwardComp (I.subschemeι ≫ p) s).app N).symm ≪≫
      (pushforward s).mapIso (((pushforwardComp I.subschemeι p).app N).symm ≪≫
        (pushforward p).mapIso f)

end AlgebraicGeometry.Scheme.Modules
