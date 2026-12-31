/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/KerCover.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/ClosedUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one, reduced to the
declarations that this library needs; proofs; names of modules.
-/
module

public import SchemeTheory.Varieties.ClosedCoverGlue.Basic

/-!
# Gluing invertible sheaves along a scheme-theoretic closed cover

Let closed subschemes `Z i` cover a scheme `X`, where the intersection of their ideal sheaves is
zero and two of them meet in a discrete space. Then invertible sheaves on the `Z i` are the
restrictions of an invertible sheaf on `X`. If `X` is reduced, the intersection of the ideal sheaves
of a closed cover is always zero.

## Main results

* `DCAG.ClosedCoverKer.isIso_sigmaDesc_morphismRestrict_complement_overlap_of_iInf_ker_eq_bot`: away
  from the intersections, `X` is the disjoint union of the `Z i`.
* `DCAG.ClosedCoverKer.exists_invertible_of_closed_cover_discrete_intersections_of_iInf_ker_eq_bot`:
  the gluing.

## References

* [Stacks, Tag 09NE]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open AlgebraicGeometry.Scheme.IdealSheafData

universe v u

namespace DCAG.IdealSheafData

/-- The support of the intersection of two ideal sheaves is the union of their supports. -/
theorem support_inf {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  have h : I * J ≤ I ⊓ J := by
    refine le_inf (fun U ↦ ?_) (fun U ↦ ?_) <;> simp only [ideal_mul, Pi.mul_apply]
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right
  refine le_antisymm ?_ (sup_le (support_antitone inf_le_left) (support_antitone inf_le_right))
  simpa only [support_mul] using support_antitone h

/-- If finitely many morphisms to `X` have kernels with zero intersection, then so have their
restrictions over an open subset. -/
theorem iInf_ker_morphismRestrict_eq_bot {ι : Type v} [Finite ι] {X : Scheme.{u}}
    {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X) [∀ i, QuasiCompact (f i)] (U : X.Opens)
    (hker : (⨅ i, Scheme.Hom.ker (f i)) = ⊥) :
    (⨅ i, Scheme.Hom.ker (f i ∣_ U)) = ⊥ := by
  refine Scheme.IdealSheafData.ext (funext fun V ↦ ?_)
  have h := congrArg (fun K : X.IdealSheafData ↦
    K.ideal ⟨U.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion _⟩) hker
  simp only [ideal_iInf, iInf_apply, ideal_bot, Pi.bot_apply] at h ⊢
  simpa only [Scheme.ker_morphismRestrict_ideal] using! h

/-- An ideal sheaf on a closed subscheme is determined by its image on the ambient scheme. -/
theorem eq_of_map_subschemeι_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    {K K' : I.subscheme.IdealSheafData} (h : K.map I.subschemeι = K'.map I.subschemeι) :
    K = K' := by
  refine ext_of_iSup_eq_top (ι := X.affineOpens)
    (fun U ↦ ⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage I.subschemeι⟩) ?_ fun U ↦ ?_
  · refine top_le_iff.1 fun x _ ↦ ?_
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (mem_univ (I.subschemeι x)))
    exact Opens.mem_iSup.mpr ⟨U, hU⟩
  · have hc := congrArg (fun J : X.IdealSheafData ↦ J.ideal U) h
    simp only [ideal_map_of_isAffineHom] at hc
    exact Ideal.comap_injective_of_surjective _ (I.subschemeι_app_surjective U) hc

end DCAG.IdealSheafData

namespace DCAG.ClosedCoverKer

open CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.IdealSheafData

variable {ι : Type v} [Finite ι] {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
  [∀ i, IsClosedImmersion (f i)]

/-- If closed immersions `f j` have kernels with zero intersection, and all but `f i` miss an open
subset `V`, then `f i` is an isomorphism over `V`. -/
theorem isIso_morphismRestrict_of_iInf_ker_eq_bot (hker : (⨅ i, Scheme.Hom.ker (f i)) = ⊥) (i : ι)
    (V : X.Opens) (hV : ∀ j, j ≠ i → f j ⁻¹ᵁ V = ⊥) : IsIso (f i ∣_ V) := by
  refine IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (le_bot_iff.1 ?_)
  rw [← iInf_ker_morphismRestrict_eq_bot f V hker]
  refine le_iInf fun j ↦ ?_
  obtain rfl | hj := eq_or_ne j i
  · exact le_rfl
  · have : IsEmpty (f j ⁻¹ᵁ V).toScheme := isEmpty_coe_sort.mpr (congrArg SetLike.coe (hV j hj))
    exact le_top.trans (Scheme.ker_eq_top_of_isEmpty (f j ∣_ V)).ge

omit [∀ i, IsClosedImmersion (f i)] in
/-- If `f i` is an isomorphism over an open subset `V` that the other morphisms `f j` miss, then the
morphism from the coproduct is an isomorphism over `V`. -/
theorem isIso_sigmaDesc_morphismRestrict_of_isIso (i : ι) (V : X.Opens) [IsIso (f i ∣_ V)]
    (hV : ∀ j, j ≠ i → f j ⁻¹ᵁ V = ⊥) : IsIso (Limits.Sigma.desc f ∣_ V) := by
  have hdesc (j) : Limits.Sigma.ι Z j ≫ Limits.Sigma.desc f = f j := Limits.Sigma.ι_comp_desc _ _
  have hsurj : Surjective (Limits.Sigma.ι Z i ∣_ (Limits.Sigma.desc f ⁻¹ᵁ V)) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨j, z, hz⟩ := DCAG.ClosedCoverGlue.exists_component_point_of_sigma Z x.1
    have hzV : f j z ∈ V := by
      rw [← hdesc j, Scheme.Hom.comp_apply, hz]
      exact x.2
    obtain rfl : j = i := by_contra fun h ↦ (hV j h).le hzV
    exact ⟨⟨z, show Limits.Sigma.ι Z j z ∈ _ from hz ▸ x.2⟩,
      Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hz)⟩
  have : IsIso (Limits.Sigma.ι Z i ∣_ (Limits.Sigma.desc f ⁻¹ᵁ V)) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, hsurj⟩
  have hiso : ∀ g, g = f i → IsIso (g ∣_ V) := by
    rintro _ rfl
    infer_instance
  have hcomp : IsIso (Limits.Sigma.ι Z i ∣_ (Limits.Sigma.desc f ⁻¹ᵁ V) ≫
      Limits.Sigma.desc f ∣_ V) :=
    morphismRestrict_comp (Limits.Sigma.ι Z i) (Limits.Sigma.desc f) V ▸ hiso _ (hdesc i)
  exact IsIso.of_isIso_comp_left (Limits.Sigma.ι Z i ∣_ (Limits.Sigma.desc f ⁻¹ᵁ V)) _

/-- Let closed immersions `f i` cover `X`, and let their kernels have zero intersection. Over the
complement of the pairwise intersections, the morphism from the coproduct to `X` is an
isomorphism. -/
theorem isIso_sigmaDesc_morphismRestrict_complement_overlap_of_iInf_ker_eq_bot
    (hcover : ∀ x : X, ∃ i z, f i z = x) (hker : (⨅ i, Scheme.Hom.ker (f i)) = ⊥) :
    let U : X.Opens :=
      ⟨(DCAG.ClosedCoverGlue.overlapLocus X Z f)ᶜ,
        (DCAG.ClosedCoverGlue.overlapLocus_closed X Z f).isOpen_compl⟩
    IsIso (Limits.Sigma.desc f ∣_ U) := by
  intro U
  let V (i : ι) : X.Opens := ⟨(⋃ j : {j // j ≠ i}, range (f j))ᶜ,
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} ↦
      (f j).isClosedEmbedding.isClosed_range).isOpen_compl⟩
  have hV (i j) (h : j ≠ i) : f j ⁻¹ᵁ V i = ⊥ :=
    le_bot_iff.1 fun z hz ↦ hz (mem_iUnion.2 ⟨⟨j, h⟩, z, rfl⟩)
  have hiso (i) : IsIso (Limits.Sigma.desc f ∣_ V i) :=
    have := isIso_morphismRestrict_of_iInf_ker_eq_bot Z f hker i (V i) (hV i)
    isIso_sigmaDesc_morphismRestrict_of_isIso Z f i (V i) (hV i)
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun i ↦ U.ι ⁻¹ᵁ V i) (top_le_iff.1 fun x _ ↦ ?_)).2 fun i ↦ ?_
  · obtain ⟨i, -, hi⟩ := DCAG.ClosedCoverGlue.existsUnique_mem_range_of_not_overlap X Z f hcover x.2
    refine Opens.mem_iSup.2 ⟨i, fun hx ↦ ?_⟩
    obtain ⟨⟨j, hj⟩, hx⟩ := mem_iUnion.1 hx
    exact hj (hi j hx)
  · have := DCAG.RestrictIso.isIso_morphismRestrict_of_le (Limits.Sigma.desc f)
      (V := U.ι ''ᵁ U.ι ⁻¹ᵁ V i) (U.ι.image_preimage_le _) (hiso i)
    exact ((MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
      (morphismRestrictRestrict _ U _)).2 this

/-- The sheaf on a finite coproduct of schemes given by invertible sheaves on the summands is
invertible. -/
theorem isInvertible_moduleOnSchemeSigma (L : ∀ i, (Z i).Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2 (L i)] :
    DCAG.SheafOfModules.IsInvertible (∐ Z).presheaf (∐ Z).ringCatSheaf.2
      (DCAG.ClosedCoverGlue.moduleOnSchemeSigma Z L) := by
  let S : Scheme.{u} := ∐ Z
  let M : S.Modules := DCAG.ClosedCoverGlue.moduleOnSchemeSigma Z L
  choose U hU I e eI using fun x : S ↦
    DCAG.ClosedCoverGlue.moduleOnSchemeSigma_exists_local_free Z L x
  have hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (C := TopologicalSpace.Opens S) (J := Opens.grothendieckTopology S) M 1 :=
    @AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u, u, u}
      (TopologicalSpace.Opens S) _ (Opens.grothendieckTopology S) S.ringCatSheaf _ _ M 1
      ⟨DCAG.FiniteLocallyFree.ModuleTFAE.localGeneratorsDataOfTrivializations M U hU I e,
        DCAG.FiniteLocallyFree.ModuleTFAE.localGeneratorsDataOfTrivializations_isLocallyFreeData
          M U hU I e, eI⟩
  exact DCAG.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one S.toRingedSpace M

omit [Finite ι] in
/-- If `N` is the pullback of `M` along `k` and `L` is the pullback of `N` along `j`, then `L` is
the pullback of `M` along `j ≫ k`. -/
theorem nonempty_pullback_iso_of_comp_eq {W Y : Scheme.{u}} {j : W ⟶ Y} {k : Y ⟶ X} {g : W ⟶ X}
    (h : j ≫ k = g) {M : X.Modules} {N : Y.Modules} {L : W.Modules}
    (e : (Scheme.Modules.pullback k).obj M ≅ N) (e' : (Scheme.Modules.pullback j).obj N ≅ L) :
    Nonempty ((Scheme.Modules.pullback g).obj M ≅ L) := by
  subst h
  exact ⟨((Scheme.Modules.pullbackComp j k).app M).symm ≪≫
    (Scheme.Modules.pullback j).mapIso e ≪≫ e'⟩

/-- Let finitely many closed immersions `f i : Z i ⟶ X` cover `X`, let their kernels have zero
intersection, and let any two of the images meet in a discrete space. Then invertible sheaves on the
schemes `Z i` are the pullbacks of an invertible sheaf on `X`. -/
theorem exists_invertible_of_closed_cover_discrete_intersections_of_iInf_ker_eq_bot
    (hcover : ∀ x : X, ∃ i z, f i z = x)
    (hdiscrete : ∀ i j, i ≠ j → DiscreteTopology (↥(range (f i) ∩ range (f j) : Set X)))
    (hker : (⨅ i, Scheme.Hom.ker (f i)) = ⊥) (L : ∀ i, (Z i).Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2 (L i)] :
    ∃ (M : X.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M),
      ∀ i, Nonempty ((modulePullback (f i).toLRSHom.toShHom).obj M ≅ L i) := by
  let U : X.Opens :=
    ⟨(DCAG.ClosedCoverGlue.overlapLocus X Z f)ᶜ,
      (DCAG.ClosedCoverGlue.overlapLocus_closed X Z f).isOpen_compl⟩
  have : IsIso (Limits.Sigma.desc f ∣_ U) :=
    isIso_sigmaDesc_morphismRestrict_complement_overlap_of_iInf_ker_eq_bot Z f hcover hker
  have : DiscreteTopology (Uᶜ : Set X) :=
    DCAG.ClosedCoverGlue.overlapComplement_discrete X Z f hdiscrete
  obtain ⟨M, hM, ⟨e⟩⟩ := DCAG.PicFinite.exists_isInvertible_modulePullback_iso (Limits.Sigma.desc f)
    U _ (isInvertible_moduleOnSchemeSigma Z L)
  exact ⟨M, hM, fun i ↦ nonempty_pullback_iso_of_comp_eq (Limits.Sigma.ι_comp_desc _ _) e
    (DCAG.ClosedCoverGlue.pullbackModuleOnSchemeSigmaIso Z L i)⟩

end DCAG.ClosedCoverKer
