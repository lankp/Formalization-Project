/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Atlas
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.IteratedBaseChange

/-!
# Quotients of étale equivalence relations of finite presentation

The quotient of an étale equivalence relation on an affine object of the site, over a quasi-compact
and quasi-separated algebraic space.

## Main results

* `AlgebraicGeometry.Space.exists_finitePresentation_quotient`: the quotient is an algebraic space
  of finite presentation.

## References

* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange
  isMultiplicative_presheaf_etale isMultiplicative_presheaf_surjective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space with an affine étale atlas is quasi-compact. -/
theorem isQuasiCompactSpace_of_affine_atlas
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Wo : BigFppfOver B S hS}
    (hWoAff : IsAffine ((BigFppfOver.toScheme B S hS).obj Wo))
    (q : yoneda.obj Wo ⟶ X)
    (hqs : representableSurjective B S hS q)
    (hqe : representableEtale B S hS q) :
    IsQuasiCompactSpace B S hS X :=
  ⟨Wo, q, inferInstance, hqs, fun _ _ hφ ↦ MorphismProperty.comp_mem _ _ _ hφ hqe⟩

/-- Let `X` have an affine étale atlas whose kernel pair is quasi-compact. Then a morphism `X ⟶ T`
is quasi-separated. -/
theorem isQuasiSeparated_of_affine_atlas
    {T X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hT : IsAlgebraicSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X)
    {Wo Ro : BigFppfOver B S hS}
    (hWoAff : IsAffine ((BigFppfOver.toScheme B S hS).obj Wo))
    (q : yoneda.obj Wo ⟶ X)
    (hqs : representableSurjective B S hS q)
    (hqe : representableEtale B S hS q)
    (y : X ⟶ T) (sR tR : Ro ⟶ Wo)
    (hqk : IsPullback (yoneda.map sR) (yoneda.map tR) q q)
    (hRoqc : IsQuasiCompactSpace B S hS (yoneda.obj Ro)) :
    IsQuasiSeparated B S hS y := by
  let WoA : BigAffineFppf B S hS := ⟨Wo, hWoAff⟩
  let KW := atlasKernelPair B S hS (q ≫ y) hT.diagonal_representable
  have hKWw : (yoneda.map KW.s ≫ q) ≫ y = (yoneda.map KW.t ≫ q) ≫ y := by
    simpa only [Category.assoc] using KW.kernelPair.w
  let ρ : Ro ⟶ KW.R := yoneda.preimage (KW.kernelPair.lift (yoneda.map sR) (yoneda.map tR)
    (by rw [← Category.assoc, ← Category.assoc, hqk.w]))
  have hρ₁ : yoneda.map ρ ≫ yoneda.map KW.s = yoneda.map sR := by
    rw [yoneda.map_preimage, KW.kernelPair.lift_fst]
  have hρ₂ : yoneda.map ρ ≫ yoneda.map KW.t = yoneda.map tR := by
    rw [yoneda.map_preimage, KW.kernelPair.lift_snd]
  have hXX := isAlgebraicSpace_pullback B S hS y y hX hX hT
  have hPBd := isPullback_diagonal_of_kernelPair_comp q y KW.kernelPair hqk (yoneda.map ρ) hρ₁ hρ₂
  have : ((BigFppfOver.toScheme B S hS).obj KW.R).IsSeparated :=
    isSeparated_atlasKernelPair B S hS hT WoA (q ≫ y)
  have hKWqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj KW.R) :=
    isAbsolutelyQuasiSeparated_yoneda_of_quasiSeparatedSpace B S hS KW.R inferInstance
  have hsnd : IsQuasiCompact B S hS
      (pullback.fst (pullback.lift (yoneda.map KW.s ≫ q)
        (yoneda.map KW.t ≫ q) hKWw)
        (pullback.diagonal y)) :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS
      (isAlgebraicSpace_yoneda B S hS KW.R) hKWqs
      (isQuasiCompactSpace_of_iso B S hS hPBd.isoPullback hRoqc) _
  have h := (isQuasiCompact_tfae B S hS hX hXX (pullback.diagonal y)).out 5 1
  exact h.mp
    ⟨yoneda.obj KW.R, isAlgebraicSpace_yoneda B S hS KW.R, _,
      (presheafSurjective_iff_isSurjective_yoneda B S hS _ hXX KW.R _).mp
        (prop_lift_of_isPullback_comp (representableSurjective B S hS) hqs KW.kernelPair),
      fun V φ hφ ↦ MorphismProperty.comp_mem _ _ _ hφ
        (prop_lift_of_isPullback_comp (representableEtale B S hS) hqe KW.kernelPair), hsnd⟩

/-- Let `T` be quasi-compact. A morphism `X ⟶ T` whose composite with an étale atlas of `X` is of
finite presentation is locally of finite presentation. -/
theorem isLocallyOfFinitePresentation_of_atlas
    {T X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hT : IsAlgebraicSpace B S hS T)
    (hTqc : IsQuasiCompactSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X)
    {Wo : BigFppfOver B S hS} (q : yoneda.obj Wo ⟶ X)
    (hqs : representableSurjective B S hS q)
    (hqe : representableEtale B S hS q)
    (y : X ⟶ T) (hwo : IsFinitePresentation B S hS (q ≫ y)) :
    IsLocallyOfFinitePresentation B S hS y := by
  obtain ⟨⟨V, hV⟩, cV, hVs, hcVe⟩ := exists_affine_etale_atlas B S hS hT hTqc
  let U := hcVe.1.pullback (q ≫ y)
  let aU : U ⟶ Wo := hcVe.1.snd (q ≫ y)
  have hPB : IsPullback (hcVe.1.fst (q ≫ y)) (yoneda.map aU) cV (q ≫ y) :=
    hcVe.1.isPullback (q ≫ y)
  let h : U ⟶ V := yoneda.preimage (hcVe.1.fst (q ≫ y))
  have hh : yoneda.map h = hcVe.1.fst (q ≫ y) := yoneda.map_preimage _
  have haE : representableEtale B S hS (yoneda.map aU ≫ q) :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback hPB hcVe) hqe
  have haP : representableSurjective B S hS (yoneda.map aU ≫ q) :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback hPB hVs) hqs
  have hfp : IsFinitePresentation B S hS (yoneda.map h) := by
    rw [hh]
    exact isFinitePresentation_of_isPullback B S hS
      (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS Wo)
      (isAlgebraicSpace_yoneda B S hS V) hT hPB.flip hwo
  apply (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _
    AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    hX hT y).mpr
  refine ⟨U, V, yoneda.map aU ≫ q, cV, h, haE, hcVe, haP, ?_,
    (finitePresentation_of_yoneda B S hS h hfp).1⟩
  rw [hh, Category.assoc]
  exact hPB.w

/-- A pair of morphisms of the site that factors through a kernel pair by a monomorphism is jointly
monic. -/
theorem jointlyMono₂_of_mono_to_kernelPair
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Wo Ro KR : BigFppfOver B S hS}
    (wo : yoneda.obj Wo ⟶ T) (kt ks : KR ⟶ Wo)
    (hk : IsPullback (yoneda.map kt) (yoneda.map ks) wo wo)
    (sR tR : Ro ⟶ Wo) (ρ : Ro ⟶ KR)
    (hρ₁ : ρ ≫ kt = sR) (hρ₂ : ρ ≫ ks = tR)
    (hmono : Mono (yoneda.map ρ)) :
    JointlyMono₂ ((Over.post (X := B.obj hS) B.inclusion).map sR)
      ((Over.post (X := B.obj hS) B.inclusion).map tR) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have hFρ : Mono (F.map ρ) := mono_post_of_mono_yoneda B S hS ρ hmono
  let r := (isEquivalenceRelation_of_isPullback B S hS wo kt ks
    hk).nonempty_equivalenceRelation.some
  refine ⟨fun {Y} f g h₁ h₂ ↦ ?_⟩
  apply (cancel_mono (F.map ρ)).mp
  apply r.right_cancellation
  · rw [Category.assoc, Category.assoc, ← F.map_comp, hρ₁]
    exact h₁
  · rw [Category.assoc, Category.assoc, ← F.map_comp, hρ₂]
    exact h₂

/-- The functor from the site to schemes over `S` preserves fibre products. -/
theorem isPullback_post_map_pullback {Wo Ro : BigFppfOver B S hS} (sR tR : Ro ⟶ Wo) :
    IsPullback ((Over.post (X := B.obj hS) B.inclusion).map (pullback.fst tR sR))
      ((Over.post (X := B.obj hS) B.inclusion).map (pullback.snd tR sR))
      ((Over.post (X := B.obj hS) B.inclusion).map tR)
      ((Over.post (X := B.obj hS) B.inclusion).map sR) :=
  IsPullback.of_map (Over.forget S)
    (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition])
    ((IsPullback.of_hasPullback tR sR).map (BigFppfOver.toScheme B S hS))

/-- A jointly monic pair of étale morphisms with reflexivity, symmetry and transitivity is an étale
equivalence relation. -/
theorem isEtaleEquivalenceRelation_of_witnesses
    {Wo Ro : BigFppfOver B S hS} (sR tR : Ro ⟶ Wo)
    (hsE : Etale ((BigFppfOver.toScheme B S hS).map sR))
    (htE : Etale ((BigFppfOver.toScheme B S hS).map tR))
    (hjm : JointlyMono₂ ((Over.post (X := B.obj hS) B.inclusion).map sR)
      ((Over.post (X := B.obj hS) B.inclusion).map tR))
    (refl : Wo ⟶ Ro) (hrefl₁ : refl ≫ sR = 𝟙 Wo) (hrefl₂ : refl ≫ tR = 𝟙 Wo)
    (symm : Ro ⟶ Ro) (hsymm₁ : symm ≫ sR = tR) (hsymm₂ : symm ≫ tR = sR)
    (comp : pullback tR sR ⟶ Ro)
    (hcomp₁ : comp ≫ sR = pullback.fst tR sR ≫ sR)
    (hcomp₂ : comp ≫ tR = pullback.snd tR sR ≫ tR) :
    DCAG.Groupoids.IsEtaleEquivalenceRelation
        (relation B S hS tR sR) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have htarget : (relation B S hS tR sR).target = F.map sR :=
    prod.lift_fst _ _
  have hsource : (relation B S hS tR sR).source = F.map tR :=
    prod.lift_snd _ _
  refine { isEquivalenceRelation := ?_, etale_source := ?_, etale_target := ?_ }
  · rw [htarget, hsource]
    refine EquivalenceRelation.isEquivalenceRelation
      { right_cancellation := hjm.right_cancellation
        r := F.map refl
        reflexivity₁ := by rw [← F.map_comp, hrefl₁, F.map_id]
        reflexivity₂ := by rw [← F.map_comp, hrefl₂, F.map_id]
        s := F.map symm
        symmetry₁ := by rw [← F.map_comp, hsymm₁]
        symmetry₂ := by rw [← F.map_comp, hsymm₂]
        c := PullbackCone.mk (F.map (pullback.fst tR sR)) (F.map (pullback.snd tR sR))
          (isPullback_post_map_pullback B S hS sR tR).w
        isLimit := (isPullback_post_map_pullback B S hS sR tR).isLimit
        t := F.map comp
        transitivity₁ := (F.map_comp _ _).symm.trans
          ((congrArg F.map hcomp₁).trans (F.map_comp _ _))
        transitivity₂ := (F.map_comp _ _).symm.trans
          ((congrArg F.map hcomp₂).trans (F.map_comp _ _)) }
  · rwa [hsource]
  · rwa [htarget]

/-- An étale equivalence relation has a quotient `X` that is an algebraic space with kernel pair
the relation, and a given morphism to an algebraic space `T` that equalizes the relation factors
through `X`. -/
theorem exists_quotient_of_etaleEquivalenceRelation
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hT : IsAlgebraicSpace B S hS T)
    {Wo Ro : BigFppfOver B S hS} (sR tR : Ro ⟶ Wo)
    (wo : yoneda.obj Wo ⟶ T)
    (hwo : yoneda.map sR ≫ wo = yoneda.map tR ≫ wo)
    (hrel : DCAG.Groupoids.IsEtaleEquivalenceRelation
      (relation B S hS tR sR)) :
    ∃ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
      (_ : IsAlgebraicSpace B S hS X)
      (q : yoneda.obj Wo ⟶ X) (y : X ⟶ T),
      representableSurjective B S hS q ∧
      representableEtale B S hS q ∧
      IsPullback (yoneda.map sR) (yoneda.map tR) q q ∧ q ≫ y = wo := by
  have hX := isAlgebraicSpace_quotient B S hS tR sR
  let q := quotientMap B S hS tR sR
  have hrep := relativelyRepresentable_quotientMap_of_isAlgebraicSpace
    B S hS tR sR hX
  have hqs := quotientMap_surjective_of_relativelyRepresentable B S hS tR sR
    hrep
  have hqe := quotientMap_etale_of_relativelyRepresentable B S hS tR sR hrep
  have hqk : IsPullback (yoneda.map sR) (yoneda.map tR) q q :=
    quotientMap_isPullback B S hS tR sR
  obtain ⟨y, hy⟩ := exists_hom_of_equalizes_atlas B S hS hX hT.isSheaf q hqs hqe wo (by
    apply (cancel_epi hqk.isoPullback.hom).mp
    rw [reassoc_of% hqk.isoPullback_hom_fst, reassoc_of% hqk.isoPullback_hom_snd]
    exact hwo)
  exact ⟨_, hX, q, y, hqs, hqe, hqk, hy⟩

/-- Let `T` be a quasi-compact and quasi-separated algebraic space. The quotient of a quasi-compact
étale equivalence relation over `T` on an affine object of finite presentation over `T` is of
finite presentation over `T`. -/
theorem exists_finitePresentation_quotient
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hT : IsAlgebraicSpace B S hS T)
    (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS T)
    {Wo Ro : BigFppfOver B S hS}
    (hWoAff : IsAffine ((BigFppfOver.toScheme B S hS).obj Wo))
    (sR tR : Ro ⟶ Wo)
    (hsE : Etale ((BigFppfOver.toScheme B S hS).map sR))
    (htE : Etale ((BigFppfOver.toScheme B S hS).map tR))
    (hjm : JointlyMono₂ ((Over.post (X := B.obj hS) B.inclusion).map sR)
      ((Over.post (X := B.obj hS) B.inclusion).map tR))
    (refl : Wo ⟶ Ro) (hrefl₁ : refl ≫ sR = 𝟙 Wo) (hrefl₂ : refl ≫ tR = 𝟙 Wo)
    (symm : Ro ⟶ Ro) (hsymm₁ : symm ≫ sR = tR) (hsymm₂ : symm ≫ tR = sR)
    (comp : pullback tR sR ⟶ Ro)
    (hcomp₁ : comp ≫ sR = pullback.fst tR sR ≫ sR)
    (hcomp₂ : comp ≫ tR = pullback.snd tR sR ≫ tR)
    (wo : yoneda.obj Wo ⟶ T)
    (hwo : yoneda.map sR ≫ wo = yoneda.map tR ≫ wo)
    (hwoFp : IsFinitePresentation B S hS wo)
    (hRoqc : IsQuasiCompactSpace B S hS (yoneda.obj Ro)) :
    ∃ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
      (_ : IsAlgebraicSpace B S hS X)
      (q : yoneda.obj Wo ⟶ X) (y : X ⟶ T),
      representableSurjective B S hS q ∧
      representableEtale B S hS q ∧
      IsPullback (yoneda.map sR) (yoneda.map tR) q q ∧ q ≫ y = wo ∧
      IsFinitePresentation B S hS y := by
  obtain ⟨X, hX, q, y, hqs, hqe, hqk, hqy⟩ :=
    exists_quotient_of_etaleEquivalenceRelation B S hS hT sR tR wo hwo
      (isEtaleEquivalenceRelation_of_witnesses B S hS sR tR hsE htE hjm
        refl hrefl₁ hrefl₂ symm hsymm₁ hsymm₂ comp hcomp₁ hcomp₂)
  refine ⟨X, hX, q, y, hqs, hqe, hqk, hqy, ?_, ?_, ?_⟩
  · exact isLocallyOfFinitePresentation_of_atlas B S hS hT hTqc hX q hqs hqe y
      (by rw [hqy]; exact hwoFp)
  · exact isQuasiCompact_of_isQuasiCompactSpace
      B S hS hT hTqs (isQuasiCompactSpace_of_affine_atlas B S hS hWoAff q hqs hqe) y
  · exact isQuasiSeparated_of_affine_atlas B S hS hT hX hWoAff q hqs hqe y sR tR
      hqk hRoqc

end AlgebraicGeometry.Space
