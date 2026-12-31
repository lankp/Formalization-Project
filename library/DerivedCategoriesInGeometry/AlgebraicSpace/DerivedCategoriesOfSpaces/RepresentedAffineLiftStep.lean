/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedAffineLiftStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationAffineRepresented
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedPerfectConverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.AffineSupportedLiftHom
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion

/-!
# Lifting along an open of an affine represented algebraic space

Let `V₀` be an object of the big fppf site over `S` with affine underlying scheme, `O ⊆ V₀` a
quasi-compact open and `Z ⊆ V₀` closed with quasi-compact complement.  A morphism from a perfect
object `P` on `h_O` supported over `Z` to the restriction of an object `G` of `D_QCoh(𝒪_{h_{V₀}})`
gives a morphism to `G` from a perfect object on `h_{V₀}` that restricts to `P ⊕ P[1]`.

## Main results

* `CategoryTheory.exists_biprod_shift_iso_comp_map_eq`
* `AlgebraicGeometry.Space.exists_representedDerivedAssociatedModule_map_eq`
* `AlgebraicGeometry.Space.exists_represented_supported_lift_biprod_shift_hom`

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
* [Stacks Project, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

/-- Let `ε : D₀ ⥤ D` and `ε' : D₀' ⥤ D'` be functors, `ε'` additive and commuting with the shift,
with an isomorphism `σ : R₀ ⋙ ε' ≅ ε ⋙ R` for functors `R₀ : D₀ ⥤ D₀'` and `R : D ⥤ D'`.  Let `ε'F₀
≅ P` and `εG₀ ≅ G`, let `α : P ⟶ R G` be the image of `α₀ : F₀ ⟶ R₀ G₀`, and let `c₀ : F₀ ⊕ F₀[1] ≅
R₀ Q₀` and `b₀ : Q₀ ⟶ G₀` satisfy `c₀ ≫ R₀ b₀ = pr₁ ≫ α₀`.  Then there is `c : P ⊕ P[1] ≅ R (ε Q₀)`
with `c ≫ R b = pr₁ ≫ α`, where `b` is the composite of `ε b₀` and `εG₀ ≅ G`. -/
theorem exists_biprod_shift_iso_comp_map_eq {D₀ D₀' D D' : Type*} [Category D₀] [Category D₀']
    [Category D] [Category D'] [Preadditive D₀'] [Preadditive D'] [hD₀' : HasBinaryBiproducts D₀']
    [hD' : HasBinaryBiproducts D'] [HasShift D₀' ℤ] [HasShift D' ℤ]
    (ε : D₀ ⥤ D) (ε' : D₀' ⥤ D') [ε'.Additive] [hε' : ε'.CommShift ℤ] (R₀ : D₀ ⥤ D₀') (R : D ⥤ D')
    (σ : R₀ ⋙ ε' ≅ ε ⋙ R) {P : D'} {G : D} {F₀ : D₀'} {G₀ Q₀ : D₀}
    (eP : ε'.obj F₀ ≅ P) (eG : ε.obj G₀ ≅ G) (α : P ⟶ R.obj G) (α₀ : F₀ ⟶ R₀.obj G₀)
    (hα : ε'.map α₀ = eP.hom ≫ α ≫ R.map eG.inv ≫ σ.inv.app G₀)
    (c₀ : F₀ ⊞ F₀⟦(1 : ℤ)⟧ ≅ R₀.obj Q₀) (b₀ : Q₀ ⟶ G₀)
    (hc₀ : c₀.hom ≫ R₀.map b₀ = biprod.fst ≫ α₀) :
    ∃ c : P ⊞ P⟦(1 : ℤ)⟧ ≅ R.obj (ε.obj Q₀),
      c.hom ≫ R.map (ε.map b₀ ≫ eG.hom) = biprod.fst ≫ α := by
  have : PreservesBinaryBiproducts ε' := preservesBinaryBiproducts_of_preservesBiproducts ε'
  refine ⟨biprod.mapIso eP.symm ((shiftFunctor D' (1 : ℤ)).mapIso eP.symm) ≪≫
    biprod.mapIso (Iso.refl _) ((ε'.commShiftIso (1 : ℤ)).app F₀).symm ≪≫
    (ε'.mapBiprod _ _).symm ≪≫ ε'.mapIso c₀ ≪≫ σ.app Q₀, ?_⟩
  have hσ : σ.hom.app Q₀ ≫ R.map (ε.map b₀) = ε'.map (R₀.map b₀) ≫ σ.hom.app G₀ :=
    (σ.hom.naturality b₀).symm
  have hc : ε'.map c₀.hom ≫ ε'.map (R₀.map b₀) = ε'.map biprod.fst ≫ ε'.map α₀ := by
    rw [← Functor.map_comp, hc₀, Functor.map_comp]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.map_comp]
  rw [reassoc_of% hσ, reassoc_of% hc, hα]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id, Functor.map_id,
    ← Functor.map_comp, Category.comp_id]
  have h₁ : biprod.desc (ε'.map biprod.inl) (ε'.map biprod.inr) ≫
      ε'.map (biprod.fst : F₀ ⊞ F₀⟦(1 : ℤ)⟧ ⟶ F₀) = biprod.fst := by
    ext <;> simp [← Functor.map_comp]
  rw [Iso.symm_hom, Functor.mapBiprod_inv, reassoc_of% h₁]
  simp

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived category of sheaves of modules on a scheme has binary biproducts. -/
theorem hasBinaryBiproducts_derivedCategory_modules (X : Scheme.{u}) :
    HasBinaryBiproducts (DerivedCategory X.Modules) :=
  inferInstance

attribute [local instance] SmallEtale.preservesFiniteLimits_associatedModule

attribute [local instance 10000] SmallEtale.hasSheafify_smallEtale
  SmallEtale.wEqualsLocallyBijective_smallEtale smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

/-- The functor `ε^*` of a represented algebraic space is additive. -/
instance additive_representedDerivedAssociatedModule (T : BigFppfOver B S hS) :
    (representedDerivedAssociatedModule B S hS T).Additive :=
  inferInstanceAs ((representedAssociatedModule B S hS T
    (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategory).Additive

/-- The functor `ε^*` of a represented algebraic space commutes with the shift. -/
noncomputable instance commShift_representedDerivedAssociatedModule (T : BigFppfOver B S hS) :
    (representedDerivedAssociatedModule B S hS T).CommShift ℤ :=
  inferInstanceAs (((representedAssociatedModule B S hS T
    (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategory).CommShift ℤ)

section Full

variable (T : BigFppfOver B S hS)

/-- If a functor is surjective on the morphisms from `X` to `Y`, then so is every isomorphic
functor. -/
private theorem exists_map_eq_of_natIso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (e : F ≅ G) {X Y : C} (h : ∀ f : F.obj X ⟶ F.obj Y, ∃ g : X ⟶ Y, F.map g = f)
    (f : G.obj X ⟶ G.obj Y) : ∃ g : X ⟶ Y, G.map g = f := by
  obtain ⟨g, hg⟩ := h (e.hom.app X ≫ f ≫ e.inv.app Y)
  refine ⟨g, ?_⟩
  rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, hg, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- The functor `ε^*` is full on objects with quasi-coherent cohomology. -/
theorem exists_representedDerivedAssociatedModule_map_eq
    (ω ω' : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hω : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj ω).IsQuasicoherent)
    (hω' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj ω').IsQuasicoherent)
    (f : (representedDerivedAssociatedModule B S hS T).obj ω ⟶
      (representedDerivedAssociatedModule B S hS T).obj ω') :
    ∃ g : ω ⟶ ω', (representedDerivedAssociatedModule B S hS T).map g = f := by
  have := _root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence.{u + 1}
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let A := _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let E := A ⋙ (representedSmallEtaleModuleEquivalence B S hS T).functor
  have : E.Additive :=
    additive_representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)
  have : PreservesFiniteLimits E :=
    preservesFiniteLimits_representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)
  have : PreservesFiniteColimits E :=
    preservesFiniteColimits_representedAssociatedModule B S hS T
      (isAlgebraicSpace_yoneda B S hS T)
  refine exists_map_eq_of_natIso (DCAG.DerivedFunctor.mapDerivedCategoryCompIso A
    (representedSmallEtaleModuleEquivalence B S hS T).functor) (fun f ↦ ?_) f
  obtain ⟨f₂, hf₂⟩ := (representedDerivedModuleEquivalence B S hS T).functor.map_surjective f
  let P := DerivedCategoryB.derivedCategoryB (_root_.AlgebraicGeometry.SmallEtale.qcohOnSite
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
  let F := _root_.AlgebraicGeometry.SmallEtale.derivedAssociatedModule.{u + 1}
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let f₃ : F.obj ⟨ω, hω⟩ ⟶ F.obj ⟨ω', hω'⟩ := (ObjectProperty.fullyFaithfulι P).preimage f₂
  obtain ⟨g, hg⟩ := F.map_surjective f₃
  have h₂ : A.mapDerivedCategory.map g.hom = f₂ := (congrArg P.ι.map hg).trans
    ((ObjectProperty.fullyFaithfulι P).map_preimage (X := F.obj ⟨ω, hω⟩) (Y := F.obj ⟨ω', hω'⟩) f₂)
  exact ⟨g.hom, (congrArg (representedDerivedModuleEquivalence B S hS T).functor.map h₂).trans hf₂⟩

end Full

section Support

attribute [local instance] pointTopology

variable (T : BigFppfOver B S hS)

/-- Let `K` have quasi-coherent cohomology.  If `ε^*K` is supported over `Z`, then `K` is supported
on `Z`. -/
theorem cohomologySupportedOn_of_representedDerivedAssociatedModule
    (K : DerivedCategory.{u + 1} ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent)
    (Z : Set ((BigFppfOver.toScheme B S hS).obj T))
    (h : CohomologySupportedOn B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)
      ((pointsEquivScheme B S hS T) ⁻¹' Z) ((representedDerivedAssociatedModule B S hS T).obj K)) :
    AlgebraicGeometry.CohomologySupportedOn
      ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf Z K := by
  intro i x hx
  by_contra hne
  have hp := (mem_supportOfSheaf_homology_representedDerivedAssociatedModule_iff B S hS T K i (hK i)
    ((schemePointsHomeomorph B S hS T).symm x)).2 (by rwa [Homeomorph.apply_symm_apply])
  have hz : schemePointsHomeomorph B S hS T ((schemePointsHomeomorph B S hS T).symm x) ∈ Z :=
    h i hp
  rw [Homeomorph.apply_symm_apply] at hz
  exact hx hz

/-- Let `K` have quasi-coherent cohomology.  If `K` is supported on `Z`, then `ε^*K` is supported
over `Z`. -/
theorem cohomologySupportedOn_representedDerivedAssociatedModule
    (K : DerivedCategory.{u + 1} ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent)
    (Z : Set ((BigFppfOver.toScheme B S hS).obj T))
    (h : AlgebraicGeometry.CohomologySupportedOn
      ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf Z K) :
    CohomologySupportedOn B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)
      ((pointsEquivScheme B S hS T) ⁻¹' Z)
      ((representedDerivedAssociatedModule B S hS T).obj K) := by
  intro i p hp
  rw [mem_supportOfSheaf_homology_representedDerivedAssociatedModule_iff B S hS T K i (hK i)] at hp
  exact not_not.1 fun hpZ ↦ hp (h i _ hpZ)

end Support

section Step

variable (V₀ : BigFppfOver B S hS) (O : ((BigFppfOver.toScheme B S hS).obj V₀).Opens)

/-- The morphism `h_O ⟶ h_{V₀}` for an open `O` of `V₀` is étale. -/
theorem isEtale_representedSpaceMap_openIncl :
    IsEtale B S hS (representedSpaceMap B S hS (openSiteObjectHom B S hS V₀ O)).hom :=
  (isEtale_iff_presheaf_of_yoneda B S hS _).2
    ((presheaf_yoneda_map_etale_iff B S hS (openSiteObjectHom B S hS V₀ O)).2
      (inferInstanceAs (Etale O.ι)))


attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- A perfect object on the open `O` of the affine scheme `V₀`, supported on the preimage of `Z`,
comes from a perfect object of the derived category of the scheme `O` that is supported on `O ∩ Z`.
-/
private theorem exists_isPerfect_cohomologySupportedOn_iso
    (Z : Set ((BigFppfOver.toScheme B S hS).obj V₀))
    (P : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
      (isAlgebraicSpace_yoneda B S hS _)))
    (hP : (smallEtaleRingedSite B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
      (isAlgebraicSpace_yoneda B S hS _)).IsPerfect P)
    (hPZ : CohomologySupportedOn B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
      (isAlgebraicSpace_yoneda B S hS _)
      (pointsMap B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
        (yoneda.map (openSiteObjectHom B S hS V₀ O)) ⁻¹'
        ((pointsEquivScheme B S hS V₀) ⁻¹' Z)) P) :
    ∃ F₀ : DerivedCategory ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS V₀ O)).Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj F₀).IsQuasicoherent) ∧
      Nonempty ((representedDerivedAssociatedModule B S hS (openSiteObject B S hS V₀ O)).obj F₀ ≅ P)
        ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfect
        (X := ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS V₀ O)).toRingedSpace) F₀ ∧
      AlgebraicGeometry.CohomologySupportedOn O.toScheme.ringCatSheaf
        (((BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS V₀ O)) ⁻¹' Z) F₀ := by
  have hPq := derivedCategoryB_of_isPseudoCoherent B S hS
    (yoneda.obj (openSiteObject B S hS V₀ O)) (isAlgebraicSpace_yoneda B S hS _) P
    (RingedSite.isPseudoCoherent_of_isPerfect_general _ hP)
  obtain ⟨F₀, hF₀, ⟨eP⟩⟩ :=
    exists_representedDerivedAssociatedModule_iso B S hS (openSiteObject B S hS V₀ O) P hPq
  refine ⟨F₀, hF₀, ⟨eP⟩, isPerfect_of_isPerfect_representedDerivedAssociatedModule B S hS
    (openSiteObject B S hS V₀ O) F₀ hF₀
    (let ⟨E, hE, ⟨i⟩⟩ := hP; ⟨E, hE, ⟨i ≪≫ eP.symm⟩⟩), ?_⟩
  refine cohomologySupportedOn_of_representedDerivedAssociatedModule B S hS
    (openSiteObject B S hS V₀ O) F₀ hF₀ _ fun i p hp ↦ ?_
  have := hPZ i ((supportOfSheaf_eq_of_iso B S hS
    ⟨yoneda.obj (openSiteObject B S hS V₀ O), isAlgebraicSpace_yoneda B S hS _⟩
    ((DerivedCategory.homologyFunctor _ i).mapIso eP)).le hp)
  change (BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS V₀ O)
    (pointsEquivScheme B S hS _ p) ∈ Z
  rwa [← pointsEquivScheme_pointsMap_yoneda]

/-- Let `V₀` have affine underlying scheme, `O ⊆ V₀` a quasi-compact open with inclusion `ι`,
and `Z ⊆ V₀` closed with quasi-compact complement. For a perfect `P` on `h_O` supported over
`Z`, an object `G` of `D_QCoh(𝒪_{h_{V₀}})` and `α : P ⟶ ι^*G`, there are a perfect `Q` on
`h_{V₀}` supported over `Z`, an isomorphism `c : P ⊕ P[1] ≅ ι^*Q` and `b : Q ⟶ G` with
`c ≫ ι^*b = pr₁ ≫ α`. -/
theorem exists_represented_supported_lift_biprod_shift_hom
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (hO : IsCompact (O : Set ((BigFppfOver.toScheme B S hS).obj V₀)))
    (Z : Set ((BigFppfOver.toScheme B S hS).obj V₀)) (hZ : IsClosed Z) (hZc : IsCompact Zᶜ)
    (P : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
      (isAlgebraicSpace_yoneda B S hS _)))
    (hP : (smallEtaleRingedSite B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
      (isAlgebraicSpace_yoneda B S hS _)).IsPerfect P)
    (hPZ : CohomologySupportedOn B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
      (isAlgebraicSpace_yoneda B S hS _)
      (pointsMap B S hS (yoneda.obj (openSiteObject B S hS V₀ O))
        (yoneda.map (openSiteObjectHom B S hS V₀ O)) ⁻¹'
        ((pointsEquivScheme B S hS V₀) ⁻¹' Z)) P)
    (G : DerivedCategory
      (Modules.{u, u} B S hS (yoneda.obj V₀) (isAlgebraicSpace_yoneda B S hS V₀)))
    (hG : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj V₀)
          (isAlgebraicSpace_yoneda B S hS V₀)).O))) G)
    (α : P ⟶ (representedDerivedPullback B S hS (openSiteObjectHom B S hS V₀ O)
      (isEtale_representedSpaceMap_openIncl B S hS V₀ O)).obj G) :
    ∃ Q : DerivedCategory
        (Modules.{u, u} B S hS (yoneda.obj V₀) (isAlgebraicSpace_yoneda B S hS V₀)),
      (smallEtaleRingedSite B S hS (yoneda.obj V₀)
        (isAlgebraicSpace_yoneda B S hS V₀)).IsPerfect Q ∧
      CohomologySupportedOn B S hS (yoneda.obj V₀) (isAlgebraicSpace_yoneda B S hS V₀)
        ((pointsEquivScheme B S hS V₀) ⁻¹' Z) Q ∧
      ∃ (c : P ⊞ P⟦(1 : ℤ)⟧ ≅ (representedDerivedPullback B S hS (openSiteObjectHom B S hS V₀ O)
          (isEtale_representedSpaceMap_openIncl B S hS V₀ O)).obj Q) (b : Q ⟶ G),
        c.hom ≫ (representedDerivedPullback B S hS (openSiteObjectHom B S hS V₀ O)
          (isEtale_representedSpaceMap_openIncl B S hS V₀ O)).map b = biprod.fst ≫ α := by
  let ι := openSiteObjectHom B S hS V₀ O
  let hι := isEtale_representedSpaceMap_openIncl B S hS V₀ O
  have : Flat ((BigFppfOver.toScheme B S hS).map ι) := inferInstanceAs (Flat O.ι)
  obtain ⟨G₀, hG₀, ⟨eG⟩⟩ := exists_representedDerivedAssociatedModule_iso B S hS V₀ G hG
  obtain ⟨F₀, hF₀, ⟨eP⟩, hF₀perf, hF₀Z⟩ :=
    exists_isPerfect_cohomologySupportedOn_iso B S hS V₀ O Z P hP hPZ
  let ε := representedDerivedAssociatedModule B S hS V₀
  let ε' := representedDerivedAssociatedModule B S hS (openSiteObject B S hS V₀ O)
  let R₀ := DCAG.Duality.OpenImmersion.derivedRestrict O.ι
  let Rι := representedDerivedPullback B S hS ι hι
  let σ : R₀ ⋙ ε' ≅ ε ⋙ Rι :=
    Functor.isoWhiskerRight (Scheme.Modules.derivedRestrictIsoDerivedPullback O.ι) ε' ≪≫
      (representedDerivedAssociatedModulePullbackIso B S hS ι hι).symm
  have hRG₀ := DCAG.DerivedQCoh.OpenLift.isQuasicoherent_homology_derivedRestrict O G₀ hG₀
  obtain ⟨α₀, hα₀⟩ := exists_representedDerivedAssociatedModule_map_eq B S hS
    (openSiteObject B S hS V₀ O) F₀ (R₀.obj G₀)
    hF₀ hRG₀ (eP.hom ≫ α ≫ Rι.map eG.inv ≫ σ.inv.app G₀)
  obtain ⟨Q₀, hQ₀, hQ₀Z, c₀, b₀, hc₀⟩ :=
    DCAG.DerivedQCoh.OpenLift.exists_supported_lift_biprod_shift_hom_of_isAffine _ Z hZ hZc O hO
      F₀ hF₀perf hF₀Z G₀ hG₀ α₀
  obtain ⟨c, hc⟩ := CategoryTheory.exists_biprod_shift_iso_comp_map_eq
    (hD₀' := hasBinaryBiproducts_derivedCategory_modules
      ((BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS V₀ O)))
    (hε' := commShift_representedDerivedAssociatedModule B S hS (openSiteObject B S hS V₀ O)) ε
    (representedDerivedAssociatedModule B S hS (openSiteObject B S hS V₀ O)) R₀ Rι σ eP eG α α₀
    hα₀ c₀ b₀ hc₀
  exact ⟨ε.obj Q₀, isPerfect_representedDerivedAssociatedModule B S hS V₀ Q₀ hQ₀,
    cohomologySupportedOn_representedDerivedAssociatedModule B S hS V₀ Q₀
      (PerfectApproximation.isQuasicoherent_homology_of_isPerfect _ Q₀ hQ₀) Z hQ₀Z,
    c, ε.map b₀ ≫ eG.hom, hc⟩

end Step

end AlgebraicGeometry.Space
