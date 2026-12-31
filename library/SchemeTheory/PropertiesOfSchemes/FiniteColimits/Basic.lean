/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteColimits/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Finite colimits of modules of finite presentation

## Main definitions

* `DCAG.QuasicoherentFiniteColimits.coprodPresentation`: the presentation of `M ⨿ N` given by
  presentations of `M` and `N`

## Main results

* `DCAG.QuasicoherentFiniteColimits.isFinitePresentation_coprod`: the coproduct of two modules of
  finite presentation on a site is of finite presentation.
* `DCAG.QuasicoherentFiniteColimits.isClosedUnderFiniteColimits_isFinitePresentation`: on a
  topological space, and so on a scheme, modules of finite presentation are closed under finite
  colimits.

## References

* [Stacks Project, Tag 01PJ](https://stacks.math.columbia.edu/tag/01PJ)
* [Stacks Project, Tag 0H96](https://stacks.math.columbia.edu/tag/0H96)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SheafOfModules

universe w v u v₂ u₂

namespace DCAG.QuasicoherentFiniteColimits

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The coproduct of two composites that are zero is zero. -/
theorem coprod_map_comp_eq_zero {P₁ B₁ Q₁ P₂ B₂ Q₂ : C} {f₁ : P₁ ⟶ B₁} {g₁ : B₁ ⟶ Q₁}
    {f₂ : P₂ ⟶ B₂} {g₂ : B₂ ⟶ Q₂} [HasBinaryCoproduct P₁ P₂]
    [HasBinaryCoproduct B₁ B₂] [HasBinaryCoproduct Q₁ Q₂] (h₁ : f₁ ≫ g₁ = 0) (h₂ : f₂ ≫ g₂ = 0) :
    coprod.map f₁ f₂ ≫ coprod.map g₁ g₂ = 0 := by
  apply coprod.hom_ext <;> simp [h₁, h₂]

/-- The coproduct of two cokernels is a cokernel. -/
noncomputable def isColimitCokernelCoforkCoprodMap {P₁ B₁ Q₁ P₂ B₂ Q₂ : C} {f₁ : P₁ ⟶ B₁}
    {g₁ : B₁ ⟶ Q₁} {f₂ : P₂ ⟶ B₂} {g₂ : B₂ ⟶ Q₂} {h₁ : f₁ ≫ g₁ = 0} {h₂ : f₂ ≫ g₂ = 0}
    [HasBinaryCoproduct P₁ P₂] [HasBinaryCoproduct B₁ B₂] [HasBinaryCoproduct Q₁ Q₂]
    (c₁ : IsColimit (CokernelCofork.ofπ g₁ h₁)) (c₂ : IsColimit (CokernelCofork.ofπ g₂ h₂)) :
    IsColimit (CokernelCofork.ofπ (f := coprod.map f₁ f₂) (coprod.map g₁ g₂)
      (coprod_map_comp_eq_zero h₁ h₂)) := by
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {T} t ht ↦ coprod.desc
      (c₁.desc (CokernelCofork.ofπ (coprod.inl ≫ t) ?_))
      (c₂.desc (CokernelCofork.ofπ (coprod.inr ≫ t) ?_))) ?_ ?_
  · simpa using (coprod.inl : P₁ ⟶ P₁ ⨿ P₂) ≫= ht
  · simpa using (coprod.inr : P₂ ⟶ P₁ ⨿ P₂) ≫= ht
  · intro T t ht
    simp only [coprod.map_desc]
    refine coprod.hom_ext ?_ ?_
    · simp only [coprod.inl_desc]
      exact c₁.fac (CokernelCofork.ofπ (coprod.inl ≫ t) _) WalkingParallelPair.one
    · simp only [coprod.inr_desc]
      exact c₂.fac (CokernelCofork.ofπ (coprod.inr ≫ t) _) WalkingParallelPair.one
  · intro T t ht m hm
    refine coprod.hom_ext ?_ ?_
    · simp only [coprod.inl_desc]
      refine Cofork.IsColimit.hom_ext c₁ ?_
      refine Eq.trans ?_ (c₁.fac (CokernelCofork.ofπ (coprod.inl ≫ t) _)
        WalkingParallelPair.one).symm
      simpa using (coprod.inl : B₁ ⟶ B₁ ⨿ B₂) ≫= hm
    · simp only [coprod.inr_desc]
      refine Cofork.IsColimit.hom_ext c₂ ?_
      refine Eq.trans ?_ (c₂.fac (CokernelCofork.ofπ (coprod.inr ≫ t) _)
        WalkingParallelPair.one).symm
      simpa using (coprod.inr : B₂ ⟶ B₁ ⨿ B₂) ≫= hm

/-- The coproduct of two composites that are zero is zero, also when the coproducts of the sources
and of the middle terms are replaced by isomorphic objects. -/
theorem coprod_map_comp_eq_zero_of_iso {P₁ B₁ Q₁ P₂ B₂ Q₂ P B : C} {f₁ : P₁ ⟶ B₁} {g₁ : B₁ ⟶ Q₁}
    {f₂ : P₂ ⟶ B₂} {g₂ : B₂ ⟶ Q₂} [HasBinaryCoproduct P₁ P₂] [HasBinaryCoproduct B₁ B₂]
    [HasBinaryCoproduct Q₁ Q₂] (e : P₁ ⨿ P₂ ≅ P) (d : B₁ ⨿ B₂ ≅ B) (h₁ : f₁ ≫ g₁ = 0)
    (h₂ : f₂ ≫ g₂ = 0) :
    (e.inv ≫ coprod.map f₁ f₂ ≫ d.hom) ≫ d.inv ≫ coprod.map g₁ g₂ = 0 := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [coprod_map_comp_eq_zero h₁ h₂, comp_zero]

/-- The coproduct of two cokernels is a cokernel, also when the coproducts of the sources and of the
middle terms are replaced by isomorphic objects. -/
noncomputable def isColimitCokernelCoforkCoprodMapOfIso {P₁ B₁ Q₁ P₂ B₂ Q₂ P B : C} {f₁ : P₁ ⟶ B₁}
    {g₁ : B₁ ⟶ Q₁} {f₂ : P₂ ⟶ B₂} {g₂ : B₂ ⟶ Q₂} {h₁ : f₁ ≫ g₁ = 0} {h₂ : f₂ ≫ g₂ = 0}
    [HasBinaryCoproduct P₁ P₂] [HasBinaryCoproduct B₁ B₂] [HasBinaryCoproduct Q₁ Q₂]
    (c₁ : IsColimit (CokernelCofork.ofπ g₁ h₁)) (c₂ : IsColimit (CokernelCofork.ofπ g₂ h₂))
    (e : P₁ ⨿ P₂ ≅ P) (d : B₁ ⨿ B₂ ≅ B) :
    IsColimit (CokernelCofork.ofπ (f := e.inv ≫ coprod.map f₁ f₂ ≫ d.hom)
      (d.inv ≫ coprod.map g₁ g₂) (coprod_map_comp_eq_zero_of_iso e d h₁ h₂)) :=
  CokernelCofork.isColimitOfIsColimitOfIff (isColimitCokernelCoforkCoprodMap c₁ c₂)
    (e.inv ≫ coprod.map f₁ f₂ ≫ d.hom) d.symm fun W φ ↦ by
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      exact ⟨fun h ↦ by rw [h, comp_zero], fun h ↦ (cancel_epi e.inv).1 (by simpa using h)⟩

end General

section Presentations

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The map from the free module on the generators of `M` and `N` to `M ⨿ N`. -/
noncomputable def coprodPresentationπ {M N : SheafOfModules.{w} R}
    (P : M.Presentation) (Q : N.Presentation) :
    free (R := R) (P.generators.I ⊕ Q.generators.I) ⟶ M ⨿ N :=
  (freeSumIso P.generators.I Q.generators.I).inv ≫ coprod.map P.generators.π Q.generators.π

/-- The map from the free module on the relations of `M` and `N` to that on the generators. -/
noncomputable def coprodPresentationRel {M N : SheafOfModules.{w} R}
    (P : M.Presentation) (Q : N.Presentation) :
    free (R := R) (P.relations.I ⊕ Q.relations.I) ⟶
      free (R := R) (P.generators.I ⊕ Q.generators.I) :=
  (freeSumIso P.relations.I Q.relations.I).inv ≫
    coprod.map ((freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π)
      ((freeHomEquiv _).symm Q.relations.s ≫ kernel.ι Q.generators.π) ≫
    (freeSumIso P.generators.I Q.generators.I).hom

/-- The composite of `coprodPresentationRel` and `coprodPresentationπ` is zero. -/
theorem coprodPresentationRel_comp_π {M N : SheafOfModules.{w} R}
    (P : M.Presentation) (Q : N.Presentation) :
    coprodPresentationRel P Q ≫ coprodPresentationπ P Q = 0 :=
  coprod_map_comp_eq_zero_of_iso _ _ (by simp) (by simp)

/-- The presentation of `M ⨿ N` given by presentations of `M` and `N`: its generators and relations
are those of the two together. -/
noncomputable def coprodPresentation {M N : SheafOfModules.{w} R}
    (P : M.Presentation) (Q : N.Presentation) : (M ⨿ N).Presentation :=
  presentationOfIsCokernelFree (coprodPresentationRel P Q) (coprodPresentationπ P Q)
    (coprodPresentationRel_comp_π P Q)
    (isColimitCokernelCoforkCoprodMapOfIso P.isColimit Q.isColimit
      (freeSumIso P.relations.I Q.relations.I) (freeSumIso P.generators.I Q.generators.I))

/-- The presentation of `M ⨿ N` given by finite presentations is finite. -/
instance coprodPresentation_isFinite {M N : SheafOfModules.{w} R}
    (P : M.Presentation) (Q : N.Presentation) [P.IsFinite] [Q.IsFinite] :
    (coprodPresentation P Q).IsFinite := by
  have hg₁ : Finite P.generators.I := GeneratingSections.IsFiniteType.finite
  have hg₂ : Finite Q.generators.I := GeneratingSections.IsFiniteType.finite
  have hr₁ : Finite P.relations.I := GeneratingSections.IsFiniteType.finite
  have hr₂ : Finite Q.relations.I := GeneratingSections.IsFiniteType.finite
  exact ⟨⟨inferInstanceAs (Finite (P.generators.I ⊕ Q.generators.I))⟩,
    ⟨inferInstanceAs (Finite (P.relations.I ⊕ Q.relations.I))⟩⟩

/-- The image of a finite presentation under a functor that preserves colimits and the unit is
finite. -/
theorem presentation_map_isFinite {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{w}} [HasSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (P : M.Presentation) [P.IsFinite]
    (T : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S) [PreservesColimitsOfSize.{w, w} T]
    (η : SheafOfModules.unit S ≅ T.obj (SheafOfModules.unit R)) :
    (P.map T η).IsFinite := by
  have hg : Finite P.generators.I := GeneratingSections.IsFiniteType.finite
  have hr : Finite P.relations.I := GeneratingSections.IsFiniteType.finite
  exact ⟨⟨by simpa only [Presentation.map_generators_I] using hg⟩,
    ⟨by simpa only [Presentation.map_relations_I] using hr⟩⟩

end Presentations

section Locality

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A module with a finite presentation is of finite presentation. -/
theorem isFinitePresentation_of_presentation {M : SheafOfModules.{w} R}
    (P : M.Presentation) [P.IsFinite] : M.IsFinitePresentation := by
  refine IsFinitePresentation.mk ⟨P.quasicoherentData, ?_⟩
  refine QuasicoherentData.IsFinitePresentation.mk ?_
  intro x
  change C at x
  dsimp only [Presentation.quasicoherentData]
  exact presentation_map_isFinite P (T := pushforward (𝟙 (R.over x))) (η := Iso.refl _)

/-- A finite free module is of finite presentation. -/
instance isFinitePresentation_free (I : Type w) [Finite I] :
    (free (R := R) I).IsFinitePresentation :=
  isFinitePresentation_of_presentation (DCAG.SheafOfModules.Site.freePresentation I)

/-- If `M` and `N` have finite presentations over `U`, then so has `M ⨿ N`. -/
theorem exists_finitePresentation_coprod_over (M N : SheafOfModules.{w} R) (U : C)
    (P : (M.over U).Presentation) [P.IsFinite] (Q : (N.over U).Presentation) [Q.IsFinite] :
    ∃ S : ((M ⨿ N).over U).Presentation, S.IsFinite := by
  let T := overFunctor R U
  let _ : PreservesFiniteColimits T :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U
  exact ⟨(coprodPresentation P Q).ofIsIso (PreservesColimitPair.iso T M N).hom, inferInstance⟩

/-- For `M` and `N` of finite presentation, the objects over which `M ⨿ N` has a finite presentation
cover the final object. -/
theorem coversTop_finitePresentation_coprod (M N : SheafOfModules.{w} R)
    [M.IsFinitePresentation] [N.IsFinitePresentation] :
    J.CoversTop (Subtype.val :
      { U : C // ∃ S : ((M ⨿ N).over U).Presentation, S.IsFinite } → C) := by
  classical
  obtain ⟨qM, hqM⟩ := IsFinitePresentation.exists_quasicoherentData M
  obtain ⟨qN, hqN⟩ := IsFinitePresentation.exists_quasicoherentData N
  intro Y
  apply J.transitive (qM.coversTop Y)
  intro V f hf
  obtain ⟨i, ⟨c⟩⟩ := (Sieve.mem_ofObjects_iff _ f).1 hf
  have _ : (qM.presentation i).IsFinite := hqM.isFinite_presentation i
  obtain ⟨PV, hPV⟩ := DCAG.SheafOfModules.LocalCokernel.exists_finitePresentation_overMap
    M c (qM.presentation i)
  refine J.superset_covering ?_ (qN.coversTop V)
  intro W g hg
  obtain ⟨j, ⟨d⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg
  have _ : (qN.presentation j).IsFinite := hqN.isFinite_presentation j
  obtain ⟨QW, hQW⟩ := DCAG.SheafOfModules.LocalCokernel.exists_finitePresentation_overMap
    N d (qN.presentation j)
  obtain ⟨PW, hPW⟩ := DCAG.SheafOfModules.LocalCokernel.exists_finitePresentation_overMap
    M g PV
  exact (Sieve.mem_ofObjects_iff _ _).2
    ⟨⟨W, exists_finitePresentation_coprod_over M N W PW QW⟩, ⟨𝟙 W⟩⟩

/-- The coproduct of two modules of finite presentation is of finite presentation. -/
instance isFinitePresentation_coprod (M N : SheafOfModules.{w} R)
    [M.IsFinitePresentation] [N.IsFinitePresentation] : (M ⨿ N).IsFinitePresentation := by
  classical
  exact IsFinitePresentation.mk
    ⟨{ I := { U : C // ∃ S : ((M ⨿ N).over U).Presentation, S.IsFinite }
       X := Subtype.val
       coversTop := coversTop_finitePresentation_coprod M N
       presentation := fun i ↦ i.2.choose },
     QuasicoherentData.IsFinitePresentation.mk fun i ↦ i.2.choose_spec⟩

end Locality

section Space

open TopologicalSpace

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The zero module is of finite presentation. -/
instance containsZero_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).ContainsZero := by
  refine ⟨cokernel (𝟙 (free (R := R) PUnit.{u + 1})), ?_, ?_⟩
  · exact CokernelCofork.IsColimit.isZero_of_epi
      (colimit.isColimit (parallelPair (𝟙 (free (R := R) PUnit.{u + 1})) 0))
  · exact DCAG.SheafOfModules.isFinitePresentation_cokernel (𝟙 _)

/-- Modules of finite presentation are closed under binary coproducts. -/
instance isClosedUnderBinaryCoproducts_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).IsClosedUnderBinaryCoproducts := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro Z ⟨F, hF⟩
  have h₁ : (F.obj ⟨WalkingPair.left⟩).IsFinitePresentation := hF _
  have h₂ : (F.obj ⟨WalkingPair.right⟩).IsFinitePresentation := hF _
  exact (SheafOfModules.isFinitePresentation R).prop_of_iso
    (HasColimit.isoOfNatIso (diagramIsoPair F)).symm
    (isFinitePresentation_coprod (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩))

/-- Modules of finite presentation are closed under coequalizers. -/
instance isClosedUnderCoequalizers_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).IsClosedUnderColimitsOfShape
      WalkingParallelPair := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro Z ⟨F, hF⟩
  have h₀ : (F.obj WalkingParallelPair.zero).IsFinitePresentation := hF _
  have h₁ : (F.obj WalkingParallelPair.one).IsFinitePresentation := hF _
  have hfp : (cokernel (F.map WalkingParallelPairHom.left -
      F.map WalkingParallelPairHom.right)).IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_cokernel _
  refine (SheafOfModules.isFinitePresentation R).prop_of_iso ?_ hfp
  refine (IsColimit.coconePointUniqueUpToIso
    (Preadditive.isColimitCokernelCoforkOfCofork (colimit.isColimit (parallelPair
      (F.map WalkingParallelPairHom.left) (F.map WalkingParallelPairHom.right))))
    (colimit.isColimit (parallelPair (F.map WalkingParallelPairHom.left -
      F.map WalkingParallelPairHom.right) 0))).symm.trans ?_
  exact (HasColimit.isoOfNatIso (diagramIsoParallelPair F)).symm

/-- Modules of finite presentation are closed under finite coproducts. -/
instance isClosedUnderFiniteCoproducts_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

/-- Modules of finite presentation on a topological space are closed under finite colimits ([Stacks,
Tag 01PJ] (1)). -/
instance isClosedUnderFiniteColimits_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).IsClosedUnderFiniteColimits := by
  have hA : HasColimitsOfShape WalkingParallelPair (SheafOfModules.{u} R) := inferInstance
  have h₁ : PreservesFiniteCoproducts (SheafOfModules.isFinitePresentation R).ι :=
    ⟨fun _ ↦ PreservesFiniteCoproducts.of_preserves_binary_and_initial _ _⟩
  have h₂ : HasFiniteColimits (SheafOfModules.isFinitePresentation R).FullSubcategory :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  have h₃ : PreservesFiniteColimits (SheafOfModules.isFinitePresentation R).ι :=
    preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts _
  exact ⟨fun _ _ _ ↦ (SheafOfModules.isFinitePresentation R)
    |>.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι _⟩

end Space

section Scheme

/-- Modules of finite presentation on a scheme are closed under finite colimits. -/
instance isClosedUnderFiniteColimits_scheme (X : AlgebraicGeometry.Scheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderFiniteColimits :=
  isClosedUnderFiniteColimits_isFinitePresentation

end Scheme

end DCAG.QuasicoherentFiniteColimits
