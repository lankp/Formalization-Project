/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InvertibleRankOneEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.ModulesOnSites.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteSheafTensor

/-!
# Locally free modules of rank one on an essentially small site

## Main results

* `AlgebraicGeometry.RingedSite.isInvertible_of_isFiniteLocallyFreeOfRank_one_of_essentiallySmall`:
  a locally free module of rank one on an essentially small ringed site is invertible.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u₁ v₁ t

namespace AlgebraicGeometry.RingedSite

/-! ### One element coproduct cofans -/

section Cofan

variable {D : Type*} [Category* D]

/-- If `M` is the direct sum of a family with one member `A`, then `A ⟶ M` is an isomorphism. -/
private lemma isIso_cofanInj_of_isColimit {A M : D} (ι : Fin 1 → (A ⟶ M))
    (h : IsColimit (Cofan.mk M ι)) : IsIso (ι 0) := by
  have hf : ι 0 ≫ h.desc (Cofan.mk A (fun _ : Fin 1 ↦ 𝟙 A)) = 𝟙 A :=
    h.fac (Cofan.mk A (fun _ : Fin 1 ↦ 𝟙 A)) ⟨0⟩
  refine ⟨h.desc (Cofan.mk A (fun _ : Fin 1 ↦ 𝟙 A)), hf, ?_⟩
  refine h.hom_ext (fun j ↦ ?_)
  obtain ⟨j⟩ := j
  fin_cases j
  change ι 0 ≫ _ ≫ ι 0 = ι 0 ≫ 𝟙 M
  rw [← Category.assoc, hf, Category.id_comp, Category.comp_id]

/-- An isomorphism `A ≅ M` makes `M` the direct sum of the family with one member `A`. -/
private noncomputable def isColimitCofanOfIsIso {A M : D} (f : A ⟶ M) [IsIso f] :
    IsColimit (Cofan.mk M (fun _ : Fin 1 ↦ f)) :=
  Cofan.IsColimit.mk _ (fun s ↦ inv f ≫ s.inj 0) (fun s j ↦ by fin_cases j; simp)
    (fun s m hm ↦ by
      have hf : f ≫ m = s.inj 0 := hm 0
      rw [← hf, ← Category.assoc]
      simp)

end Cofan

/-! ### Restriction of a trivialization along a morphism of the site -/

section OverMap

variable {D : Type u₁} [Category.{v₁} D] {K : GrothendieckTopology D}

/-- The restriction of a trivial module to a smaller object is trivial. -/
private noncomputable def isoUnitOverMap (R : Sheaf K RingCat.{w}) (M : SheafOfModules.{w} R)
    {A B : D} (h : B ⟶ A) (e : M.over A ≅ SheafOfModules.unit (R.over A)) :
    M.over B ≅ SheafOfModules.unit (R.over B) :=
  ((SheafOfModules.overFunctorMap R h).app M).symm ≪≫
    (SheafOfModules.overMap R h).mapIso e ≪≫ SheafOfModules.overMapUnitIso h

end OverMap

/-! ### Covering families transported to a small model of the site -/

section Cover

variable {C₀ : Type w} [SmallCategory C₀] {C : Type u₁} [Category.{v₁} C]

/-- A covering of the image of `U` in a site has a refinement that comes from a covering of `U` in
the small model. -/
private theorem exists_small_cover (J₀ : GrothendieckTopology C₀) (J : GrothendieckTopology C)
    (ee : C₀ ≌ C) [ee.functor.IsCocontinuous J₀ J] {P : C₀ → Prop} (U : C₀) {I : Type t}
    (W : I → C) (g : ∀ i, W i ⟶ ee.functor.obj U)
    (hcov : Sieve.ofArrows W g ∈ J (ee.functor.obj U))
    (hP : ∀ i, P (ee.inverse.obj (W i))) :
    ∃ (I' : Type w) (V : I' → C₀) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J₀ U ∧ ∀ i, P (V i) := by
  refine ⟨Σ Z : C₀, {h : Z ⟶ U // P Z}, fun x ↦ x.1, fun x ↦ x.2.1, ?_, fun x ↦ x.2.2⟩
  apply J₀.superset_covering _ (ee.functor.cover_lift J₀ J hcov)
  intro Z h hh
  replace hh : (Sieve.ofArrows W g).arrows (ee.functor.map h) := hh
  rw [Sieve.mem_ofArrows_iff] at hh
  rw [Sieve.mem_ofArrows_iff]
  obtain ⟨i, a, ha⟩ := hh
  refine ⟨⟨ee.inverse.obj (W i), ⟨ee.inverse.map (g i) ≫ (ee.unitIso.app U).inv, hP i⟩⟩,
    (ee.unitIso.app Z).hom ≫ ee.inverse.map a, ?_⟩
  have hnat := ee.unit.naturality h
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at hnat
  have key : ee.inverse.map a ≫ ee.inverse.map (g i) = ee.inverse.map (ee.functor.map h) := by
    rw [← Functor.map_comp, ha]
  simp only [Category.assoc]
  rw [← Category.assoc (ee.inverse.map a), key, ← Category.assoc,
    show (ee.unitIso.app Z).hom = ee.unit.app Z from rfl, ← hnat]
  simp

end Cover

/-! ### The small model of an essentially small ringed site -/

section SmallModel

variable (X : RingedSite.{u₁, v₁, w}) [EssentiallySmall.{w} X.C]

/-- The functor from a small model of the site of `X` to this site. -/
noncomputable abbrev smallFunctor : SmallModel.{w} X.C ⥤ X.C :=
  (equivSmallModel.{w} X.C).inverse

/-- The topology of the small model. -/
noncomputable abbrev smallTopology : GrothendieckTopology (SmallModel.{w} X.C) :=
  (smallFunctor X).inducedTopology X.J

/-- The small model as a ringed site. -/
private noncomputable abbrev smallSite : RingedSite.{w, w, w} where
  C := SmallModel.{w} X.C
  J := smallTopology X
  O := ((smallFunctor X).sheafPushforwardContinuous CommRingCat.{w} (smallTopology X) X.J).obj X.O

/-- The localization of the small model at an object is a dense subsite. -/
private instance overPost_isDenseSubsite (B : SmallModel.{w} X.C) :
    (Over.post (X := B) (smallFunctor X)).IsDenseSubsite ((smallTopology X).over B)
      (X.J.over ((smallFunctor X).obj B)) where
  functorPushforward_mem_iff := by
    intro Z S
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact (smallFunctor X).functorPushforward_mem_iff (smallTopology X) X.J

/-- The restriction of modules to the small model. -/
private noncomputable abbrev restrictModules :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O) :=
  DCAG.DenseSubsiteModules.moduleRestriction (smallTopology X) X.J (smallFunctor X)
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)

/-- The restriction of modules to the localization of the small model. -/
private noncomputable abbrev restrictModulesOver (B : SmallModel.{w} X.C) :
    SheafOfModules.{w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over ((smallFunctor X).obj B)) ⥤
      SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).over B) :=
  DCAG.DenseSubsiteModules.moduleRestriction ((smallTopology X).over B)
    (X.J.over ((smallFunctor X).obj B)) (Over.post (X := B) (smallFunctor X))
    ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over ((smallFunctor X).obj B))

/-- The restriction of a trivial module to the small model is trivial. -/
private noncomputable def isoUnitRestrictOver
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (B : SmallModel.{w} X.C)
    (e : L.over ((smallFunctor X).obj B) ≅
      SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over ((smallFunctor X).obj B))) :
    ((restrictModules X).obj L).over B ≅
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).over B) :=
  (restrictModulesOver X B).mapIso e

/-- The restriction of abelian sheaves to the small model is an equivalence. -/
theorem isEquivalence_sheafPushforward_smallFunctor :
    ((smallFunctor X).sheafPushforwardContinuous AddCommGrpCat.{w}
      (smallTopology X) X.J).IsEquivalence :=
  ((equivSmallModel.{w} X.C).sheafCongr X.J (smallTopology X)
    AddCommGrpCat.{w}).isEquivalence_functor

/-- The restriction of modules to the small model is essentially surjective. -/
private theorem essSurj_restrictModules : (restrictModules X).EssSurj :=
  have := isEquivalence_sheafPushforward_smallFunctor X
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction (smallTopology X) X.J
    (smallFunctor X) (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).EssSurj

/-- The restriction of modules to the small model is full. -/
private theorem full_restrictModules : (restrictModules X).Full :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction (smallTopology X) X.J
    (smallFunctor X) (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Full

/-- The restriction of modules to the small model is faithful. -/
private theorem faithful_restrictModules : (restrictModules X).Faithful :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction (smallTopology X) X.J
    (smallFunctor X) (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Faithful

/-- The restriction of a locally free module of rank one to the small model is locally free of rank
one. -/
private theorem isFiniteLocallyFreeOfRank_restrictModules
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hL : IsFiniteLocallyFreeOfRank X L 1) :
    IsFiniteLocallyFreeOfRank (smallSite X) ((restrictModules X).obj L) 1 := by
  have : ((equivSmallModel.{w} X.C).symm).functor.IsCocontinuous (smallTopology X) X.J :=
    inferInstanceAs ((smallFunctor X).IsCocontinuous (smallTopology X) X.J)
  intro U
  obtain ⟨I, V, f, hcov, hfree⟩ := hL ((smallFunctor X).obj U)
  refine exists_small_cover (smallTopology X) X.J ((equivSmallModel.{w} X.C).symm)
    (P := fun B ↦ ∃ ι : ∀ _ : Fin 1,
        SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).over B) ⟶
          ((restrictModules X).obj L).over B,
      Nonempty (IsColimit (Cofan.mk (((restrictModules X).obj L).over B) ι)))
    U V f hcov (fun i ↦ ?_)
  obtain ⟨ι, ⟨hι⟩⟩ := hfree i
  have := isIso_cofanInj_of_isColimit ι hι
  let B : SmallModel.{w} X.C := (equivSmallModel.{w} X.C).functor.obj (V i)
  let e : L.over ((smallFunctor X).obj B) ≅
      SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over ((smallFunctor X).obj B)) :=
    isoUnitOverMap (DCAG.SheafOfModules.Tensor.ringSheaf X.O) L
      ((equivSmallModel.{w} X.C).unitIso.app (V i)).inv (asIso (ι 0)).symm
  exact ⟨fun _ ↦ (isoUnitRestrictOver X L B e).inv, ⟨isColimitCofanOfIsIso _⟩⟩

end SmallModel

/-! ### Transporting the tensor inverse back from the small model -/

section Tensor

variable (X : RingedSite.{u₁, v₁, w}) [EssentiallySmall.{w} X.C]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The restriction of modules to the small model commutes with tensor products. -/
private noncomputable def restrictModulesTensorLeftFunctorObj
    (L N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (restrictModules X).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
          ⟨X.O.obj, Presheaf.isSheaf_of_isSheaf_comp _ (X.O.obj) (forget₂ CommRingCat RingCat)
            ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).property)⟩).obj (L))).obj N) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
          ⟨(smallSite X).O.obj, Presheaf.isSheaf_of_isSheaf_comp _ ((smallSite X).O.obj)
            (forget₂ CommRingCat RingCat)
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).property)⟩).obj
          (((restrictModules X).obj L)))).obj
        ((restrictModules X).obj N) :=
  letI : X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
    X.hasSheafCompose_forget₂_ringCat
  letI : (smallTopology X).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
    (smallSite X).hasSheafCompose_forget₂_ringCat
  (DCAG.DenseSubsiteModules.moduleRestrictionSheafTensorRight (smallTopology X) X.J
    (smallFunctor X) X.O N).app L

end Tensor

/-! ### The theorem -/

/-- A locally free module of rank one on an essentially small ringed site is invertible. -/
@[stacks 0B8M "locally free of rank one is invertible"]
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one_of_essentiallySmall
    (X : AlgebraicGeometry.RingedSite.{u₁, v₁, w}) [EssentiallySmall.{w} X.C]
    [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hL : AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank X L 1) :
    DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property L := by
  have := essSurj_restrictModules X
  have := full_restrictModules X
  have := faithful_restrictModules X
  have h₀ : DCAG.SheafOfModules.IsInvertible (smallSite X).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).property
      ((restrictModules X).obj L) :=
    isInvertible_of_isFiniteLocallyFreeOfRank_one.{w, w, w} (smallSite X)
      ((restrictModules X).obj L) (isFiniteLocallyFreeOfRank_restrictModules X L hL)
  obtain ⟨N₀, ⟨e₀⟩⟩ := (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := (smallSite X).O.obj)
    (hO := (DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).property)
    ((restrictModules X).obj L)).mp h₀
  refine (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.O.obj) (hO := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) L).mpr
    ⟨(restrictModules X).objPreimage N₀, ⟨(restrictModules X).preimageIso ?_⟩⟩
  exact restrictModulesTensorLeftFunctorObj X L ((restrictModules X).objPreimage N₀) ≪≫
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
      ⟨(smallSite X).O.obj, Presheaf.isSheaf_of_isSheaf_comp _ ((smallSite X).O.obj)
        (forget₂ CommRingCat RingCat)
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallSite X).O).property)⟩).obj
      (((restrictModules X).obj L)))).mapIso ((restrictModules X).objObjPreimageIso N₀) ≪≫ e₀

end AlgebraicGeometry.RingedSite

end
