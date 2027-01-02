/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkSpecialization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ExtendClassSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkGerm

/-!
# Specialization of the class of an element in a derived pullback

Let `p : W ⟶ Y` be a morphism of schemes, `M` an `𝒪_Y`-module and `x` a generalization of a point
`v` of `W`.  An element `m` of `M_{p(v)}` has a class `m ⊗ 1` in `H⁰((Lp^*M)_v)`.  This file shows
that the specialization `H⁰((Lp^*M)_v) → H⁰((Lp^*M)_x)` sends it to the class of the image of `m`
in `M_{p(x)}`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.derivedPullbackToSingle`: the map `Lp^*(M[0]) ⟶ (p^*M)[0]`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.map_derivedPullbackToSingle_pullbackStalkClass`: this map sends
  `m ⊗ 1` to the element `1 ⊗ m` of the stalk of `p^*M`.
* `AlgebraicGeometry.Scheme.Hom.derivedStalkSpecialization_pullbackStalkClass`: the specialization
  of `m ⊗ 1`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0098 and 06YB.

## Tags

derived pullback, stalk, specialization
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory DerivedCategory RingTheory.TorProducts
  CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor pullbackStalkIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {W Y : Scheme.{u}} (p : W ⟶ Y)

/-- A square with two isomorphisms, read backwards and mapped by a functor. -/
private theorem map_inv_comp_of_square {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {a b c d e : C} (i : a ≅ b) (q : b ⟶ c) (r : c ⟶ d) (k : a ⟶ e) (s : e ≅ d)
    (h : i.hom ≫ q ≫ r = k ≫ s.hom) :
    H.map i.inv ≫ H.map k = H.map q ≫ H.map r ≫ H.map s.inv := by
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp]
  refine congrArg H.map (i.inv_comp_eq.mpr ?_)
  rw [reassoc_of% h, s.hom_inv_id, Category.comp_id]

/-- The pasting of the squares in the comparison of two maps on the stalk of a derived
pullback. -/
private theorem comp_eq_of_squares {C : Type*} [Category* C]
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ y₅ : C} {e : x₁ ⟶ x₂} {f : x₂ ⟶ x₃} {a : x₃ ⟶ x₄}
    {c : x₄ ⟶ x₅} {t : x₅ ⟶ x₆} {s : x₆ ⟶ x₇} {c' : x₃ ⟶ y₁} {a' : y₁ ⟶ x₅} {d : x₁ ⟶ y₂}
    {f' : y₂ ⟶ y₃} {i : y₃ ⟶ y₁} {b : y₂ ⟶ y₄} {f'' : y₄ ⟶ y₅} {b' : y₃ ⟶ y₅} {t' : y₅ ⟶ x₇}
    (h₁ : e ≫ f ≫ c' = d ≫ f' ≫ i) (h₂ : a ≫ c = c' ≫ a') (h₃ : b ≫ f'' = f' ≫ b')
    (h₄ : i ≫ a' ≫ t ≫ s = b' ≫ t') :
    (e ≫ f ≫ a) ≫ (c ≫ t) ≫ s = (d ≫ b) ≫ f'' ≫ t' := by
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₁, h₄, reassoc_of% h₃]

/-- The two ways of moving a functor past the inclusion of the modules in degree zero agree for
isomorphic composites. -/
private theorem singleMapHomologicalComplex_square {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Limits.HasZeroObject A] [Limits.HasZeroObject B] [Limits.HasZeroObject C]
    [Limits.HasZeroObject D] (F : A ⥤ B) (G : B ⥤ D) (F' : A ⥤ C) (G' : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
    [G'.PreservesZeroMorphisms] (e : F ⋙ G ≅ F' ⋙ G') (M : A) :
    (NatIso.mapHomologicalComplex e.symm (ComplexShape.up ℤ)).hom.app
          ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.app _ ≫
        (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (e.hom.app M) =
      (G'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex G' (ComplexShape.up ℤ) 0).hom.app _ := by
  refine HomologicalComplex.to_single_hom_ext ?_
  have h := e.inv.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
  simp only [Functor.comp_map] at h
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc,
    NatIso.mapHomologicalComplex_hom_app_f, Iso.symm_hom]
  rw [← reassoc_of% h]
  simp only [Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc,
    Functor.comp_obj]

/-- The comparison of an exact functor with the inclusions of the modules in degree zero, through
complexes. -/
private theorem mapDerivedCategorySingleFunctor_hom_app_eq {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D)
    [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] (M : C) :
    (F.mapDerivedCategorySingleFunctor 0).hom.app M =
      F.mapDerivedCategoryFactors.hom.app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) ≫
        Q.map ((HomologicalComplex.singleMapHomologicalComplex F
          (ComplexShape.up ℤ) 0).hom.app M) := by
  simp only [Functor.mapDerivedCategorySingleFunctor_hom_app, singleFunctorIsoCompQ, Iso.refl_hom,
    Iso.refl_inv, NatTrans.id_app, Category.comp_id]
  exact (congrArg (· ≫ _) (F.mapDerivedCategory.map_id _)).trans (Category.id_comp _)

/-- The class of an element of a stalk is its class in the module placed in degree zero. -/
theorem singleStalkClass_zero {X : Scheme.{u}} (y : X) (M : X.Modules)
    (m : (modulesStalkFunctor X y).obj M) :
    singleStalkClass y M 0 m = (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) 0).map
      (((modulesStalkFunctor X y).mapDerivedCategorySingleFunctor 0).inv.app M)
        (singleClass _ m) := by
  rw [map_mapDerivedCategorySingleFunctor_inv_singleClass,
    ← Functor.mapDerivedCategoryHomologyIso_eq_mapDerivedCategoryHomologyFunctorIso]
  rfl

namespace Hom

/-- The map from the derived pullback of a module placed in degree zero to its pullback. -/
def derivedPullbackToSingle (M : Y.Modules) :
    (derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M) ⟶
      (singleFunctor W.Modules 0).obj ((Scheme.Modules.pullback p).obj M) :=
  pullbackComparisonOnComplex p ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M) ≫
    Q.map ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback p)
      (ComplexShape.up ℤ) 0).hom.app M)

/-- The map from the derived pullback of a flat module to its pullback is an isomorphism. -/
theorem isIso_derivedPullbackToSingle_of_isFlat (M : Y.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.toRingedSpace.sheaf) M) :
    IsIso (p.derivedPullbackToSingle M) := by
  let D : CochainComplex Y.Modules ℤ := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  have hD (n : ℤ) : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := Y.toRingedSpace.sheaf) (D.X n) := by
    by_cases hn : n = 0
    · subst hn
      exact AlgebraicGeometry.SheafOfModules.IsFlat.of_iso Y.toRingedSpace.sheaf
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm hM
    · exact AlgebraicGeometry.SheafOfModules.IsFlat.of_isZero Y.toRingedSpace.sheaf
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn)
  have := isIso_pullbackComparisonOnComplex_of_kFlat p D
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_of_boundedAbove_of_flat
      Y.toRingedSpace D ⟨0, (CochainComplex.isStrictlyLE_iff D 0).2 fun i hi ↦
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi.ne'⟩ hD)
  exact IsIso.comp_isIso' this (Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pullback p) (ComplexShape.up ℤ) 0).app M)).isIso_hom

/-- The map from the derived pullback of a module to its pullback is, on stalks, the map from the
derived extension of scalars of the stalk to its extension of scalars. -/
theorem derivedPullbackSingleStalkIso_hom_comp (v : W) (M : Y.Modules) :
    (p.derivedPullbackSingleStalkIso v M).hom ≫
        extensionToSingle (p.stalkMap v).hom ((modulesStalkFunctor Y (p v)).obj M) ≫
          (singleFunctor _ 0).map ((pullbackStalkIso p v).hom.app M) =
      (derivedStalkFunctor v).map (p.derivedPullbackToSingle M) ≫
        ((modulesStalkFunctor W v).mapDerivedCategorySingleFunctor 0).hom.app _ := by
  let T := totalDerivedExtensionScalars.{u, u, u} (p.stalkMap v).hom
  let SY := modulesStalkFunctor Y (p v)
  let SW := modulesStalkFunctor W v
  let K := (HomologicalComplex.single Y.Modules (ComplexShape.up ℤ) 0).obj M
  let a := (HomologicalComplex.singleMapHomologicalComplex SY (ComplexShape.up ℤ) 0).hom.app M
  let b := (HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback p)
    (ComplexShape.up ℤ) 0).hom.app M
  have h₁ := derivedPullbackStalkIso_comp_comparison p v K
  have h₂ := T.comparison.naturality a
  have h₃ := SW.mapDerivedCategoryFactors.hom.naturality b
  have h₄ := congrArg (Q (C := ModuleCat.{u} (W.presheaf.stalk v))).map
    (singleMapHomologicalComplex_square SY (ModuleCat.extendScalars.{u, u, u} (p.stalkMap v).hom)
      (Scheme.Modules.pullback p) SW (pullbackStalkIso p v) M)
  rw [Q.map_comp, Q.map_comp, Q.map_comp, Q.map_comp] at h₄
  have h := comp_eq_of_squares h₁ h₂ h₃ h₄
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (· ≫ _) (congrArg (_ ≫ ·) ?_)
    exact (congrArg T.functor.map (mapDerivedCategorySingleFunctor_hom_app_eq SY M)).trans
      (T.functor.map_comp _ _)
  · refine .trans (congrArg (· ≫ _) ((derivedStalkFunctor v).map_comp _ _).symm) ?_
    exact congrArg (_ ≫ ·) (mapDerivedCategorySingleFunctor_hom_app_eq SW _).symm

/-- The element `1 ⊗ m` of the stalk of the pullback of a module `M` that is given by an element `m`
of a stalk of `M`. -/
def pullbackStalk (v : W) (M : Y.Modules) (m : (modulesStalkFunctor Y (p v)).obj M) :
    (modulesStalkFunctor W v).obj ((Scheme.Modules.pullback p).obj M) :=
  (pullbackStalkIso p v).hom.app M
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (p.stalkMap v).hom).unit.app _ m)

/-- The map from the derived pullback of a module `M` to its pullback sends the class `m ⊗ 1` to the
element `1 ⊗ m` of the stalk of the pullback. -/
theorem map_derivedPullbackToSingle_pullbackStalkClass (v : W) (M : Y.Modules)
    (m : (modulesStalkFunctor Y (p v)).obj M) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0).map
        ((derivedStalkFunctor v).map (p.derivedPullbackToSingle M)) (p.pullbackStalkClass v M m) =
      singleStalkClass v _ 0 (p.pullbackStalk v M m) := by
  let H := homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0
  let i := p.derivedPullbackSingleStalkIso v M
  let s := ((modulesStalkFunctor W v).mapDerivedCategorySingleFunctor 0).app
    ((Scheme.Modules.pullback p).obj M)
  let q := extensionToSingle (p.stalkMap v).hom ((modulesStalkFunctor Y (p v)).obj M)
  let ψ := (singleFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0).map
    ((pullbackStalkIso p v).hom.app M)
  have h := map_inv_comp_of_square H i q ψ _ s (p.derivedPullbackSingleStalkIso_hom_comp v M)
  rw [singleStalkClass_zero]
  refine congr($h (extendClass (p.stalkMap v).hom _ 0 (singleClass _ m))).trans
    (congrArg (H.map s.inv) ?_)
  exact (congrArg (H.map ψ) (map_extensionToSingle_extendClass (p.stalkMap v).hom _ m)).trans
    (map_singleClass _ _)

/-- The class `m ⊗ 1` is natural in the module. -/
theorem map_pullbackStalkClass (v : W) {M N : Y.Modules} (g : M ⟶ N)
    (m : (modulesStalkFunctor Y (p v)).obj M) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0).map ((derivedStalkFunctor v).map
        ((derivedPullback p).map ((singleFunctor Y.Modules 0).map g)))
          (p.pullbackStalkClass v M m) =
      p.pullbackStalkClass v N ((modulesStalkFunctor Y (p v)).map g m) := by
  let H := homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0
  let T := (totalDerivedExtensionScalars.{u, u, u} (p.stalkMap v).hom).functor
  let s := (modulesStalkFunctor Y (p v)).mapDerivedCategorySingleFunctor 0
  let G := (singleFunctor Y.Modules 0).map g
  let g' := (singleFunctor (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).map
    ((modulesStalkFunctor Y (p v)).map g)
  have h : (p.derivedPullbackSingleStalkIso v M).hom ≫ T.map g' ≫ 𝟙 _ =
      (derivedStalkFunctor v).map ((derivedPullback p).map G) ≫
        (p.derivedPullbackSingleStalkIso v N).hom := by
    have h₁ := (derivedPullbackStalkIso p v).hom.naturality G
    have h₂ := congrArg T.map (s.hom.naturality g)
    rw [T.map_comp, T.map_comp] at h₂
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)
  have h' := map_inv_comp_of_square H _ _ _ _ _ h
  refine congr($h' (extendClass (p.stalkMap v).hom _ 0 (singleClass _ m))).trans ?_
  refine congrArg (H.map (p.derivedPullbackSingleStalkIso v N).inv) ?_
  refine congr($(H.map_id _) _).trans ?_
  refine (extendClass_naturality (p.stalkMap v).hom g' 0 _).trans ?_
  exact congrArg (extendClass (p.stalkMap v).hom _ 0) (map_singleClass _ m)

/-- The element `1 ⊗ m` of the stalk of a pullback is compatible with specialization. -/
theorem stalkSpecialization_pullbackStalk {x v : W} (h : x ⤳ v) (M : Y.Modules)
    (m : (modulesStalkFunctor Y (p v)).obj M) :
    ((Scheme.Modules.pullback p).obj M).stalkSpecialization h (p.pullbackStalk v M m) =
      p.pullbackStalk x M (M.stalkSpecialization (h.map p.continuous) m) := by
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  have h₁ := DCAG.ModuleSkyscraper.pullbackStalkIso_hom_app_one_tmul_germ p v M V hV t
  have h₂ := DCAG.ModuleSkyscraper.pullbackStalkIso_hom_app_one_tmul_germ p x M V
    ((h.map p.continuous).mem_open V.isOpen hV) t
  have h₃ : M.stalkSpecialization (h.map p.continuous) (M.presheaf.germ V (p v) hV t) =
      M.presheaf.germ V (p x) ((h.map p.continuous).mem_open V.isOpen hV) t :=
    congr($(M.presheaf.germ_stalkSpecializes hV (h.map p.continuous)) t)
  refine (congrArg (((Scheme.Modules.pullback p).obj M).stalkSpecialization h) h₁).trans
    (.trans ?_ (h₂.symm.trans (congrArg (p.pullbackStalk x M) h₃.symm)))
  exact congr($(((Scheme.Modules.pullback p).obj M).presheaf.germ_stalkSpecializes
    (U := p ⁻¹ᵁ V) hV h) _)

/-- Every module on a scheme is a quotient of a flat one. -/
private theorem exists_flat_epi (M : Y.Modules) : ∃ (F : Y.Modules) (g : F ⟶ M),
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.toRingedSpace.sheaf) F ∧
      Epi g := by
  obtain ⟨F, hF, g, hg⟩ :=
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_flat_epi Y.toRingedSpace M
  exact ⟨F, g, hF, hg⟩

/-- The class `m ⊗ 1` in the stalk of a derived pullback is compatible with specialization. -/
theorem derivedStalkSpecialization_pullbackStalkClass {x v : W}
    (h : x ⤳ v) (M : Y.Modules) (m : (modulesStalkFunctor Y (p v)).obj M) :
    derivedStalkSpecialization h _ 0 (p.pullbackStalkClass v M m) =
      p.pullbackStalkClass x M (M.stalkSpecialization (h.map p.continuous) m) := by
  obtain ⟨F, g, hF, hg⟩ := exists_flat_epi M
  obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective ((modulesStalkFunctor Y (p v)).map g)).mp
    inferInstance m
  rw [← map_pullbackStalkClass, derivedStalkSpecialization_map, Modules.stalkSpecialization_map,
    ← map_pullbackStalkClass]
  congr 1
  have := p.isIso_derivedPullbackToSingle_of_isFlat F hF
  refine ((ConcreteCategory.isIso_iff_bijective
    ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk x)) 0).map
      ((derivedStalkFunctor x).map (p.derivedPullbackToSingle F)))).mp inferInstance).1 ?_
  rw [← derivedStalkSpecialization_map, map_derivedPullbackToSingle_pullbackStalkClass,
    map_derivedPullbackToSingle_pullbackStalkClass, derivedStalkSpecialization_singleStalkClass,
    stalkSpecialization_pullbackStalk]

end Hom

end AlgebraicGeometry.Scheme
