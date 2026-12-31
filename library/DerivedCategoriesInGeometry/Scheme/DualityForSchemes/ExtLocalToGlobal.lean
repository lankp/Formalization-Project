/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/ExtLocalToGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Vanishing of Ext is a local question

Let `N` and `E` be modules on a ringed space, and let `q` be a natural number.  If the opens `V`
with `Ext^n(N|_V, E|_V) = 0` for all `n ≤ q` form a basis at every point, then `Ext^q(N, E) = 0`.
This file has the steps, which use the internal Hom complex into a K-injective resolution of `E`
([Stacks, Tags 0A8R, 0A8S, 08DK]).

## Main definitions

* `DCAG.SheafOfModules.homComplexHomologyEquivDerivedExt`: the cohomology of the Hom complex into a
  K-injective complex is the group of morphisms in the derived category.
* `DCAG.SheafOfModules.mapComplexSingleIso`: an exact functor maps a complex that represents `N` to
  one that represents the image of `N`.

## Main results

* `DCAG.SheafOfModules.moduleExact_of_locally_surjective_sections`: exactness of a complex of
  sheaves of modules on sections over a basis of opens.
* `DCAG.SheafOfModules.isGE_sheafHomComplex_of_locally_subsingleton`: the internal Hom complex is
  bounded below if the local groups of morphisms vanish.
* `DCAG.SheafOfModules.subsingleton_shiftedHom_over_of_restrict`: the groups of morphisms over the
  slice site and on the open subscheme.

## References

* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0A8R](https://stacks.math.columbia.edu/tag/0A8R)
* [Stacks Project, Tag 0A8S](https://stacks.math.columbia.edu/tag/0A8S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

/-! ### Exactness of a complex of sheaves of modules from its sections on a basis -/

/-- A short complex of sheaves of abelian groups is exact if its sections are exact on opens that
form a basis at every point. -/
theorem exact_of_locally_surjective_sections
    {X : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X))
    (P : Opens X → Prop)
    (hP : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ P V)
    (hS : ∀ U, P U → ∀ s : S.X₂.obj.obj (op U),
      S.g.hom.app (op U) s = 0 → ∃ t : S.X₁.obj.obj (op U), S.f.hom.app (op U) t = s) :
    S.Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [ShortComplex.ab_exact_iff]
  intro s hs
  obtain ⟨U, hxU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj s
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map S.g.hom
    (TopCat.Presheaf.germ S.X₂.obj U x hxU t) = 0 at hs
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hs
  have hz : (TopCat.Presheaf.germ S.X₃.obj U x hxU) (0 : S.X₃.obj.obj (op U)) = 0 :=
    map_zero _
  obtain ⟨V, hxV, fVU, _, he⟩ := TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ (hs.trans hz.symm)
  obtain ⟨W, hxW, hWV, hW⟩ := hP x V hxV
  let fWU : W ⟶ U := homOfLE hWV ≫ fVU
  have ht : S.g.hom.app (op W) (S.X₂.obj.map fWU.op t) = 0 := by
    rw [← ConcreteCategory.comp_apply, S.g.hom.naturality]
    change S.X₃.obj.map fWU.op (S.g.hom.app (op U) t) = 0
    dsimp [fWU]
    rw [Functor.map_comp]
    change S.X₃.obj.map (homOfLE hWV).op
      (S.X₃.obj.map fVU.op (S.g.hom.app (op U) t)) = 0
    simpa using congrArg (fun a ↦ S.X₃.obj.map (homOfLE hWV).op a) he
  obtain ⟨v, hv⟩ := hS W hW _ ht
  refine ⟨TopCat.Presheaf.germ S.X₁.obj W x hxW v, ?_⟩
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map S.f.hom
    (TopCat.Presheaf.germ S.X₁.obj W x hxW v) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hv]
  exact TopCat.Presheaf.germ_res_apply S.X₂.obj fWU x hxW _

/-- A short complex of sheaves of modules is exact if its sections are exact on opens that form a
basis at every point. -/
theorem moduleExact_of_locally_surjective_sections
    {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (S : ShortComplex (_root_.SheafOfModules.{u} O))
    (P : Opens X → Prop)
    (hP : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ P V)
    (hS : ∀ U, P U → ∀ s : S.X₂.val.obj (op U),
      S.g.val.app (op U) s = 0 → ∃ t : S.X₁.val.obj (op U), S.f.val.app (op U) t = s) :
    S.Exact :=
  (S.exact_map_iff_of_faithful (AlgebraicGeometry.SheafOfModules.toTopSheaf O)).mp
    (exact_of_locally_surjective_sections _ P hP hS)

/-- Taking sections over an open and forgetting the module structure preserves zero morphisms. -/
instance sectionAbelianFunctor_preservesZeroMorphisms
    {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    ((_root_.SheafOfModules.evaluation O (op U)) ⋙
      forget₂ (ModuleCat.{u} (O.obj.obj (op U))) AddCommGrpCat.{u}).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ rfl⟩

/-- A complex of sheaves of modules has no cohomology below `c` if its sections have none on opens
that form a basis at every point. -/
theorem isGE_of_locally_exactAt_sections
    {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (K : CochainComplex (_root_.SheafOfModules.{u} O) ℤ) (c : ℤ)
    (P : Opens X → Prop)
    (hP : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ P V)
    (hK : ∀ U, P U → ∀ n < c,
      ((((_root_.SheafOfModules.evaluation O (op U)) ⋙
        forget₂ (ModuleCat.{u} (O.obj.obj (op U))) AddCommGrpCat.{u}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).ExactAt n) :
    K.IsGE c := by
  rw [CochainComplex.isGE_iff]
  exact fun n hn ↦ moduleExact_of_locally_surjective_sections (K.sc n) P hP
    fun U hU ↦ (ShortComplex.ab_exact_iff _).mp (hK U hU n hn)

/-! ### Cohomology of a Hom complex into a K-injective complex -/

/-- The cohomology in degree `n` of the Hom complex into a K-injective complex `I` is the group of
morphisms of degree `n` in the derived category. -/
def homComplexHomologyEquivDerivedExt
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasDerivedCategory C]
    (K I : CochainComplex C ℤ) [I.IsKInjective] (n : ℤ) :
    ((K.HomComplex I).homology n : Type u) ≃
      ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I) n := by
  refine (CochainComplex.HomComplex.homologyAddEquiv K I n).toEquiv.trans ?_
  refine (Equiv.ofBijective _
    (CochainComplex.HomComplex.CohomologyClass.toHom_bijective K I n)).trans ?_
  refine (Equiv.ofBijective _
    (CochainComplex.IsKInjective.Qh_map_bijective _ (I⟦n⟧))).trans ?_
  exact Iso.homCongr ((DerivedCategory.quotientCompQhIso C).app K)
    ((DerivedCategory.quotientCompQhIso C).app (I⟦n⟧) ≪≫
      (DerivedCategory.Q.commShiftIso n).app I)

/-! ### The internal Hom complex has no cohomology below a locally established bound -/

attribute [local instance] HasDerivedCategory.standard

/-- For `I` K-injective, the sections over `U` of the internal Hom complex have no cohomology in
degree `n` if there is no nonzero morphism of degree `n` from `K` to `I` over `U`. -/
theorem subsingleton_homology_sectionComplex_sheafHomComplex
    {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
    (K I : CochainComplex (StructureSheafModules Rc) ℤ) [I.IsKInjective]
    (U : Opens X) (n : ℤ)
    (h : Subsingleton (ShiftedHom (DerivedCategory.Q.obj (restrictComplex Rc K U))
      (DerivedCategory.Q.obj (restrictComplex Rc I U)) n)) :
    Subsingleton ((sectionComplex Rc (sheafHomComplex Rc K I).obj U).homology n : Type u) := by
  let _ : (restrictComplex Rc I U).IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over _ (structureSheaf Rc) U I
  have h' : Subsingleton
      (((restrictComplex Rc K U).HomComplex (restrictComplex Rc I U)).homology n : Type u) :=
    (Equiv.subsingleton_congr (homComplexHomologyEquivDerivedExt _ _ n)).mpr h
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    ((AddCommGrpCat.isZero_iff_subsingleton.mpr h').of_iso
      ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) n).mapIso
        ((sheafHomComplex Rc K I).sectionsIso U)))

/-- For `I` K-injective, the internal Hom complex has no cohomology below `c` if, on opens that
form a basis at every point, there are no nonzero morphisms from `K` to `I` of degree below `c`. -/
theorem isGE_sheafHomComplex_of_locally_subsingleton
    {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
    (K I : CochainComplex (StructureSheafModules Rc) ℤ) [I.IsKInjective] (c : ℤ)
    (P : Opens X → Prop)
    (hP : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ P V)
    (h : ∀ U, P U → ∀ n < c,
      Subsingleton (ShiftedHom (DerivedCategory.Q.obj (restrictComplex Rc K U))
        (DerivedCategory.Q.obj (restrictComplex Rc I U)) n)) :
    (sheafHomComplex Rc K I).obj.IsGE c :=
  isGE_of_locally_exactAt_sections _ c P hP fun U hU n hn ↦
    ((sectionComplex Rc (sheafHomComplex Rc K I).obj U).exactAt_iff_isZero_homology n).mpr
      (AddCommGrpCat.isZero_iff_subsingleton.mpr
        (subsingleton_homology_sectionComplex_sheafHomComplex Rc K I U n (h U hU n hn)))

/-! ### Transport along an exact functor and along an equivalence -/

/-- An exact functor `F` maps a complex that represents `N` in the derived category to one that
represents `F(N)`. -/
def mapComplexSingleIso {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) (N : C)
    (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C 0).obj N) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (DerivedCategory.singleFunctor D 0).obj (F.obj N) :=
  (F.mapDerivedCategoryFactors.app K).symm ≪≫
    F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategorySingleFunctor 0).app N

/-- Morphisms in the derived category vanish if they do after an equivalence of abelian categories.
-/
theorem subsingleton_shiftedHom_of_equivalence {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (e : C ≌ D) [e.functor.Additive] (A B : DerivedCategory C) (n : ℤ)
    (h : Subsingleton (ShiftedHom (e.functor.mapDerivedCategory.obj A)
      (e.functor.mapDerivedCategory.obj B) n)) :
    Subsingleton (ShiftedHom A B n) := by
  have := DCAG.Injectives.mapDerivedCategory_isEquivalence e.functor
  have h' : Subsingleton (e.functor.mapDerivedCategory.obj A ⟶
      e.functor.mapDerivedCategory.obj (B⟦n⟧)) :=
    (Equiv.subsingleton_congr (Iso.homCongr (Iso.refl _)
      ((e.functor.mapDerivedCategory.commShiftIso n).app B))).mpr h
  exact (e.functor.mapDerivedCategory.map_injective (X := A) (Y := B⟦n⟧)).subsingleton

/-- There is no nonzero morphism of negative degree between two objects in degree zero. -/
theorem subsingleton_shiftedHom_single_of_neg {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (A B : C) (k : ℤ) (hk : k < 0) :
    Subsingleton (ShiftedHom ((DerivedCategory.singleFunctor C 0).obj A)
      ((DerivedCategory.singleFunctor C 0).obj B) k) := by
  have _ : (((DerivedCategory.singleFunctor C 0).obj B)⟦k⟧).IsGE (-k) :=
    DerivedCategory.TStructure.t.isGE_shift ((DerivedCategory.singleFunctor C 0).obj B) 0 k (-k)
      (by lia)
  exact ⟨fun f g ↦ (DerivedCategory.TStructure.t.zero f 0 (-k) (by lia)).trans
    (DerivedCategory.TStructure.t.zero g 0 (-k) (by lia)).symm⟩

/-! ### Local to global for `Ext` on a scheme -/

section SchemeCase

-- `_root_` is needed: inside `namespace DCAG.SheafOfModules` an unqualified
-- `open AlgebraicGeometry` picks up `DCAG.AlgebraicGeometry` instead.
open _root_.AlgebraicGeometry

attribute [local instance]
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

variable (X : Scheme.{u})

/-- Restriction of modules to the slice site over an open is additive. -/
instance overFunctor_additive (U : X.Opens) :
    (_root_.SheafOfModules.overFunctor X.ringCatSheaf U).Additive :=
  ⟨fun {_ _} _ _ ↦ rfl⟩

/-- The equivalence of modules on the slice site over `U` with `𝒪_U`-modules is additive. -/
instance overEquiv_functor_additive (U : X.Opens) :
    (Scheme.Modules.overEquiv U).functor.Additive :=
  Functor.additive_of_preserves_binary_products (Scheme.Modules.overEquiv U).functor

/-- The inverse of this equivalence is additive. -/
instance overEquiv_inverse_additive (U : X.Opens) :
    (Scheme.Modules.overEquiv U).inverse.Additive :=
  Functor.additive_of_preserves_binary_products (Scheme.Modules.overEquiv U).inverse

/-- If there is no nonzero morphism of degree `m` between `N|_U` and `E|_U` in the derived category
of the open subscheme `U`, there is none over the slice site of `U`. -/
theorem subsingleton_shiftedHom_over_of_restrict (U : X.Opens) (N E : X.Modules) (m : ℤ)
    (h : Subsingleton (ShiftedHom
      ((DerivedCategory.singleFunctor U.toScheme.Modules 0).obj (N.restrict U.ι))
      ((DerivedCategory.singleFunctor U.toScheme.Modules 0).obj (E.restrict U.ι)) m)) :
    Subsingleton (ShiftedHom
      ((DerivedCategory.singleFunctor _ 0).obj
        ((_root_.SheafOfModules.overFunctor X.ringCatSheaf U).obj N))
      ((DerivedCategory.singleFunctor _ 0).obj
        ((_root_.SheafOfModules.overFunctor X.ringCatSheaf U).obj E)) m) := by
  refine subsingleton_shiftedHom_of_equivalence (Scheme.Modules.overEquiv U) _ _ m ?_
  let e := Scheme.Modules.overEquiv U
  let eM (M : X.Modules) := (e.functor.mapDerivedCategorySingleFunctor 0).app
      ((_root_.SheafOfModules.overFunctor X.ringCatSheaf U).obj M) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso ((Scheme.Modules.overFunctorEquiv U).app M)
  exact (Equiv.subsingleton_congr
    (Iso.homCongr (eM N) ((shiftFunctor _ m).mapIso (eM E)))).mpr h

end SchemeCase

end DCAG.SheafOfModules
