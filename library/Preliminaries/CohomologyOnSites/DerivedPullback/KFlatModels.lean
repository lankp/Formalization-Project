/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorCommShift.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorComparison.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/FlatKFlatModelsGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the K-flat complexes of flat
modules in one module; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionCommShift
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects

/-!
# The derived category from K-flat complexes of flat modules

Let `Y` be a ringed topos. Every complex of `O_Y`-modules has a quasi-isomorphism from a K-flat
complex of flat modules. So `D(O_Y)` is the localization of the homotopy category of these
complexes at the quasi-isomorphisms. The same holds for pairs of complexes and `D(O_Y) × D(O_Y)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.flatKFlatComplexes`: the K-flat complexes of flat
  modules.

## Main results

* `DCAG.Sheaves.DerivedPullback.flatKFlatModelsQ_isLocalization`
* `DCAG.Sheaves.DerivedPullback.flatKFlatModelPairsQ_isLocalization`

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Sheaves.DerivedPullback

universe v u w

attribute [local instance] HasDerivedCategory.standard

variable (Y : RingedTopos.{v, u, w}) [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The functor from the K-flat complexes of flat modules in the homotopy category to `D(O_Y)`. -/
abbrev flatKFlatModelsQ :
    (IsKFlat (Y := Y)).FullSubcategory ⥤ DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O)) :=
  (IsKFlat (Y := Y)).ι ⋙ DerivedCategory.Qh

/-- The quasi-isomorphisms between K-flat complexes of flat modules. -/
abbrev flatKFlatModelsW : MorphismProperty (IsKFlat (Y := Y)).FullSubcategory :=
  (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O))
    (ComplexShape.up ℤ)).inverseImage (IsKFlat (Y := Y)).ι

omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The category `D(O_Y)` is the localization of the K-flat complexes of flat modules at the
quasi-isomorphisms. -/
theorem flatKFlatModelsQ_isLocalization :
    (flatKFlatModelsQ Y).IsLocalization (flatKFlatModelsW Y) := by
  have : (LeftDerivedByResolutions.inclusionLocalizerMorphism
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))
      (IsKFlat (Y := Y))).HasLeftResolutions := fun M ↦ by
    obtain ⟨K, hK, s, hs⟩ := hasResolutions_isKFlat (Y := Y) M
    exact ⟨{ X₁ := ⟨K, hK⟩, w := s, hw := hs }⟩
  have := LeftDerivedByResolutions.isLocalizedEquivalence_inclusionLocalizerMorphism
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))
    (IsKFlat (Y := Y))
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization
    (LeftDerivedByResolutions.inclusionLocalizerMorphism _ (IsKFlat (Y := Y)))
    DerivedCategory.Qh

/-- The functor from the pairs of K-flat complexes of flat modules to `D(O_Y) × D(O_Y)`. -/
abbrev flatKFlatModelPairsQ :
    (IsKFlat (Y := Y)).FullSubcategory × (IsKFlat (Y := Y)).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O)) ×
        DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O)) :=
  (flatKFlatModelsQ Y).prod (flatKFlatModelsQ Y)

/-- The pairs of quasi-isomorphisms between K-flat complexes of flat modules. -/
abbrev flatKFlatModelPairsW :
    MorphismProperty ((IsKFlat (Y := Y)).FullSubcategory × (IsKFlat (Y := Y)).FullSubcategory) :=
  (flatKFlatModelsW Y).prod (flatKFlatModelsW Y)

omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The category `D(O_Y) × D(O_Y)` is the localization of the pairs of K-flat complexes of flat
modules at the pairs of quasi-isomorphisms. -/
theorem flatKFlatModelPairsQ_isLocalization :
    (flatKFlatModelPairsQ Y).IsLocalization (flatKFlatModelPairsW Y) := by
  have := flatKFlatModelsQ_isLocalization Y
  infer_instance

/-- The image of a pair of models is the pair of their classes in `D(O_Y)`. -/
def flatKFlatModelPairsIso
    (P : (IsKFlat (Y := Y)).FullSubcategory × (IsKFlat (Y := Y)).FullSubcategory) :
    (flatKFlatModelPairsQ Y).obj P ≅
      (DerivedCategory.Q.obj P.1.obj.as, DerivedCategory.Q.obj P.2.obj.as) :=
  ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringSheaf Y.O))).app P.1.obj.as).prod
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringSheaf Y.O))).app P.2.obj.as)

omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The isomorphism `flatKFlatModelPairsIso` is natural. -/
lemma flatKFlatModelPairsIso_naturality
    {P R : (IsKFlat (Y := Y)).FullSubcategory × (IsKFlat (Y := Y)).FullSubcategory} (g : P ⟶ R) :
    (flatKFlatModelPairsQ Y).map g ≫ (flatKFlatModelPairsIso Y R).hom =
      (flatKFlatModelPairsIso Y P).hom ≫
        ((DerivedCategory.Q.map g.1.hom.out, DerivedCategory.Q.map g.2.hom.out) :
          ((DerivedCategory.Q.obj P.1.obj.as, DerivedCategory.Q.obj P.2.obj.as) : _ × _) ⟶
            (DerivedCategory.Q.obj R.1.obj.as, DerivedCategory.Q.obj R.2.obj.as)) := by
  have key {A B : (IsKFlat (Y := Y)).FullSubcategory} (f : A ⟶ B) := by
    simpa using DerivedCategory.quotientCompQhIso_hom_naturality
      (C := SheafOfModules.{w} (ringSheaf Y.O)) f.hom.out
  exact Prod.ext (key g.1) (key g.2)

end DCAG.Sheaves.DerivedPullback

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c

attribute [local instance] HasDerivedCategory.standard

variable (Y : RingedTopos.{u, c, u}) [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The K-flat complexes of flat modules. -/
abbrev flatKFlatComplexes :
    ObjectProperty (CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :=
  fun K ↦ CochainComplex.KFlatBifunctor.KFlat (sheafTensor Y.O) K ∧
    ∀ i : ℤ, SheafOfModules.IsFlat.{u, c, u, u} (O := Y.O) (K.X i)

/-- The K-flat complexes of flat modules are stable under the shift. -/
instance flatKFlatComplexes_isStableUnderShift : (flatKFlatComplexes Y).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hK ↦
    ⟨CochainComplex.KFlatBifunctor.kFlat_shift _ hK.1 n, fun i ↦ hK.2 (i + n)⟩⟩

variable {Y} in
omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- Every object of `D(O_Y)` is the class of a K-flat complex of flat modules. -/
lemma exists_flatKFlatComplexes_iso (L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    ∃ N, flatKFlatComplexes Y N ∧ Nonempty (DerivedCategory.Q.obj N ≅ L) := by
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Qh) L
  obtain ⟨K, hK, s, hs⟩ := hasResolutions_isKFlat (Y := Y) M
  have : IsIso (DerivedCategory.Qh.map s) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) s hs
  exact ⟨K.as, hK, ⟨(DerivedCategory.quotientCompQhIso _).symm.app K.as ≪≫
    @asIso _ _ _ _ (DerivedCategory.Qh.map s) this ≪≫ e⟩⟩

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
