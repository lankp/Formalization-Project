/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FiniteMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffineDerivedPushforwardAcyclic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffinePushforwardExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.RelativeFinitePushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute

/-!
# Pseudo-coherence of a finite morphism

A finite morphism of schemes `f : X ⟶ S` is pseudo-coherent if and only if `f_*𝒪_X` is a
pseudo-coherent `𝒪_S`-module, that is, `f_*𝒪_X` in degree zero is a pseudo-coherent object of
`D(𝒪_S)`.

## Main results

* `AlgebraicGeometry.pseudoCoherent_iff_isPseudoCoherent_pushforward_unit`: this criterion.

## References

* [Stacks Project, Tag 0AVX](https://stacks.math.columbia.edu/tag/0AVX)
* [Stacks Project, Tag 0G9R](https://stacks.math.columbia.edu/tag/0G9R)
* [Stacks Project, Tag 09UK](https://stacks.math.columbia.edu/tag/09UK)
* [Stacks Project, Tag 09UU](https://stacks.math.columbia.edu/tag/09UU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- The terms of the complex given by a quasi-coherent module in degree zero are
quasi-coherent. -/
private theorem isQuasicoherent_singleFunctor_obj_X {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (n : ℤ) :
    (((CochainComplex.singleFunctor X.Modules 0).obj M).X n).IsQuasicoherent := by
  by_cases hn : n = 0
  · subst hn
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm inferInstance
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn)

/-- A quasi-coherent module in degree zero, as an object of the derived category, has
quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_singleFunctor {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)).IsQuasicoherent :=
  isQuasicoherent_derived_homology _ (isQuasicoherent_singleFunctor_obj_X M) i

/-- **`Rf_*(M[0]) ≅ (f_*M)[0]`** for an affine morphism `f : X ⟶ S` and a quasi-coherent
`𝒪_X`-module `M`.  See also [Stacks, Tag 0G9R]. -/
private def derivedPushforwardSingleIso {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] :
    (schemeDerivedPushforward f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) ≅
      (DerivedCategory.singleFunctor S.Modules 0).obj
        ((Scheme.Modules.pushforward f).obj M) :=
  letI K : CochainComplex X.Modules ℤ := (CochainComplex.singleFunctor X.Modules 0).obj M
  letI α := schemeDerivedPushforwardUnit f
  haveI : IsIso (α.app ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) :=
    affineRightDerivedPushforward_unit_isIso f (schemeDerivedPushforward f) α K
      (isQuasicoherent_singleFunctor_obj_X M)
  (schemeDerivedPushforward f).mapIso
      ((DerivedCategory.quotientCompQhIso X.Modules).app K).symm ≪≫
    (asIso (α.app ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K))).symm ≪≫
    (DerivedCategory.quotientCompQhIso S.Modules).app
      (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) 0).app M)

/-- For a finite morphism `f : X ⟶ S`, the structure sheaf `𝒪_X` is `m`-pseudo-coherent relative
to `S` if and only if `f_*𝒪_X` is `m`-pseudo-coherent on `S`.  See also [Stacks, Tag 09UK] and
[Stacks, Tag 09UU]. -/
private theorem isPseudoCoherentFrom_unit_iff_pushforward {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] (m : ℤ) :
    Scheme.Hom.IsPseudoCoherentFrom f
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (SheafOfModules.unit X.ringCatSheaf)) m ↔
      RingedSpace.IsPseudoCoherentFrom (X := S.toRingedSpace)
        ((DerivedCategory.singleFunctor S.Modules 0).obj
          ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))) m := by
  have hrel := Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward f f (𝟙 S)
    (Category.comp_id f)
    ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))
    (isQuasicoherent_homology_singleFunctor _) m
  have habs := Scheme.Hom.derivedPushforwardRelative_iff_pseudoCoherentFrom f (𝟙 S)
    ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) m
  exact hrel.trans (habs.trans
    ⟨fun h ↦ h.of_iso (derivedPushforwardSingleIso f _),
      fun h ↦ h.of_iso (derivedPushforwardSingleIso f _).symm⟩)

/-- **Pseudo-coherence of a finite morphism** ([Stacks, Tag 0AVX]).  A finite morphism of schemes
`f : X ⟶ S` is pseudo-coherent if and only if `f_*𝒪_X`, in degree zero, is a pseudo-coherent object
of `D(𝒪_S)`. -/
@[stacks 0AVX]
theorem pseudoCoherent_iff_isPseudoCoherent_pushforward_unit {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] :
    PseudoCoherent f ↔
      RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
        ((DerivedCategory.singleFunctor S.Modules 0).obj
          ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h := (pseudoCoherent_iff_isModulePseudoCoherent f).mp hf
    refine (RingedSpace.isPseudoCoherent_iff_forall (X := S.toRingedSpace) _).2 fun m ↦ ?_
    exact (isPseudoCoherentFrom_unit_iff_pushforward f m).mp (h.choose_spec m)
  · refine (pseudoCoherent_iff_isModulePseudoCoherent f).mpr ⟨inferInstance, fun m ↦ ?_⟩
    exact (isPseudoCoherentFrom_unit_iff_pushforward f m).mpr
      ((RingedSpace.isPseudoCoherent_iff_forall (X := S.toRingedSpace) _).1 hf m)

end AlgebraicGeometry

end
