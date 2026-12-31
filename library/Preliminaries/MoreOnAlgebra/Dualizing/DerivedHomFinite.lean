/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings

/-!
# Derived coextension of scalars and injective dimension

Let `f : A → B` be a homomorphism of rings. Coextension of scalars `Hom_A(B, -)` preserves injective
modules. Its derived functor `RHom_A(B, -)` is computed by K-injective complexes and preserves
complexes with injective amplitude in `[a, b]` and complexes of finite injective dimension.

## Main definitions

* `Dualizing.rightDerivedCoextendObjIso`: for K-injective `I` the object `RHom_A(B, I)` is
  `Hom_A(B, I)`.

## Main results

* `Dualizing.injective_coextendScalars_obj`: coextension of scalars preserves injective modules.
* `Dualizing.hasInjectiveAmplitude_obj`: every derived functor of coextension of scalars preserves
  injective amplitude.
* `Dualizing.hasFiniteInjectiveDimension_derivedHom_obj`: the functor `RHom_A(B, -)` preserves
  finite injective dimension.
* `Dualizing.derivedCategoryBPlus_of_isDualizingComplex`: a dualizing complex is bounded below with
  finite cohomology.

## References

* [Stacks Project, Tag 08XR](https://stacks.math.columbia.edu/tag/08XR)
* [Stacks Project, Tag 070Y](https://stacks.math.columbia.edu/tag/070Y)
* [Stacks Project, Tag 0A5S](https://stacks.math.columbia.edu/tag/0A5S)
* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

section Coextend

variable {A B : Type u} [Ring A] [Ring B]

/-- If `M` is an injective `A`-module, `Hom_A(B, M)` is an injective `B`-module. -/
@[stacks 08XR]
theorem injective_coextendScalars_obj (f : A →+* B) (M : ModuleCat.{max v u} A) [Injective M] :
    Injective ((ModuleCat.coextendScalars.{u, u, max v u} f).obj M) :=
  (ModuleCat.restrictCoextendScalarsAdj.{v, u, u} f).map_injective M inferInstance

/-- If the terms of a complex `I` are injective, so are those of `Hom_A(B, I)`. -/
theorem injective_coextendComplex_obj_X (f : A →+* B)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (hI : ∀ i, Injective (I.X i)) (i : ℤ) :
    Injective (((coextendComplex.{u, u, v} f).obj I).X i) := by
  have := hI i
  exact injective_coextendScalars_obj f (I.X i)

/-- If a complex `I` vanishes below the degree `n`, so does `Hom_A(B, I)`. -/
theorem isStrictlyGE_coextendComplex_obj (f : A →+* B)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (n : ℤ) [I.IsStrictlyGE n] :
    ((coextendComplex.{u, u, v} f).obj I).IsStrictlyGE n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (ModuleCat.coextendScalars.{u, u, max v u} f).map_isZero
    (I.isZero_of_isStrictlyGE n i hi)

/-- If a complex `I` vanishes above the degree `n`, so does `Hom_A(B, I)`. -/
theorem isStrictlyLE_coextendComplex_obj (f : A →+* B)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (n : ℤ) [I.IsStrictlyLE n] :
    ((coextendComplex.{u, u, v} f).obj I).IsStrictlyLE n := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (ModuleCat.coextendScalars.{u, u, max v u} f).map_isZero
    (I.isZero_of_isStrictlyLE n i hi)

end Coextend

section Bounded

open DCAG.InjectiveDimension

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- If the term of a complex in degree `n` vanishes, so does its cohomology. -/
private theorem isZero_homologyFunctor_obj_q_obj_of_isZero_X (I : CochainComplex C ℤ) (n : ℤ)
    (h : IsZero (I.X n)) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj (DerivedCategory.Q.obj I)) := by
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors C n).app I)
  change IsZero (I.homology n)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _ h

/-- If a complex vanishes below the degree `a`, so does its cohomology. -/
theorem isZero_homologyFunctor_obj_q_obj_of_isStrictlyGE (I : CochainComplex C ℤ) (a n : ℤ)
    [I.IsStrictlyGE a] (h : n < a) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj (DerivedCategory.Q.obj I)) :=
  isZero_homologyFunctor_obj_q_obj_of_isZero_X I n (I.isZero_of_isStrictlyGE a n h)

/-- If a complex vanishes above the degree `b`, so does its cohomology. -/
theorem isZero_homologyFunctor_obj_q_obj_of_isStrictlyLE (I : CochainComplex C ℤ) (b n : ℤ)
    [I.IsStrictlyLE b] (h : b < n) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj (DerivedCategory.Q.obj I)) :=
  isZero_homologyFunctor_obj_q_obj_of_isZero_X I n (I.isZero_of_isStrictlyLE b n h)

/-- An object with injective amplitude in `[a, b]` has bounded cohomology. -/
theorem isBounded_of_hasInjectiveAmplitude {K : DerivedCategory C} {a b : ℤ}
    (hK : HasInjectiveAmplitude K a b) : DerivedCategoryB.IsBounded K := by
  obtain ⟨I, hGE, hLE, -, ⟨e⟩⟩ := hK
  have := hGE
  have := hLE
  refine DerivedCategoryB.isBounded_of_iso e.symm ⟨⟨a, fun n hn ↦ ?_⟩, ⟨b, fun n hn ↦ ?_⟩⟩
  · exact isZero_homologyFunctor_obj_q_obj_of_isStrictlyGE I a n hn
  · exact isZero_homologyFunctor_obj_q_obj_of_isStrictlyLE I b n hn

/-- An object of finite injective dimension has bounded cohomology. -/
theorem isBounded_of_hasFiniteInjectiveDimension {K : DerivedCategory C}
    (hK : HasFiniteInjectiveDimension K) : DerivedCategoryB.IsBounded K :=
  let ⟨_, _, hK⟩ := hK
  isBounded_of_hasInjectiveAmplitude hK

end Bounded

/-- A dualizing complex is bounded below with finite cohomology. -/
theorem derivedCategoryBPlus_of_isDualizingComplex {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{max v u} A)} (hK : IsDualizingComplex K) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} A ↦ Module.Finite A M) K :=
  ⟨(isBounded_of_hasFiniteInjectiveDimension hK.finiteInjectiveDimension).1,
    hK.finiteCohomology⟩

section RightDerived

open DCAG.InjectiveDimension

variable {A B : Type u} [Ring A] [Ring B] (f : A →+* B)
  (RF : DerivedCategory (ModuleCat.{max v u} A) ⥤ DerivedCategory (ModuleCat.{max v u} B))
  (α : (ModuleCat.coextendScalars.{u, u, max v u} f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (ComplexShape.up ℤ))]

/-- For a K-injective complex `I` the map from `Hom_A(B, I)` to the value of the derived functor is
an isomorphism. -/
theorem isIso_app_of_isKInjective (I : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (hI : I.IsKInjective) : IsIso (α.app ((HomotopyCategory.quotient _ _).obj I)) := by
  have : EnoughInjectives (ModuleCat.{max v u} A) := ModuleCat.enoughInjectives.{v, u} A
  exact (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    ((ModuleCat.coextendScalars.{u, u, max v u} f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (fun L ↦ by
      obtain ⟨J, q, hq, hJ⟩ := CochainComplex.exists_quasiIso_isKInjective L
      exact ⟨J, q, hJ, hq⟩)).2 DerivedCategory.Qh RF α I hI

/-- For a K-injective complex `I` the value of the derived functor is the complex `Hom_A(B, I)`. -/
noncomputable def rightDerivedCoextendObjIso (I : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (hI : I.IsKInjective) :
    RF.obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj ((coextendComplex.{u, u, v} f).obj I) :=
  have := isIso_app_of_isKInjective f RF α I hI
  RF.mapIso ((DerivedCategory.quotientCompQhIso (ModuleCat.{max v u} A)).app I).symm ≪≫
    (asIso (α.app ((HomotopyCategory.quotient _ _).obj I))).symm ≪≫
    DerivedCategory.Qh.mapIso
      (((ModuleCat.coextendScalars.{u, u, max v u} f).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app I) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{max v u} B)).app _

include f α in
/-- If `K` has injective amplitude in `[a, b]`, so has the value of the derived functor of
coextension of scalars at `K`. -/
theorem hasInjectiveAmplitude_obj {K : DerivedCategory (ModuleCat.{max v u} A)} {a b : ℤ}
    (hK : HasInjectiveAmplitude K a b) : HasInjectiveAmplitude (RF.obj K) a b := by
  obtain ⟨I, hGE, hLE, hinj, ⟨e⟩⟩ := hK
  have := hGE
  have := hLE
  have := hinj
  exact ⟨(coextendComplex.{u, u, v} f).obj I,
    isStrictlyGE_coextendComplex_obj f I a,
    isStrictlyLE_coextendComplex_obj f I b,
    injective_coextendComplex_obj_X f I hinj,
    ⟨RF.mapIso e ≪≫
      rightDerivedCoextendObjIso f RF α I (CochainComplex.isKInjective_of_injective I a)⟩⟩

end RightDerived

section DerivedHom

open DCAG.InjectiveDimension

variable {A B : Type u} [Ring A] [Ring B]

/-- If `K` has injective amplitude in `[a, b]`, so has `RHom_A(B, K)`. -/
theorem hasInjectiveAmplitude_derivedHom_obj (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{max v u} A)} {a b : ℤ}
    (hK : HasInjectiveAmplitude K a b) :
    HasInjectiveAmplitude ((derivedHom.{u, v, u} f).obj K) a b := by
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{u, v, u} f
  exact hasInjectiveAmplitude_obj f _
    (((ModuleCat.coextendScalars.{u, u, max v u} f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (ComplexShape.up ℤ))) hK

/-- If `K` has finite injective dimension, so has `RHom_A(B, K)`. -/
theorem hasFiniteInjectiveDimension_derivedHom_obj (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{max v u} A)}
    (hK : HasFiniteInjectiveDimension K) :
    HasFiniteInjectiveDimension ((derivedHom.{u, v, u} f).obj K) :=
  let ⟨a, b, hK⟩ := hK
  ⟨a, b, hasInjectiveAmplitude_derivedHom_obj f hK⟩

end DerivedHom

end Dualizing
