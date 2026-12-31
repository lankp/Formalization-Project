/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeKFlat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor
import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
import Preliminaries.Tags.StacksAttribute

/-!
# Tensor products of associated complexes on an affine scheme

Let `R` be a commutative ring and `M`, `K` complexes of `R`-modules. The complex on `Spec R`
associated with the tensor product `M ⊗_R K` is the tensor product of the associated complexes.

## Main definitions

* `AlgebraicGeometry.affineTensorComplexIso`: the isomorphism, with its value on each summand
  `Mⁱ ⊗ Kʲ`.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

-- The locally small derived categories of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Functor DCAG.SheafOfModules.Tensor

universe u

attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

namespace AlgebraicGeometry

/-! ### The tensor product of two modules -/

/-- The functor `M ↦ M̃` to the category of `𝒪_{Spec R}`-modules in which the tensor product is
defined. -/
private abbrev tildeF (R : CommRingCat.{u}) : ModuleCat.{u} R ⥤ SpecModules R :=
  tilde.functor R

/-- The functor `M ↦ M̃` is additive. -/
private instance tildeF_additive (R : CommRingCat.{u}) : (tildeF R).Additive :=
  inferInstanceAs (tilde.functor R).Additive

/-- The functor `M ↦ M̃` preserves the direct sums of a total complex. -/
private instance tildeF_preservesCoproducts (R : CommRingCat.{u}) (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n})) (tildeF R) :=
  inferInstanceAs (PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n})) (tilde.functor R))

/-- The complex of `𝒪_{Spec R}`-modules associated with a complex of `R`-modules. -/
private abbrev tildeC (R : CommRingCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (SpecModules R) ℤ :=
  (tildeF R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The morphism `f̃ ⊗ g̃` is the composite of `f̃ ⊗ Ñ` and `M̃' ⊗ g̃`. -/
private lemma tildeTensorSheafMap_eq (R : CommRingCat.{u}) {M M' N N' : ModuleCat.{u} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    tildeTensorSheafMap R f g =
      ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).map
          ((tildeF R).map f)).app ((tildeF R).obj N) ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).obj ((tildeF R).obj M')).map
          ((tildeF R).map g) := by
  have key : ((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} (specCommRingSheaf R).obj).map
          (tilde.map f).val).app (tilde N).val ≫
        ((PresheafOfModules.tensorBifunctor.{u, u, u, u, u}
          (specCommRingSheaf R).obj).obj (tilde M').val).map
          (tilde.map g).val =
      PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := (Spec R).presheaf)
        (tilde.map f).val (tilde.map g).val :=
    (MonoidalCategory.tensorHom_def
      (C := PresheafOfModules.{u} ((Spec R).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
      (tilde.map f).val (tilde.map g).val).symm
  exact (congrArg (sheafification (specCommRingSheaf R)).map key.symm).trans
    (Functor.map_comp _ _ _)

/-- The isomorphism of the module associated with `M ⊗ N` with `M̃ ⊗ Ñ` ([Stacks, Tag 01I8]). -/
private def tildeTensorIsoF (R : CommRingCat.{u}) (M N : ModuleCat.{u} R) :
    (tildeF R).obj (((curriedTensor (ModuleCat.{u} R)).obj M).obj N) ≅
      ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).obj ((tildeF R).obj M)).obj
        ((tildeF R).obj N) :=
  tildeTensorIso R M N

/-- The isomorphism `tildeTensorIsoF` is natural in both variables. -/
private lemma tildeTensorIsoF_natural (R : CommRingCat.{u}) {M M' N N' : ModuleCat.{u} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (tildeF R).map (f ⊗ₘ g) ≫ (tildeTensorIsoF R M' N').hom =
      (tildeTensorIsoF R M N).hom ≫
        (((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).map
            ((tildeF R).map f)).app ((tildeF R).obj N) ≫
          ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).obj ((tildeF R).obj M')).map
            ((tildeF R).map g)) := by
  rw [← tildeTensorSheafMap_eq]
  exact tildeTensorIso_natural R f g

/-- The isomorphism `tildeTensorIsoF` is natural in the first variable. -/
private lemma tildeTensorIsoF_naturality_left (R : CommRingCat.{u})
    {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    (tildeF R).map (((curriedTensor (ModuleCat.{u} R)).map f).app N) ≫
        (tildeTensorIsoF R M' N).hom =
      (tildeTensorIsoF R M N).hom ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).map
          ((tildeF R).map f)).app ((tildeF R).obj N) := by
  have h := tildeTensorIsoF_natural R f (𝟙 N)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  rwa [MonoidalCategory.tensorHom_id] at h

/-- The isomorphism `tildeTensorIsoF` is natural in the second variable. -/
private lemma tildeTensorIsoF_naturality_right (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (tildeF R).map (((curriedTensor (ModuleCat.{u} R)).obj M).map g) ≫
        (tildeTensorIsoF R M N').hom =
      (tildeTensorIsoF R M N).hom ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).obj ((tildeF R).obj M)).map
          ((tildeF R).map g) := by
  have h := tildeTensorIsoF_natural R (𝟙 M) g
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h
  rwa [MonoidalCategory.id_tensorHom] at h

/-! ### The tensor product of two complexes -/

/-- The isomorphism of the complex associated with `M ⊗ K` with the tensor product of the associated
complexes. -/
private abbrev affineTotalIso (R : CommRingCat.{u})
    (M K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tildeC R).obj (M ⊗ K) ≅
      ((tensorComplex.{u, u, u} (specCommRingSheaf R)).obj ((tildeC R).obj M)).obj
        ((tildeC R).obj K) :=
  Functor.mapBifunctorTotalIso (curriedTensor (ModuleCat.{u} R))
    (sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)) (tildeF R) (tildeF R) (tildeF R)
    (tildeTensorIsoF R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (tildeTensorIsoF_naturality_left R) (tildeTensorIsoF_naturality_right R) M K

/-- The isomorphism of the complex on `Spec R` associated with `M ⊗_R K` with the tensor product of
the associated complexes, and its value on the summand `Mⁱ ⊗ Kʲ`. -/
@[stacks 08DX "part (2), for tensor products of complexes", no_expose]
public def affineTensorComplexIso (R : CommRingCat.{u})
    (M K : CochainComplex (ModuleCat.{u} R) ℤ) :
    { e : tildeComplexMod (A := R) (M ⊗ K) ≅
        ((tensorComplex.{u, u, u} (specCommRingSheaf R)).obj (tildeComplexMod (A := R) M)).obj
          (tildeComplexMod (A := R) K) //
      ∀ (i j n : ℤ) (h : i + j = n),
        (tilde.functor R).map (HomologicalComplex.ιMapBifunctor M K
            (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) i j n h) ≫ e.hom.f n =
          (tildeTensorIso R (M.X i) (K.X j)).hom ≫
            HomologicalComplex.ιMapBifunctor (tildeComplexMod (A := R) M)
              (tildeComplexMod (A := R) K)
              (sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)) (ComplexShape.up ℤ) i j n h } :=
  ⟨affineTotalIso R M K, fun i j n h ↦
    Functor.ι_mapBifunctorTotalIso_hom (curriedTensor (ModuleCat.{u} R))
      (sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)) (tildeF R) (tildeF R) (tildeF R)
      (tildeTensorIsoF R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (tildeTensorIsoF_naturality_left R) (tildeTensorIsoF_naturality_right R) M K i j n h⟩

/-! ### The derived comparison -/

namespace StandardDerivedModuleCat

/-- The derived category of `R`-modules in a larger universe. -/
scoped instance hasDerivedCategory (R : Type u) [CommRing R] :
    HasDerivedCategory.{u + 1} (ModuleCat.{u} R) := HasDerivedCategory.standard _

end StandardDerivedModuleCat

end AlgebraicGeometry

end
