/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatTensorShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ExtensionByZeroGenerators
public import Preliminaries.ModulesOnSites.Presheaf.FlatFreeYoneda
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Tensor

/-!
# Flat resolutions of sheaves of modules

Let `O` be a sheaf of commutative rings on a small site.

## Main results

* `DCAG.SheafOfModules.FlatTensorShortExact.isFlat_extensionByZero_unit`: the extension by zero
  `j_{U!} O_U` is flat.
* `DCAG.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat`: every sheaf of `O`-modules is a
  quotient of a flat one.

## References

* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.SheafOfModules.FlatTensorShortExact

/-- The composite of two monomorphisms is a monomorphism, with all arguments explicit. -/
lemma mono_comp' {A : Type*} [Category* A] {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Mono f) (hg : Mono g) : Mono (f ≫ g) := by
  have := hf
  have := hg
  exact mono_comp f g

/-- If `f ≫ g = h` is a monomorphism, then so is `f`. -/
lemma mono_of_fac {A : Type*} [Category* A] [Abelian A] {X Y Z : A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hf : f ≫ g = h) (hh : Mono h) : Mono f := by
  have : Mono (f ≫ g) := by rwa [hf]
  exact mono_of_mono f g

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory

/-- The functor `M ⊗ -` preserves finite colimits. -/
instance preservesFiniteColimits_sheafTensor_obj
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The functor `- ⊗ M` preserves finite colimits. -/
instance preservesFiniteColimits_sheafTensor_flip_obj
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.obj M) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The symmetry `M ⊗ - ≅ - ⊗ M`. -/
def flipIso (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.obj M :=
  ((SheafOfModules.sheafTensorNatIso R).app M).symm ≪≫
    BraidedCategory.tensorLeftIsoTensorRight M ≪≫
    ((flipFunctor _ _ _).mapIso (SheafOfModules.sheafTensorNatIso R)).app M

/-- If `F` is flat, then the functor `F ⊗ -` preserves finite limits. -/
lemma preservesFiniteLimits_sheafTensor_obj_of_isFlat
    (F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) F) :
    PreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F) :=
  ((exactFunctor _ _).prop_of_iso (flipIso R F).symm
    (DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R F
      |>.1 hF)).1

/-- The extension by zero `j_{U!} O_U` of the structure sheaf of `U` is flat. -/
theorem isFlat_extensionByZero_unit (U : C) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R)
      ((SheafOfModules.extensionByZero (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) U).obj
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).over U))) := by
  have hinj : Presheaf.IsLocallyInjective J
      (AlgebraicGeometry.SheafOfModules.associatedRingMap J (𝟙 R.obj)) :=
    Presheaf.isLocallyInjective_of_injective J _ (fun _ _ _ h ↦ h)
  have hsurj : Presheaf.IsLocallySurjective J
      (AlgebraicGeometry.SheafOfModules.associatedRingMap J (𝟙 R.obj)) :=
    Presheaf.isLocallySurjective_of_surjective J _ (fun _ x ↦ ⟨x, rfl⟩)
  have hsheaf : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R)
      (SheafOfModules.sheafifiedFreeYoneda
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) U) :=
    DCAG.SheafOfModules.FlatSheafification.isFlat_sheafification J
      (O := R.obj) (Osharp := R)
      (AlgebraicGeometry.SheafOfModules.associatedRingMap J (𝟙 R.obj)) _
      (DCAG.PresheafOfModules.FlatFreeYoneda.isFlat_freeYoneda R.obj U)
  exact (DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R _).2
    ((exactFunctor _ _).prop_of_iso
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.mapIso
        (SheafOfModules.extensionByZeroIsoSheafifiedFreeYoneda
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) U).symm)
      ((DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R _).1
        hsheaf))

/-- Every sheaf of `O`-modules is a quotient of a flat sheaf of `O`-modules. -/
theorem exists_epi_from_flat
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    ∃ (P : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) (π : P ⟶ M),
      AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) P ∧ Epi π :=
  ⟨_, SheafOfModules.fromGenerators (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) M,
    DCAG.SheafOfModules.FlatCoproduct.isFlat_coproduct.{u, u} _
      (fun i ↦ isFlat_extensionByZero_unit R i.1),
    SheafOfModules.epi_fromGenerators _ M⟩

end DCAG.SheafOfModules.FlatTensorShortExact
