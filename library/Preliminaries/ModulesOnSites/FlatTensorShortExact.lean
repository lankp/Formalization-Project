/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatTensorShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Presheaf.FlatFreeYoneda
public import Preliminaries.ModulesOnSites.ExtensionByZeroGenerators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Tensoring a short exact sequence with a flat cokernel

A short exact sequence of sheaves of modules on a ringed small site whose final term is flat
stays short exact after tensoring with an arbitrary sheaf of modules.

## Main results

* `DCAG.SheafOfModules.FlatTensorShortExact.isFlat_extensionByZero_unit`: the extension by
  zero `j_{U!}O_U` of the structure sheaf of `U` is flat.
* `DCAG.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat`: every sheaf of `O`-modules
  is a quotient of a flat sheaf of `O`-modules.

## Implementation notes

Right exactness of `· ⊗_O ·` in each variable holds because `Mod(O)` is symmetric monoidal
closed, so each `M ⊗_O ·` is a left adjoint. It remains to show that the left-hand map stays a
monomorphism.

Resolve `G` by a flat `G'`, so that with `K = ker(G' → G)` there is a 3x3 diagram of tensor
products `S.Xᵢ ⊗_O G_j`. Its `G'` row is short exact because `G'` is flat, its `S.X₃` column is
short exact because `S.X₃` is flat, and every other row and column is right exact. The snake
lemma applied to the columns at `S.X₂` and `S.X₃` shows that their kernel row is exact; the four
lemma against the `S.X₁` column then gives the monomorphism. Flatness of `S.X₃` is used only as
exactness of `· ⊗_O S.X₃` on the kernel presentation of `G`, transported to `S.X₃ ⊗_O ·` by the
symmetry `flipIso`.

The site is small and all universes are equal to its object universe.

## References

* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.SheafOfModules.FlatTensorShortExact

/-- `Mono` is closed under composition, with every argument explicit. -/
lemma mono_comp' {A : Type*} [Category* A] {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Mono f) (hg : Mono g) : Mono (f ≫ g) := by
  have := hf
  have := hg
  exact mono_comp f g

/-- `Mono` descends along a factorization, with every argument explicit. -/
lemma mono_of_fac {A : Type*} [Category* A] [Abelian A] {X Y Z : A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hf : f ≫ g = h) (hh : Mono h) : Mono f := by
  have : Mono (f ≫ g) := by rwa [hf]
  exact mono_of_mono f g

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory

/-- The functor `M ⊗_O -` preserves finite colimits. -/
instance preservesFiniteColimits_sheafTensor_obj
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The functor `- ⊗_O M` preserves finite colimits. -/
instance preservesFiniteColimits_sheafTensor_flip_obj
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.obj M) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The symmetry isomorphism of functors `M ⊗_O - ≅ - ⊗_O M`. -/
def flipIso (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj M ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.obj M :=
  ((SheafOfModules.sheafTensorNatIso R).app M).symm ≪≫
    BraidedCategory.tensorLeftIsoTensorRight M ≪≫
    ((flipFunctor _ _ _).mapIso (SheafOfModules.sheafTensorNatIso R)).app M

/-- For a flat sheaf of modules `F`, the functor `F ⊗_O -` preserves finite limits. -/
lemma preservesFiniteLimits_sheafTensor_obj_of_isFlat
    (F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) F) :
    PreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).obj F) :=
  ((exactFunctor _ _).prop_of_iso (flipIso R F).symm
    (DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R F
      |>.1 hF)).1

/-- The extension by zero `j_{U!}O_U` of the structure sheaf of `U` is a flat sheaf of
`O`-modules. -/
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
