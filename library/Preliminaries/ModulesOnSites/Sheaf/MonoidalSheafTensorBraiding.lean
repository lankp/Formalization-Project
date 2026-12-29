/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensorBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# The commutativity constraint of `Mod(O)` is the braiding of the sheafified tensor product

`SheafOfModules.monoidalCategorySheafTensor` re-seats the symmetric monoidal structure of
`Mod(O)` on `DCAG.SheafOfModules.Tensor.sheafTensor`, the bifunctor
`(ℱ, 𝒢) ↦ (ℱ ⊗_{pre} 𝒢)^#`, so that its tensor product *is* that bifunctor.  Its
commutativity constraint is then the braiding of the localized structure conjugated by the
re-seating isomorphism (`CategoryTheory.MonoidalCategory.reseatSymmetric_braiding`), and
nothing said what that conjugate is.

`DCAG.SheafOfModules.Tensor.sheafTensorBraiding` is the other, independently constructed,
symmetry of the same bifunctor: the sectionwise symmetry of the tensor product of modules,
whiskered through sheafification and the forgetful functor.  **The two agree**, and this file
proves it.

The identification is what lets a statement about the Koszul symmetry of total tensor
complexes — which is built from `sheafTensorBraiding` — be read as a statement about the
commutativity constraint `β_` of `Comp(Mod(O))`, and conversely.

## Main definitions

* `SheafOfModules.sheafifyMod_braided`: module sheafification is a *braided* monoidal functor,
  not merely a monoidal one.  This is Mathlib's braided structure on a localized monoidal
  category, re-exhibited at the spelling `DCAG.SheafOfModules.Tensor.sheafifyMod`.

## Main results

* `CategoryTheory.MonoidalCategory.braiding_conj_of_laxBraided`: a lax braided functor carries
  the braiding of its source to the braiding of its target, read through a pair of
  isomorphisms identifying the images with given objects.

## Implementation notes

The braided-functor condition of `Mathlib.CategoryTheory.Monoidal.Braided.Basic` is
`CategoryTheory.Functor.LaxBraided.braided`, whose `μ` is the one of the `LaxBraided`
instance's own `LaxMonoidal` field.  `braiding_conj_of_laxBraided` therefore takes that
condition as a *hypothesis* rather than as an instance: in the application below the ambient
`LaxMonoidal` instance is `SheafOfModules.sheafification_monoidal` and the braided one is
`SheafOfModules.sheafifyMod_braided`, which are definitionally equal but not syntactically so,
and a `rewrite` keyed on the instance of the class does not fire across that gap while an
`exact` does.

`Mod(O)` carries two monoidal structures here — the localized one of
`library/Preliminaries/ModulesOnSites/Sheaf/Monoidal.lean` and the re-seated one — so the
final statement names the second by `@`-application, as everything in
`library/Preliminaries/ModulesOnSites/Sheaf/MonoidalSheafTensor.lean` does.

## References

* [Stacks Project, Tag 06Y9](https://stacks.math.columbia.edu/tag/06Y9)
* [Stacks Project, Tag 0FPQ](https://stacks.math.columbia.edu/tag/0FPQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

universe v u

namespace CategoryTheory

/-- If `i.hom ≫ q = p` then `i.inv ≫ p = q`: cancelling an isomorphism off the front of an
equation. -/
theorem Iso.inv_comp_of_hom_comp_eq {E : Type*} [Category E] {a b c : E} (i : a ≅ b)
    (p : a ⟶ c) (q : b ⟶ c) (h : i.hom ≫ q = p) : i.inv ≫ p = q := by
  rw [← h, i.inv_hom_id_assoc]

namespace MonoidalCategory

/-- **A lax braided functor conjugates the braiding of its source to the braiding of its
target**, read through a pair of isomorphisms `cM`, `cN` identifying the images of the two
objects with given objects of the target.

The braided condition itself is the hypothesis `h`; see the implementation notes of this
module for why it is not taken as an instance. -/
theorem braiding_conj_of_laxBraided {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (F : A ⥤ B) [F.LaxMonoidal] {M N : B} {P Q : A}
    (cM : F.obj P ≅ M) (cN : F.obj Q ≅ N)
    (h : μ F P Q ≫ F.map (β_ P Q).hom = (β_ (F.obj P) (F.obj Q)).hom ≫ μ F Q P) :
    (cM.inv ⊗ₘ cN.inv) ≫ μ F P Q ≫ F.map (β_ P Q).hom =
      (β_ M N).hom ≫ (cN.inv ⊗ₘ cM.inv) ≫ μ F Q P := by
  rw [h, BraidedCategory.braiding_naturality_assoc]

end MonoidalCategory

end CategoryTheory

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] monoidalCategory
  symmetricCategory

/-- **Module sheafification is a braided monoidal functor.**  `Mod(O)` is the localization of
presheaves of modules at the local isomorphisms, with the localized monoidal structure, and the
localization functor of a braided monoidal category is braided
(`CategoryTheory.Localization.Monoidal`).  This re-exhibits that instance at the spelling
`DCAG.SheafOfModules.Tensor.sheafifyMod`, exactly as
`SheafOfModules.sheafification_monoidal` does for the monoidal structure. -/
@[instance_reducible]
def sheafifyMod_braided : (PresheafOfModules.sheafification
    (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
    (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).Braided := by
  let : (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).IsMonoidal :=
    DCAG.SheafOfModules.isMonoidal_localIso (𝒪 := R.obj)
  exact (inferInstance : (Localization.Monoidal.toMonoidalCategory
    (L := PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
    (W := J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (Iso.refl _)).Braided)

end SheafOfModules

end
