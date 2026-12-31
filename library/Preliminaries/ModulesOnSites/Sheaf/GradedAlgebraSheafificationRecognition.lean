/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraSheafificationRecognition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.SliceSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraConstruction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Sheaves of graded algebras that are a sheafification

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite PresheafOfModules

universe v u t a

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {P : ℤ → PresheafOfModules.{a} R₀} (A : GradedAlgebra P)
  {B : SheafOfModules.GradedAlgebra.{t, a} R}
  (g : ∀ n : ℤ, P n ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj (B.piece n))

/-- Let `g : A ⟶ B` be locally bijective in every degree, from a presheaf of graded algebras to a
sheaf. Then the morphisms from the sheafification of `A` are isomorphisms. -/
theorem isIso_descApp
    (hinj : ∀ n : ℤ, Presheaf.IsLocallyInjective J ((toPresheaf R₀).map (g n)))
    (hsurj : ∀ n : ℤ, Presheaf.IsLocallySurjective J ((toPresheaf R₀).map (g n))) (n : ℤ) :
    IsIso (A.descApp α g n) := by
  have he : (PresheafOfModules.sheafificationAdjunction α).homEquiv (P n) (B.piece n) =
      PresheafOfModules.sheafificationHomEquiv α :=
    Equiv.ext fun f ↦ PresheafOfModules.sheafificationAdjunction_homEquiv_apply α f
  have hd : A.descApp α g n =
      ((PresheafOfModules.sheafificationAdjunction α).homEquiv (P n) (B.piece n)).symm (g n) :=
    rfl
  rw [hd, he]
  exact DCAG.SheafOfModules.SliceSheafification.isIso_sheafificationHomEquiv_symm α (g n)
    (hinj n) (hsurj n)

variable
  (hmul : ∀ (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X),
    PresheafOfModules.Hom.app (g (i + j)) X ((A.mul i j).app X x y) =
      (B.mul i j).app X (PresheafOfModules.Hom.app (g i) X x) (PresheafOfModules.Hom.app (g j) X y))
  (hone : ∀ X : Cᵒᵖ, PresheafOfModules.Hom.app (g 0) X (A.one.eval X) = B.one.eval X)

include hmul hone

/-- The homomorphism `A^♯ ⟶ B` of a homomorphism `g : A ⟶ B` from a presheaf of graded algebras to a
sheaf. -/
def descUnitalHom : SheafOfModules.GradedAlgebra.UnitalHom (A.sheafify α) B :=
  (A.existsUnique_desc α g hmul hone).choose

/-- `descUnitalHom` takes the image of a section `s` of `A` to `g(s)`. -/
theorem descUnitalHom_unit (n : ℤ) (X : Cᵒᵖ) (s : (P n).obj X) :
    ((A.descUnitalHom α g hmul hone).app n).val.app X
        (PresheafOfModules.Hom.app (sheafifyUnit α (P n)) X s) =
      PresheafOfModules.Hom.app (g n) X s :=
  (A.existsUnique_desc α g hmul hone).choose_spec.1 n X s

/-- `descUnitalHom` in degree `n` is `descApp`. -/
theorem descUnitalHom_app (n : ℤ) :
    (A.descUnitalHom α g hmul hone).app n = A.descApp α g n :=
  PresheafOfModules.sheafification_hom_ext_apply α fun X s ↦
    (A.descUnitalHom_unit α g hmul hone n X s).trans (A.descApp_unit α g n X s).symm

/-- If `g : A ⟶ B` is locally bijective in every degree, then `A^♯ ⟶ B` is an isomorphism in every
degree. -/
theorem isIso_descUnitalHom_app
    (hinj : ∀ n : ℤ, Presheaf.IsLocallyInjective J ((toPresheaf R₀).map (g n)))
    (hsurj : ∀ n : ℤ, Presheaf.IsLocallySurjective J ((toPresheaf R₀).map (g n))) (n : ℤ) :
    IsIso ((A.descUnitalHom α g hmul hone).app n) := by
  rw [A.descUnitalHom_app α g hmul hone n]
  exact A.isIso_descApp α g hinj hsurj n

/-- Let `g : A ⟶ B` be locally bijective in every degree. If `A^♯` is universal for a property of
morphisms to the part of degree one, then so is `B`. -/
theorem isUniversal_of_locallyBijective
    (hinj : ∀ n : ℤ, Presheaf.IsLocallyInjective J ((toPresheaf R₀).map (g n)))
    (hsurj : ∀ n : ℤ, Presheaf.IsLocallySurjective J ((toPresheaf R₀).map (g n)))
    {F : PresheafOfModules.{a} R₀} (gen : F ⟶ P 1)
    {Pr : ∀ D : SheafOfModules.GradedAlgebra.{t, a} R,
      ((sheafification α).obj F ⟶ D.piece 1) → Prop}
    (hA : SheafOfModules.GradedAlgebra.IsUniversal Pr (A.sheafify α) (A.sheafifyGen α gen))
    (hPr : Pr B (A.sheafifyGen α gen ≫ (A.descUnitalHom α g hmul hone).app 1)) :
    SheafOfModules.GradedAlgebra.IsUniversal Pr B
      (A.sheafifyGen α gen ≫ (A.descUnitalHom α g hmul hone).app 1) :=
  have : ∀ n : ℤ, IsIso ((A.descUnitalHom α g hmul hone).app n) :=
    fun n ↦ A.isIso_descUnitalHom_app α g hmul hone hinj hsurj n
  hA.ofDegreewiseIso (A.descUnitalHom α g hmul hone) hPr

end DCAG.GradedAlgebra
