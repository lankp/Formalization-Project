/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedForgetful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.Tags.StacksAttribute

/-!
# The forgetful functor on derived categories

The underlying complex of a right differential graded `A`-module gives the forgetful functor
`D(A, d) ⥤ D(ModuleCat R)`. It preserves cohomology and reflects isomorphisms.

## Main definitions

* `DifferentialGradedModule.forgetHomotopyToDerivedCategory`: the functor `K(A, d) ⥤ D(ModuleCat R)`
* `DifferentialGradedModule.derivedForget`: the forgetful functor `D(A, d) ⥤ D(ModuleCat R)`

## Main results

* `DifferentialGradedModule.derivedForget_reflectsIsomorphisms`: the forgetful functor reflects
  isomorphisms

## References

* [Stacks Project, Tag 09LK](https://stacks.math.columbia.edu/tag/09LK)
* [Stacks Project, Tag 09KX](https://stacks.math.columbia.edu/tag/09KX)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Homotopic homomorphisms of differential graded modules have the same image in the derived
category of cochain complexes. -/
theorem Q_map_toCochainMap_eq_of_homotopy {M N : DifferentialGradedModule.{u, u, u} A}
    {f g : M ⟶ N} (h : Homotopy f g) :
    DerivedCategory.Q.map ((forgetToCochainComplex A).map f) =
      DerivedCategory.Q.map ((forgetToCochainComplex A).map g) := by
  have hq : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map
        ((forgetToCochainComplex A).map f) =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map
        ((forgetToCochainComplex A).map g) :=
    HomotopyCategory.eq_of_homotopy _ _ (h.toCochainHomotopy)
  have h₁ := DerivedCategory.quotientCompQhIso_hom_naturality ((forgetToCochainComplex A).map f)
  have h₂ := DerivedCategory.quotientCompQhIso_hom_naturality ((forgetToCochainComplex A).map g)
  rw [hq] at h₁
  rw [h₁] at h₂
  exact (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app _)).mp h₂

/-- The underlying complex of a differential graded module, read in the derived category of
cochain complexes of `R`-modules, as a functor on the homotopy category `K(A, d)`. -/
def forgetHomotopyToDerivedCategory :
    HomotopyCategory.{u, u, u} A ⥤ DerivedCategory (ModuleCat.{u} R) :=
  CategoryTheory.Quotient.lift (homotopyRel A) (forgetToCochainComplex A ⋙ DerivedCategory.Q)
    (fun _ _ _ _ h ↦ Q_map_toCochainMap_eq_of_homotopy A h.some)

/-- Reading a differential graded module in `D(ModuleCat R)` through the homotopy category gives
its underlying complex. -/
def forgetHomotopyToDerivedCategoryIso :
    toHomotopyCategory.{u, u, u} A ⋙ forgetHomotopyToDerivedCategory A ≅
      forgetToCochainComplex A ⋙ DerivedCategory.Q :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- The quasi-isomorphisms of `K(A, d)` are inverted by the underlying-complex functor into
`D(ModuleCat R)`. -/
theorem quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory :
    (quasiIsomorphisms A).IsInvertedBy (forgetHomotopyToDerivedCategory A) := by
  rintro ⟨M⟩ ⟨N⟩ f hf
  induction f using Quot.inductionOn with
  | h g =>
    have : QuasiIso ((forgetToCochainComplex A).map g) := hf g rfl
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((forgetToCochainComplex A).map g)))

/-- The forgetful functor `D(A, d) ⥤ D(ModuleCat R)`: the underlying complex of a differential
graded module, descended through the localization at the quasi-isomorphisms. -/
def derivedForget : derivedCategory A ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift (forgetHomotopyToDerivedCategory A)
    (quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory A) (quasiIsomorphisms A).Q

/-- The forgetful functor on derived categories, precomposed with the localization functor
`K(A, d) ⥤ D(A, d)`, is the underlying-complex functor on `K(A, d)`. -/
def derivedForgetFactorization :
    (quasiIsomorphisms A).Q ⋙ derivedForget A ≅ forgetHomotopyToDerivedCategory A :=
  Localization.fac _ (quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory A) _

private theorem isIso_derivedForget_map_Q_map_iff {X Y : HomotopyCategory.{u, u, u} A}
    (f : X ⟶ Y) :
    IsIso ((derivedForget A).map ((quasiIsomorphisms A).Q.map f)) ↔ quasiIsomorphisms A f := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ ?_⟩
  · rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    refine (NatIso.isIso_map_iff (forgetHomotopyToDerivedCategoryIso A) g).mp ?_
    change IsIso ((forgetHomotopyToDerivedCategory A).map
      ((toHomotopyCategory.{u, u, u} A).map g))
    rw [hg]
    exact (NatIso.isIso_map_iff (derivedForgetFactorization A) f).mp h
  · have := Localization.inverts (quasiIsomorphisms A).Q (quasiIsomorphisms A) f h
    infer_instance

/-- A morphism of `D(A, d)` is an isomorphism if and only if its image in `D(ModuleCat R)` is one.
-/
theorem isIso_iff_isIso_derivedForget_map {X Y : derivedCategory A} (φ : X ⟶ Y) :
    IsIso φ ↔ IsIso ((derivedForget A).map φ) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have := Localization.essSurj (quasiIsomorphisms A).Q (quasiIsomorphisms A)
  let eX := (quasiIsomorphisms A).Q.objObjPreimageIso X
  let eY := (quasiIsomorphisms A).Q.objObjPreimageIso Y
  obtain ⟨α, hα⟩ := Localization.exists_leftFraction (quasiIsomorphisms A).Q
    (quasiIsomorphisms A) (eX.hom ≫ φ ≫ eY.inv)
  have hfac : (eX.hom ≫ φ ≫ eY.inv) ≫ (quasiIsomorphisms A).Q.map α.s =
      (quasiIsomorphisms A).Q.map α.f := by
    rw [hα]
    exact MorphismProperty.LeftFraction.map_comp_map_s α _ _
  have hs : IsIso ((quasiIsomorphisms A).Q.map α.s) :=
    Localization.inverts (quasiIsomorphisms A).Q (quasiIsomorphisms A) _ α.hs
  have hUf : IsIso ((derivedForget A).map ((quasiIsomorphisms A).Q.map α.f)) := by
    rw [← hfac]
    simp only [Functor.map_comp]
    infer_instance
  have hf : IsIso ((quasiIsomorphisms A).Q.map α.f) :=
    Localization.inverts (quasiIsomorphisms A).Q (quasiIsomorphisms A) _
      ((isIso_derivedForget_map_Q_map_iff A α.f).mp hUf)
  have : IsIso ((eX.hom ≫ φ ≫ eY.inv) ≫ (quasiIsomorphisms A).Q.map α.s) := by rwa [hfac]
  have := IsIso.of_isIso_comp_right (eX.hom ≫ φ ≫ eY.inv) ((quasiIsomorphisms A).Q.map α.s)
  rw [show φ = eX.inv ≫ (eX.hom ≫ φ ≫ eY.inv) ≫ eY.hom by simp]
  infer_instance

/-- The forgetful functor `D(A, d) ⥤ D(ModuleCat R)` reflects isomorphisms. -/
instance derivedForget_reflectsIsomorphisms : (derivedForget A).ReflectsIsomorphisms where
  reflects φ _ := (isIso_iff_isIso_derivedForget_map A φ).mpr inferInstance

end DifferentialGradedModule

end
