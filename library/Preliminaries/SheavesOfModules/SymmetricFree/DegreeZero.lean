/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricFree/DegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction

/-!
# The symmetric algebra in degree zero

## Main definitions

* `PresheafOfModules.symmetricAlgebraPieceZeroEquiv`: on sections, the symmetric algebra of a
  presheaf of modules in degree zero is the ring.
* `PresheafOfModules.symmetricAlgebraPieceZeroIso`: the symmetric algebra of a presheaf of modules
  in degree zero is the structure presheaf.
* `SheafOfModules.sheafifiedSymmetricPieceZeroIso`: the symmetric algebra of a sheaf of modules in
  degree zero is the structure sheaf.
* `SheafOfModules.sheafifiedSymmetricPieceZeroPresentation`: a presentation of the symmetric algebra
  of a sheaf of modules in degree zero.

## Main results

* `SymmetricAlgebra.algebraMap_mem_symmetricPowerInt_zero`: a scalar has degree zero in the
  symmetric algebra.
* `SymmetricAlgebra.algebraMap_algebraMapInv_of_mem_symmetricPowerInt_zero`: an element of degree
  zero of the symmetric algebra is a scalar.
* `SymmetricAlgebra.algebraMapInv_mapₛₗ_of_mem_symmetricPowerInt_zero`: on degree zero, a semilinear
  morphism of symmetric algebras is the homomorphism of the rings.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe v u w

/-! ## Degree zero of the symmetric algebra of a module -/

namespace SymmetricAlgebra

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- A scalar has degree zero in the symmetric algebra. -/
theorem algebraMap_mem_symmetricPowerInt_zero (r : R) :
    algebraMap R (SymmetricAlgebra R M) r ∈ SymPow.symmetricPowerInt 0 R M :=
  (SymPow.symmetricPowerInt_zero_eq_one R M).symm ▸ Submodule.mem_one.mpr ⟨r, rfl⟩

/-- An element of degree zero of the symmetric algebra is a scalar. -/
theorem algebraMap_algebraMapInv_of_mem_symmetricPowerInt_zero {x : SymmetricAlgebra R M}
    (hx : x ∈ SymPow.symmetricPowerInt 0 R M) :
    algebraMap R (SymmetricAlgebra R M) (algebraMapInv x) = x := by
  rw [SymPow.symmetricPowerInt_zero_eq_one] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
  exact congrArg (algebraMap R (SymmetricAlgebra R M)) (algebraMap_leftInverse M r)

/-- On degree zero, a semilinear morphism of symmetric algebras is the homomorphism of the rings. -/
theorem algebraMapInv_mapₛₗ_of_mem_symmetricPowerInt_zero {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] (φ : R →+* S) (u : M →ₛₗ[φ] N) {x : SymmetricAlgebra R M}
    (hx : x ∈ SymPow.symmetricPowerInt 0 R M) :
    algebraMapInv (mapₛₗ φ u x) = φ (algebraMapInv x) := by
  conv_lhs => rw [← algebraMap_algebraMapInv_of_mem_symmetricPowerInt_zero R M hx]
  rw [mapₛₗ_algebraMap, algebraMap_leftInverse]

end SymmetricAlgebra

/-! ## Degree zero of the sectionwise symmetric algebra -/

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- On sections, the symmetric algebra of a presheaf of modules in degree zero is the ring. -/
noncomputable def symmetricAlgebraPieceZeroEquiv (X : Cᵒᵖ) :
    (symPowInt (0 : ℤ) F).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      ((O ⋙ forget₂ _ RingCat).obj X) where
  toFun x := SymmetricAlgebra.algebraMapInv (symPowIntVal x)
  map_add' x y := map_add _ _ _
  map_smul' r x := by
    change SymmetricAlgebra.algebraMapInv (r • symPowIntVal x) = _
    exact map_smul _ _ _
  invFun r := ⟨algebraMap _ _ r, SymmetricAlgebra.algebraMap_mem_symmetricPowerInt_zero _ _ r⟩
  left_inv x := Subtype.ext
    (SymmetricAlgebra.algebraMap_algebraMapInv_of_mem_symmetricPowerInt_zero _ _
      (x : ↥(SymPow.symmetricPowerInt (0 : ℤ) _ _)).2)
  right_inv r := SymmetricAlgebra.algebraMap_leftInverse _ r

/-- The symmetric algebra of a presheaf of modules in degree zero is the structure presheaf. -/
noncomputable def symmetricAlgebraPieceZeroIso :
    symPowInt (0 : ℤ) F ≅ unit (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := by
  refine isoMk (fun X ↦ (symmetricAlgebraPieceZeroEquiv F X).toModuleIso) ?_
  intro X Y f
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact SymmetricAlgebra.algebraMapInv_mapₛₗ_of_mem_symmetricPowerInt_zero _ _ _
    (F.restrictₛₗ f) (x : ↥(SymPow.symmetricPowerInt (0 : ℤ) _ _)).2

/-- On sections, `symmetricAlgebraPieceZeroIso` is `SymmetricAlgebra.algebraMapInv`. -/
theorem symmetricAlgebraPieceZeroIso_hom_apply (X : Cᵒᵖ)
    (x : (symPowInt (0 : ℤ) F).obj X) :
    Hom.app (symmetricAlgebraPieceZeroIso F).hom X x =
      SymmetricAlgebra.algebraMapInv (symPowIntVal x) := rfl

end PresheafOfModules

namespace SheafOfModules

/-! ## Degree zero of the symmetric algebra of a sheaf of modules -/

section Sheafified

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- The symmetric algebra of a sheaf of modules in degree zero is the structure sheaf. -/
noncomputable def sheafifiedSymmetricPieceZeroIso :
    (sheafifiedSymmetricAlgebra J F).piece 0 ≅ SheafOfModules.unit (toRingCat J Osharp) :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).mapIso
      (PresheafOfModules.symmetricAlgebraPieceZeroIso F.val) ≪≫
    PresheafOfModules.sheafifyCounitIso (𝟙 (toRingCat J Osharp).obj)
      (SheafOfModules.unit (toRingCat J Osharp))

/-- A presentation of the symmetric algebra of a sheaf of modules in degree zero. -/
noncomputable def sheafifiedSymmetricPieceZeroPresentation [HasSheafify J AddCommGrpCat.{w}] :
    ((sheafifiedSymmetricAlgebra J F).piece 0).Presentation :=
  Presentation.ofIsIso (sheafifiedSymmetricPieceZeroIso J F).inv
    DCAG.SheafOfModules.Site.unitPresentation

end Sheafified

end SheafOfModules

end
