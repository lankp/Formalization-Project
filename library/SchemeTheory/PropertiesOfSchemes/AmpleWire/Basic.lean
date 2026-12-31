/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleWire/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.TensorPowers.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import Preliminaries.Categories.Monoidal.TensorPow
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Ample invertible modules, and quasi-affine schemes

## Main definitions

* `DCAG.Ample.IsInvertibleModule X L`: the module `L` on the scheme `X` is invertible.
* `DCAG.Ample.tensorPowModule X L n`: the tensor power `L^{⊗ n}`, for `n : ℤ`.
* `DCAG.Ample.IsAmple X L`: the invertible module `L` is ample.

## Main results

* `AlgebraicGeometry.SheafOfModules.isInvertible_unit`: the structure sheaf is invertible, on every
  site.
* `AlgebraicGeometry.SheafOfModules.tensorPowIsoUnit`: the integer tensor powers of a sheaf that is
  isomorphic to the structure sheaf are isomorphic to it.
* `DCAG.Ample.isQuasiAffine_iff_isAmple`: a scheme is quasi-affine if and only if its structure
  sheaf is ample.

## References

* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits
  DCAG.SheafOfModules.TensorSheafification TopologicalSpace
open Opposite

universe v u w

namespace DCAG.TensorPowers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor powers of an object isomorphic to the unit are isomorphic to the unit. -/
noncomputable def natTensorPowIsoUnit {L : C} (e : L ≅ 𝟙_ C) :
    (n : ℕ) → MonoidalCategory.tensorPow L n ≅ 𝟙_ C
  | 0 => Iso.refl _
  | n + 1 =>
      whiskerRightIso (natTensorPowIsoUnit e n) L ≪≫ whiskerLeftIso (𝟙_ C) e ≪≫ λ_ (𝟙_ C)

/-- The integer tensor powers formed from `L` and `L'` are isomorphic to the unit, if `L` and `L'`
are. -/
noncomputable def intTensorPowIsoUnit {L L' : C} (e : L ≅ 𝟙_ C) (e' : L' ≅ 𝟙_ C) :
    (n : ℤ) → intTensorPow L L' n ≅ 𝟙_ C
  | .ofNat k => natTensorPowIsoUnit e k
  | .negSucc k => natTensorPowIsoUnit e' (k + 1)

/-- Tensoring on the left with an object isomorphic to the unit is an equivalence. -/
theorem isEquivalence_tensorLeft_of_iso_unit {L : C} (e : L ≅ 𝟙_ C) :
    (tensorLeft L).IsEquivalence :=
  Functor.isEquivalence_of_iso ((curriedTensor C).mapIso e ≪≫ leftUnitorNatIso C).symm

end DCAG.TensorPowers

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

section Unit

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

/-- A sheaf of modules isomorphic to the structure sheaf is invertible. -/
theorem isInvertible_of_iso_unit (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
    (e : L ≅ 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))) :
      DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L :=
  (isInvertible_iff_isEquivalence_tensorLeft 𝒪 h𝒪 L).mpr
    (DCAG.TensorPowers.isEquivalence_tensorLeft_of_iso_unit e)

/-- The structure sheaf, as a module over itself, is invertible. -/
instance isInvertible_unit :
    DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 (_root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪)) :=
  isInvertible_of_iso_unit 𝒪 h𝒪 _ (unitIso 𝒪 h𝒪).symm

/-- The tensor inverse of a sheaf isomorphic to the structure sheaf is isomorphic to the structure
sheaf. -/
noncomputable def tensorInvIsoUnit (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
    [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]
      (e : L ≅ 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))) :
    tensorInv 𝒪 h𝒪 L ≅ 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :=
  (λ_ (tensorInv 𝒪 h𝒪 L)).symm ≪≫ whiskerRightIso e.symm (tensorInv 𝒪 h𝒪 L) ≪≫
    tensorInvMulIso 𝒪 h𝒪 L

/-- The integer tensor powers of a sheaf isomorphic to the structure sheaf are isomorphic to the
structure sheaf. -/
noncomputable def tensorPowIsoUnit (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
    [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]
      (e : L ≅ 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)))
    (n : ℤ) : tensorPow 𝒪 h𝒪 L n ≅ 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :=
  DCAG.TensorPowers.intTensorPowIsoUnit e (tensorInvIsoUnit 𝒪 h𝒪 L e) n

end Unit

end AlgebraicGeometry.SheafOfModules

namespace DCAG.Ample

open AlgebraicGeometry.SheafOfModules

/-- The module `L` on the scheme `X` is invertible. This is an abbreviation, so that instances for
`DCAG.SheafOfModules.IsInvertible` apply. -/
abbrev IsInvertibleModule (X : Scheme.{u}) (L : X.Modules) : Prop :=
  DCAG.SheafOfModules.IsInvertible X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-- `𝒪_X` is an invertible `𝒪_X`-module. -/
instance isInvertibleModule_unit (X : Scheme.{u}) : IsInvertibleModule X (unitModule X) :=
  isInvertible_unit X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- The tensor power `L^{⊗ n}` of an invertible module on a scheme, for an integer `n` ([Stacks, Tag
01CU]). -/
noncomputable def tensorPowModule (n : ℤ) : X.Modules :=
  tensorPow X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n

/-- The first tensor power is `L`. -/
noncomputable def tensorPowModuleOneIso : tensorPowModule X L 1 ≅ L :=
  tensorPowOneIso X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-- The zeroth tensor power is `𝒪_X`. -/
noncomputable def tensorPowModuleZeroIso : tensorPowModule X L 0 ≅ unitModule X :=
  tensorPowZeroIso X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L

/-- The isomorphism `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}`. -/
noncomputable def tensorPowModuleAddIso (n m : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          ((DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj
        ((tensorPowModule X L n))).obj ((tensorPowModule X L m))) ≅
      tensorPowModule X L (n + m) :=
  tensorPowAddIsoSheaf X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n m

/-- Every tensor power of an invertible `𝒪_X`-module is invertible. -/
instance isInvertibleModule_tensorPowModule (n : ℤ) :
    IsInvertibleModule X (tensorPowModule X L n) :=
  isInvertible_tensorPow X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n

/-- An invertible module `L` on a scheme `X` is ample if `X` is quasi-compact and every point lies
in an affine open which is the nonvanishing locus of a global section of `L^{⊗ n}` for some `n ≥ 1`
([Stacks, Tag 01PS]). -/
def IsAmple : Prop := IsAmpleForPowers X (tensorPowModule X L)

/-- Ampleness of `L` is `IsAmpleForPowers` for the tensor powers of `L`. -/
theorem isAmple_iff : IsAmple X L ↔ IsAmpleForPowers X (tensorPowModule X L) := Iff.rfl

/-- A scheme carrying an ample invertible module is quasi-compact. -/
theorem IsAmple.compactSpace (h : IsAmple X L) : CompactSpace X := h.1


section Monoidal

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

/-- The structure sheaf is the unit of the tensor product. -/
noncomputable def unitModuleIsoTensorUnit (Y : Scheme.{u}) :
    unitModule Y ≅ 𝟙_ (SheafOfModules.{u}
      (structureSheaf Y.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y))) :=
  (unitIso Y.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y)).symm

/-- Every integer tensor power of `𝒪_X` is `𝒪_X`. -/
noncomputable def unitTensorPowIso (Y : Scheme.{u}) (n : ℤ) :
    unitModule Y ≅ tensorPowModule Y (unitModule Y) n :=
  unitModuleIsoTensorUnit Y ≪≫
    (tensorPowIsoUnit Y.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y)
      (unitModule Y) (unitModuleIsoTensorUnit Y) n).symm

end Monoidal

/-- A global section of `𝒪_X^{⊗ n}` that vanishes nowhere and generates all global sections. -/
noncomputable def unitTensorPowBasis (Y : Scheme.{u}) (n : ℤ) :
    NonvanishingBasis (tensorPowModule Y (unitModule Y) n) :=
  (unitBasis Y).ofIso (unitTensorPowIso Y n)

/-- A scheme is quasi-affine if and only if its structure sheaf is ample ([EGA, II 5.1.2]). -/
@[stacks 01QE, ega "II 6.6.13"]
theorem isQuasiAffine_iff_isAmple (Y : Scheme.{u}) :
    Y.IsQuasiAffine ↔ IsAmple Y (unitModule Y) :=
  isQuasiAffine_iff_isAmpleForPowers Y _ (unitTensorPowBasis Y)

/-- The structure sheaf of a quasi-affine scheme is ample. -/
theorem isAmple_unitModule_of_isQuasiAffine (Y : Scheme.{u}) (h : Y.IsQuasiAffine) :
    IsAmple Y (unitModule Y) := (isQuasiAffine_iff_isAmple Y).mp h

/-- The structure sheaf of an affine scheme is ample. -/
@[sga "6 II 2.2.10" "Clause a)"]
theorem isAmple_unitModule_of_isAffine (Y : Scheme.{u}) [IsAffine Y] :
    IsAmple Y (unitModule Y) :=
  isAmple_unitModule_of_isQuasiAffine Y inferInstance

end DCAG.Ample
