/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionPowerMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence

/-!
# Powers of a global section of an invertible sheaf of modules

Let `O` be a sheaf of commutative rings on a site and let `L` be a sheaf of `O`-modules whose
tensor functor is an equivalence, so that the integer tensor powers `L^{⊗ n}` of Tag 01CU are
available. A global section of `L^{⊗ n}` is the same thing as a morphism
`O ⟶ L^{⊗ n}` out of the structure sheaf, and among those morphisms the `n`-th power `sⁿ` of a
global section `s` of `L` is cut out by the two rules `s⁰ = 𝟙` and `sⁿ⁺¹ = sⁿ ⊗ s`. This file
defines those rules, the predicate they cut out, and multiplication by such a power: the
morphism `F ⟶ F ⊗ L^{⊗ n}` by which a power of `s` acts on an arbitrary sheaf of modules `F`,
and hence on anything functorial in `F`.

## Main definitions

* `DCAG.SheafOfModules.sectionPowerSucc` adjoins one copy of `s` to a morphism representing
  a tensor power, raising its exponent by one.
* `DCAG.SheafOfModules.IsSectionPowerHom` is the predicate singling out the morphisms
  `O ⟶ L^{⊗ n}` that represent a power of `s`, by the unit and successor rules.
* `DCAG.SheafOfModules.sectionPowerHom` is the morphism representing `sⁿ` for a natural
  number exponent, defined by that recursion.
* `DCAG.SheafOfModules.sectionPowerAction` is multiplication by a power of `s`, the morphism
  `F ⟶ F ⊗ L^{⊗ n}` attached to a morphism `O ⟶ L^{⊗ n}`.

## Implementation notes

The exponent is an integer, because the tensor powers are, while the recursion defining a power
of a section runs over the natural numbers. The predicate is what bridges the two: a statement
indexed by an integer can require its data to represent `sⁿ` without the integer being known to
be a cast, and `IsSectionPowerHom.unique` then identifies that data with the recursive
construction wherever the exponent is a natural number.

Multiplication by `sⁿ` is the right unit constraint of the tensor product sheaf followed by
tensoring the given morphism on the left by `F`, which is the same recipe as the successor rule
with `F` in place of `L^{⊗ n}`; the two are kept separate because the successor rule composes
with the comparison `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` and multiplication does not.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open CategoryTheory

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      L).IsEquivalence]

/-- Adjoin one copy of the global section `s` to a morphism `t : O ⟶ L^{⊗ n}`: tensor `t` on the
right by `s` and compare `L^{⊗ n} ⊗ L` with `L^{⊗ (n + 1)}`. -/
def sectionPowerSucc (s : L.sections) (n : ℤ)
    (t : SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L n) :
    SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L (n + 1) :=
  t ≫ ((tensorLeftFunctorObjUnitIso O hO (TensorPower.tensorPower O hO L n)).inv ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (TensorPower.tensorPower O hO L n)).map
        (L.unitHomEquiv.symm s)) ≫
    (TensorPower.tensorPowerSuccIso O hO L n).hom

/-- The morphism `O ⟶ L^{⊗ n}` representing the `n`-th power of a global section, for a natural
number exponent, by the recursion that `IsSectionPowerHom` describes. -/
def sectionPowerHom (s : L.sections) : (n : ℕ) →
    (SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L n)
  | 0 => 𝟙 _
  | n + 1 => sectionPowerSucc O hO L s n (sectionPowerHom s n)

/-- Multiplication by the power of a section represented by `t : O ⟶ L^{⊗ n}`: the morphism
`F ⟶ F ⊗ L^{⊗ n}` obtained by writing `F` as `F ⊗ O` and tensoring `t` on the left by `F`. -/
def sectionPowerAction
    (F : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) (n : ℤ)
    (t : SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L n) :
    F ⟶ (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (F)).obj ((TensorPower.tensorPower O hO L n))) :=
  (tensorLeftFunctorObjUnitIso O hO F).inv ≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj F).map t

end DCAG.SheafOfModules

end
