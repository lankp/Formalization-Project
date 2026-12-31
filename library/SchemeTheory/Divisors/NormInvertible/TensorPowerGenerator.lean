/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/TensorPowerGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication

/-!
# Tensor powers of local generators

## Main definitions

* `DCAG.SheafOfModules.tensorPowerZeroIso`: the zeroth tensor power is the structure sheaf.
* `DCAG.SheafOfModules.tensorPowerSuccNatIso`: the isomorphism `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`.
* `DCAG.SheafOfModules.tensorPowerGenerator`: the generator of `L^{⊗ n}` given by a generator of an
  invertible module `L`.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}}

/-- The generator supplied by a trivialization commutes with restriction: it is the image of the
unit section, and the trivialization is natural. -/
theorem generatorOfIso_restrict (L : SheafOfModules.{u} (structureSheafRing X))
    (e : L ≅ _root_.SheafOfModules.unit (structureSheafRing X)) {U V : Opens X.carrier}
    (h : V ≤ U) :
    generatorRestrict L h (generatorOfIso L (U := U) e) = generatorOfIso L (U := V) e := by
  refine Subtype.ext ?_
  let oneU : (structureSheafRing X).obj.obj (op U) := 1
  let oneV : (structureSheafRing X).obj.obj (op V) := 1
  have hmap : (structureSheafRing X).obj.map (homOfLE h).op oneU = oneV :=
    ((structureSheafRing X).obj.map (homOfLE h).op).hom.map_one
  refine (PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op oneU).symm.trans ?_
  change e.inv.val.app (op V) ((structureSheafRing X).obj.map (homOfLE h).op oneU) =
    e.inv.val.app (op V) oneV
  rw [hmap]

variable (L : SheafOfModules.{u} (structureSheafRing X))
  [DCAG.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X).property L]

/-- The zeroth tensor power of `L` is the structure sheaf, at the natural-number exponent
`((0 : ℕ) : ℤ)` in which the induction below runs. -/
noncomputable def tensorPowerZeroIso :
    Invertible.tensorPowerModule' L ((0 : ℕ) : ℤ) ≅
      _root_.SheafOfModules.unit (structureSheafRing X) :=
  TensorPower.tensorPowerReindex X.presheaf (structureSheafRing X).property L Nat.cast_zero ≪≫
    eqToIso (TensorPower.tensorPower_zero X.presheaf (structureSheafRing X).property L)

/-- The successor comparison `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` at natural-number exponents. -/
noncomputable def tensorPowerSuccNatIso (n : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      ((Invertible.tensorPowerModule' L (n : ℤ)))).obj (L)) ≅
      Invertible.tensorPowerModule' L ((n + 1 : ℕ) : ℤ) := by
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := Nat.cast_succ n
  exact TensorPower.tensorPowerSuccIso X.presheaf (structureSheafRing X).property L (n : ℤ) ≪≫
    eqToIso (congrArg (TensorPower.tensorPower X.presheaf (structureSheafRing X).property L)
      hcast.symm)

/-- A generator of `L` over `U` gives a generator of `L^{⊗ n}` over `U`. -/
noncomputable def tensorPowerGenerator {U : Opens X.carrier} (s : GeneratorSections X L U)
    (n : ℕ) : GeneratorSections X (Invertible.tensorPowerModule' L (n : ℤ)) U :=
  Nat.rec (motive := fun k ↦ GeneratorSections X (Invertible.tensorPowerModule' L (k : ℤ)) U)
    (generatorOfIso _ (tensorPowerZeroIso L))
    (fun k g ↦ generatorMapIso (tensorPowerSuccNatIso L k) U (tmulGenerator g s)) n

end DCAG.SheafOfModules

end
