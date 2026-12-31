/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/Unconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne

/-!
# Sections that trivialize a sheaf of modules

## Main results

* `DCAG.SheafOfModules.exists_smulSectionMap_bijective_of_over_iso_unit`: an isomorphism between the
  restriction of `L` to `V` and the structure sheaf gives a section of `L` over `V` such that
  multiplication with it is bijective.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}
  {h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪)}
  {L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}

/-- A ring section, read as a section of the structure sheaf viewed as a module over itself, is
its own multiple of the unit section. -/
theorem toUnit_eq_smul_unitOne {S : Sheaf J RingCat.{max u v}} (V : Cᵒᵖ)
    (c : ToType (S.obj.obj V)) :
    toUnit (S := S) V c = c • unitOne (S := S) V := by
  rw [show unitOne (S := S) V = toUnit (S := S) V 1 from rfl, toUnit_smul, mul_one]

/-- Two morphisms of sheaves of modules composing to the identity compose to the identity on
sections over every object. -/
theorem app_hom_left_inverse {U : C}
    {A B : SheafOfModules ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over U)}
    (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A) (W : (Over U)ᵒᵖ) (x : ToType (A.val.obj W)) :
    (g.val.app W).hom ((f.val.app W).hom x) = x := by
  simpa using congrArg (fun (ν : A ⟶ A) => (ν.val.app W).hom x) h

/-- A trivialization of `L` over `U` is multiplication by a section. -/
theorem exists_smulSectionMap_bijective_of_over_iso_unit {U : C}
    (ε : L.over U ≅ SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf
      𝒪 h𝒪).over U)) :
    ∃ e : L.val.obj (op U), ∀ V : (Over U)ᵒᵖ,
      Function.Bijective (smulSectionMap (resSection (L := L) V e)) := by
  set t : (L.over U).sections := (L.over U).unitHomEquiv ε.inv with ht
  refine ⟨t.eval (op (Over.mk (𝟙 U))), fun V => ?_⟩
  have hinv : ε.inv = (L.over U).unitHomEquiv.symm t := by rw [ht, Equiv.symm_apply_apply]
  have hone : (ε.inv.val.app V).hom
      (unitOne (S := (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over U) V) =
        t.eval V := by
    rw [hinv, unitHomEquiv_symm_app_unitOne]
  have hres : resSection (L := L) V (t.eval (op (Over.mk (𝟙 U)))) = t.eval V :=
    PresheafOfModules.sections_property t
      (Quiver.Hom.op (Over.homMk V.unop.hom (by simp) : V.unop ⟶ Over.mk (𝟙 U)))
  have hbij : Function.Bijective (fun c => (ε.inv.val.app V).hom c) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun x => (ε.hom.val.app V).hom x,
      fun c => app_hom_left_inverse ε.inv ε.hom ε.inv_hom_id V c,
      fun x => app_hom_left_inverse ε.hom ε.inv ε.hom_inv_id V x⟩
  have heq : ∀ c : ToType (((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over
    U).obj.obj V),
      (ε.inv.val.app V).hom (toUnit V c)
        = smulSectionMap (resSection (L := L) V (t.eval (op (Over.mk (𝟙 U))))) c := fun c => by
    rw [toUnit_eq_smul_unitOne, map_smul, hone, ← hres]
    exact (smulSectionMap_apply _ c).symm
  refine ⟨fun a b hab => hbij.injective ((heq a).trans (hab.trans (heq b).symm)), fun x => ?_⟩
  obtain ⟨c, hc⟩ := hbij.surjective x
  exact ⟨c, (heq c).symm.trans hc⟩

end DCAG.SheafOfModules

end
