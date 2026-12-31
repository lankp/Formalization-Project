/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOneLocal.lean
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
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.Tags.StacksAttribute

/-!
# A finite locally free sheaf of modules of rank one is invertible

## Main definitions

* `DCAG.SheafOfModules.DualBasisOne.ofTrivialization`: a trivialization of `L` over `U` is a
  rank-one dual basis over `U`.

## Main results

* `DCAG.SheafOfModules.commRingUnitOverObj`: the sections over an object `V` of `C/U` of the
  structure sheaf of `C/U`, viewed as a module over itself, form a commutative ring: they are the
  sections of `𝒪` over `V.left`.
* `DCAG.SheafOfModules.smul_trivialization_inv_one`: Scaling the image of `1` under `ε.inv` is the
  image of the scalar: the trivialization is linear, and the unit module is the structure sheaf
  acting on itself, so `c • 1 = c`.
* `DCAG.SheafOfModules.exists_coversTop_dualBasisOne_of_isFiniteLocallyFreeOfRank_one`: a finite
  locally free sheaf of modules of rank one carries rank-one dual bases on a covering family.
* `DCAG.SheafOfModules.Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one`: a finite locally
  free sheaf of modules of rank one is invertible.
* `DCAG.SheafOfModules.module_invertible_grpStalk`: the stalks of an invertible sheaf of modules are
  invertible modules.
* `DCAG.SheafOfModules.nonempty_grpStalk_linearEquiv`: the stalks of an invertible sheaf of modules
  are free of rank one when the stalks of the structure sheaf are local rings.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
* [Stacks Project, Tag 0AFW](https://stacks.math.columbia.edu/tag/0AFW)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}
  {h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪)}
  {L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}

/-! ### The identification of the two restriction constructions -/

/-- The sections over an object `V` of `C/U` of the structure sheaf of `C/U`, viewed as a module
over itself, form a commutative ring: they are the sections of `𝒪` over `V.left`. -/
noncomputable local instance commRingUnitOverObj (U : C) (V : (Over U)ᵒᵖ) :
    CommRing ((SheafOfModules.unit
      ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over U)).val.obj V) :=
  inferInstanceAs (CommRing (𝒪.obj (op V.unop.left)))

/-! ### From a trivialization to a rank-one dual basis -/

section Trivialization

variable {U : C}
  (ε : L.over U ≅ SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
    h𝒪).over U))

/-- The component of a trivialization at an object of the slice site is injective on the nose:
`ε.inv` undoes `ε.hom`. -/
lemma trivialization_inv_hom_apply (V : (Over U)ᵒᵖ) (x : (L.over U).val.obj V) :
    (ε.inv.val.app V).hom ((ε.hom.val.app V).hom x) = x := by
  have h : ((ε.hom ≫ ε.inv).val.app V).hom x = x := by rw [ε.hom_inv_id]; rfl
  exact h

/-- The component of a trivialization at an object of the slice site is surjective on the nose:
`ε.hom` undoes `ε.inv`. -/
lemma trivialization_hom_inv_apply (V : (Over U)ᵒᵖ)
    (y : (SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over
      U)).val.obj V) :
    (ε.hom.val.app V).hom ((ε.inv.val.app V).hom y) = y := by
  have h : ((ε.inv ≫ ε.hom).val.app V).hom y = y := by rw [ε.inv_hom_id]; rfl
  exact h

/-- Scaling the image of `1` under `ε.inv` is the image of the scalar: the trivialization is linear,
and the unit module is the structure sheaf acting on itself, so `c • 1 = c`. -/
lemma smul_trivialization_inv_one (V : (Over U)ᵒᵖ)
    (c : ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over U).obj.obj V) :
    c • (ε.inv.val.app V).hom (1 : (SheafOfModules.unit
        ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over U)).val.obj V) =
      (ε.inv.val.app V).hom c := by
  rw [← (ε.inv.val.app V).hom.map_smul]
  congr 1
  exact mul_one c

/-- A trivialization of `L` over `U` is a rank-one dual basis over `U`. -/
noncomputable def DualBasisOne.ofTrivialization : DualBasisOne 𝒪 h𝒪 L U where
  e := ((L.over U).unitHomEquiv ε.inv).val (op (Over.mk (𝟙 U)))
  lam := ε.hom.val
  span V g := by
    rw [show resSection V (((L.over U).unitHomEquiv ε.inv).val (op (Over.mk (𝟙 U)))) =
        (ε.inv.val.app V).hom 1 from
      PresheafOfModules.sections_property ((L.over U).unitHomEquiv ε.inv)
        (Over.homMk V.unop.hom (Category.comp_id _) : V.unop ⟶ Over.mk (𝟙 U)).op]
    exact (smul_trivialization_inv_one ε V _).trans (trivialization_inv_hom_apply ε V g)
  eval_self := trivialization_hom_inv_apply ε (op (Over.mk (𝟙 U))) 1

end Trivialization

/-! ### Tag 0B8M, the unconditional direction -/

section Sheafification

variable [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- A finite locally free sheaf of modules of rank one carries rank-one dual bases on a covering
family. -/
theorem exists_coversTop_dualBasisOne_of_isFiniteLocallyFreeOfRank_one
    (L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    [Invertible.IsFiniteLocallyFreeOfRank L 1] :
    ∃ (I : Type u) (X : I → C) (_ : J.CoversTop X),
      Nonempty (∀ i, DualBasisOne 𝒪 h𝒪 L (X i)) := by
  obtain ⟨I, X, hX, ε⟩ :=
    (Invertible.isLocallyTrivial_of_isFiniteLocallyFreeOfRank_one
      L).exists_trivializing_cover
  exact ⟨I, X, hX, ⟨fun i ↦ DualBasisOne.ofTrivialization (ε i).some⟩⟩

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

namespace Invertible

/-- A finite locally free sheaf of modules of rank one is invertible. -/
@[stacks 0B8M "locally free of rank one implies invertible", instance]
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one
    (L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    [Invertible.IsFiniteLocallyFreeOfRank L 1] : IsInvertible 𝒪 h𝒪 L := by
  obtain ⟨_, _, hX, ⟨b⟩⟩ :=
    exists_coversTop_dualBasisOne_of_isFiniteLocallyFreeOfRank_one L
  exact isInvertible_of_dualBasisOne 𝒪 h𝒪 hX b

/-- `isInvertible_of_isFiniteLocallyFreeOfRank_one` with the finite-local-freeness hypothesis as
an explicit argument rather than an instance.

This is the form a consumer that writes the structure sheaf differently has to use.
`Invertible.IsFiniteLocallyFreeOfRank` is indexed by the sheaf of rings, and
`DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪` is a plain definition, so a
  hypothesis stated with a
definitionally equal but syntactically different spelling of that sheaf of rings — for instance
the `structureSheaf Rc` of Stacks Tag 01CO on a ringed space — is not
found by instance search, which does not unfold either spelling. Passing it explicitly works,
because the elaborator checks definitional equality there. -/
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one'
    (L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
    (h : Invertible.IsFiniteLocallyFreeOfRank L 1) : IsInvertible 𝒪 h𝒪 L :=
  have := h
  isInvertible_of_isFiniteLocallyFreeOfRank_one L

end Invertible

end Sheafification

/-! ### Towards the converse: the stalks of an invertible sheaf of modules -/

section RingedSpaceStalks

open AlgebraicGeometry DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : RingedSpace.{u, u}) (L : SheafOfModules.{u} (structureSheafRing X))
  [IsInvertible X.presheaf (structureSheafRing X).property L]

/-- The stalks of an invertible sheaf of modules are invertible modules. -/
theorem module_invertible_grpStalk (x : X.carrier) :
    Module.Invertible (ringStalk X x) (grpStalk X L.val x) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  exact Module.Invertible.left (stalkPairing ψ x)

/-- The stalks of an invertible sheaf of modules are free of rank one when the stalks of the
structure sheaf are local rings. -/
theorem nonempty_grpStalk_linearEquiv [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
    (x : X.carrier) :
    Nonempty (grpStalk X L.val x ≃ₗ[ringStalk X x] ringStalk X x) :=
  have := module_invertible_grpStalk X L x
  Invertible.nonempty_linearEquiv_of_module_invertible _ _

end RingedSpaceStalks

end DCAG.SheafOfModules

end
