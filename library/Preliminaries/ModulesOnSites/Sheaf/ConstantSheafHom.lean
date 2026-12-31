/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ConstantSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.StdBasis
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheafification of presheaves of modules over a ring
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w x

namespace DCAG.ConstantSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section Comparison

variable (Λ : Type w) [CommRing Λ]

section Instances

variable (Λ : Type w) [Ring Λ]

/-- The forgetful functor of abelian groups preserves colimits over the coverings of an object. -/
theorem preservesColimitsOfShape_forget_addCommGrp (Y : C) :
    Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{max u v x}) := by
  have : Limits.PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget AddCommGrpCat.{max u v x}) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{max u v x, max u v x, max u v, max u v} _
  infer_instance

/-- Presheaves of `Λ`-modules have a sheafification. -/
instance hasSheafify_moduleCat : HasSheafify J (ModuleCat.{max u v x} Λ) := by
  have h : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ
      (forget (ModuleCat.{max u v x} Λ)) := by
    intro Y
    have := preservesColimitsOfShape_forget_addCommGrp.{u, v, x} J Y
    exact Limits.comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{max u v x} Λ) AddCommGrpCat.{max u v x})
      (forget AddCommGrpCat.{max u v x})
  infer_instance

/-- Presheaves of `Λ`-modules on a localized site have a sheafification. -/
instance hasSheafify_over_moduleCat (Y : C) :
    HasSheafify (J.over Y) (ModuleCat.{max u v x} Λ) :=
  hasSheafify_moduleCat.{max u v, v, w, x} (J.over Y) Λ

end Instances

section UnivLEInstances

variable [UnivLE.{max u v, x}]

/-- The forgetful functor of abelian groups preserves colimits over the coverings of an object, if
their universe contains those of the site. -/
theorem preservesColimitsOfShape_forget_addCommGrp_of_univLE (Y : C) :
    Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) := by
  have : Limits.PreservesFilteredColimitsOfSize.{max u v, max u v} (forget AddCommGrpCat.{x}) :=
    Limits.preservesFilteredColimitsOfSize_of_univLE.{x, x, max u v, max u v} _
  infer_instance

/-- Presheaves of abelian groups have a sheafification, if their universe contains those of the
site. -/
instance hasWeakSheafify_addCommGrp_of_univLE : HasWeakSheafify J AddCommGrpCat.{x} := by
  have h : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) :=
    fun Y ↦ preservesColimitsOfShape_forget_addCommGrp_of_univLE J Y
  infer_instance

/-- Presheaves of `Λ`-modules have a sheafification, if their universe contains those of the site.
-/
instance hasSheafify_moduleCat_of_univLE (Λ : Type w) [Ring Λ] :
    HasSheafify J (ModuleCat.{x} Λ) := by
  have h : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ
      (forget (ModuleCat.{x} Λ)) := by
    intro Y
    have : Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) :=
      preservesColimitsOfShape_forget_addCommGrp_of_univLE J Y
    exact Limits.comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{x} Λ) AddCommGrpCat.{x}) (forget AddCommGrpCat.{x})
  exact HasSheafify.mk' J (ModuleCat.{x} Λ) (plusPlusAdjunction J (ModuleCat.{x} Λ))

/-- The sheafification of presheaves of `Λ`-modules is that of the presheaves of sets, if their
universe contains those of the site. -/
instance preservesSheafification_forget_moduleCat_of_univLE (Λ : Type w) [Ring Λ] :
    J.PreservesSheafification (forget (ModuleCat.{x} Λ)) := by
  have hlim : Limits.HasLimitsOfSize.{max u v, max u v} (ModuleCat.{x} Λ) :=
    ModuleCat.hasLimitsOfSize
  have hcol : ∀ Y : C, Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ
      (forget (ModuleCat.{x} Λ)) := by
    intro Y
    have : Limits.PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{x}) :=
      preservesColimitsOfShape_forget_addCommGrp_of_univLE J Y
    exact Limits.comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{x} Λ) AddCommGrpCat.{x}) (forget AddCommGrpCat.{x})
  exact GrothendieckTopology.instPreservesSheafification J (forget (ModuleCat.{x} Λ))

end UnivLEInstances

end Comparison

end DCAG.ConstantSheaf
