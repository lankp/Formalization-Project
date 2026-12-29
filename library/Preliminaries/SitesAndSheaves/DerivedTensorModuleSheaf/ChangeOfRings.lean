/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/DerivedTensorModuleSheaf/ChangeOfRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange

/-!
# Change of rings for sheaves of modules over a ring

Let `(C, J)` be a site and `f : Λ →+* S` a homomorphism of commutative rings. Restriction of
scalars along `f`, applied sectionwise, carries sheaves of `S`-modules to sheaves of
`Λ`-modules; it has a left adjoint, extension of scalars `F ↦ (U ↦ S ⊗_Λ F(U))^#`, and a right
adjoint, coextension of scalars applied sectionwise. When `f` is surjective, restriction of
scalars is fully faithful, so extension of scalars after restriction is the identity.

These functors are compatible with constant sheaves, with restriction to a slice site and with
inverse images, and local constancy of finite type of a sheaf of `S`-modules can be tested after
restriction of scalars along a surjective `f`. The projection formula
`N ⊗_S (S ⊗_Λ F) ≅ N ⊗_Λ F` holds for sheaves `N` of `S`-modules and `F` of `Λ`-modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

namespace DCAG.ModuleSheaf

section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {Λ S : Type w} [CommRing Λ] [CommRing S] (f : Λ →+* S)

/-! ### The three functors -/

/-- Sectionwise restriction of scalars along `f` carries sheaves to sheaves. -/
instance hasSheafCompose_restrictScalars :
    J.HasSheafCompose (ModuleCat.restrictScalars.{w} f) := by
  have : PreservesLimitsOfSize.{v, max u v} (ModuleCat.restrictScalars.{w} f) :=
    (ModuleCat.extendRestrictScalarsAdj.{w} f).rightAdjoint_preservesLimits
  exact ⟨fun P hP ↦ Presheaf.isSheaf_comp_of_isSheaf J P _ hP⟩

/-- Sectionwise coextension of scalars along `f` carries sheaves to sheaves. -/
instance hasSheafCompose_coextendScalars :
    J.HasSheafCompose (ModuleCat.coextendScalars f :
      ModuleCat.{w} Λ ⥤ ModuleCat.{w} S) := by
  have : PreservesLimitsOfSize.{v, max u v} (ModuleCat.coextendScalars f :
      ModuleCat.{w} Λ ⥤ ModuleCat.{w} S) :=
    (ModuleCat.restrictCoextendScalarsAdj.{w} f).rightAdjoint_preservesLimits
  exact ⟨fun P hP ↦ Presheaf.isSheaf_comp_of_isSheaf J P _ hP⟩

/-- Sectionwise restriction of scalars commutes with sheafification. -/
instance : J.PreservesSheafification (ModuleCat.restrictScalars.{w} f) :=
  Sheaf.preservesSheafification_of_adjunction J (ModuleCat.restrictCoextendScalarsAdj.{w} f)

/-- Sectionwise extension of scalars commutes with sheafification. -/
instance : J.PreservesSheafification (ModuleCat.extendScalars.{w, w, w} f) :=
  Sheaf.preservesSheafification_of_adjunction J (ModuleCat.extendRestrictScalarsAdj.{w} f)

/-! ### Surjective ring maps -/

variable {f} in
/-- Restriction of scalars along a surjective ring map is full: a `Λ`-linear map between
`S`-modules is `S`-linear. -/
theorem _root_.ModuleCat.full_restrictScalars_of_surjective (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars.{w} f).Full where
  map_surjective {M N} g := by
    refine ⟨ModuleCat.ofHom
      { toFun := g.hom
        map_add' := map_add g.hom
        map_smul' := fun s x => ?_ }, rfl⟩
    obtain ⟨r, rfl⟩ := hf s
    exact g.hom.map_smul r x

end

end DCAG.ModuleSheaf
