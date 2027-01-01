/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/FlatFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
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
public import Mathlib.RingTheory.Flat.CategoryTheory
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
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.FlatFiniteFreeSummand
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Defs
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.Tags.StacksAttribute

/-!
# A flat module of finite presentation on a ringed space is locally a finite free summand

## Main results

* `DCAG.SheafOfModules.isLocallyFiniteFreeSummand_of_isFlat_of_isFinitePresentation`: a flat module
  of finite presentation is locally a direct summand of a finite free one ([Stacks, Tag 08BL]).

## References

* [Stacks Project, Tag 08BL](https://stacks.math.columbia.edu/tag/08BL)
* [Stacks Project, Tag 08FD](https://stacks.math.columbia.edu/tag/08FD)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.SheafOfModules

universe u

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- A flat sheaf of modules of finite presentation is locally a direct summand of a finite free one.
-/
private theorem isLocallyFiniteFreeSummand_of_isFlat_ringSheafSpelling
    (F : _root_.SheafOfModules.{u} (commRingSheafToRingSheaf.{u, u, u} X.sheaf))
    [hfp : F.IsFinitePresentation] (hF : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
        (O := X.sheaf) F) :
    IsLocallyFiniteFreeSummand X F := by
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_retract_free X.sheaf F hF ⊤
  intro x
  obtain ⟨V, f, hf, hxV⟩ := (Opens.mem_grothendieckTopology X.carrier).1 hS x trivial
  obtain ⟨I, hI, i, r, hir⟩ := h f hf
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let φ : _root_.SheafOfModules.free
        (R := (commRingSheafToRingSheaf.{u, u, u} X.sheaf).over V) I ≅
      _root_.SheafOfModules.free
        (R := (commRingSheafToRingSheaf.{u, u, u} X.sheaf).over V) (ULift.{u} (Fin n)) :=
    (_root_.SheafOfModules.freeFunctor
      (R := (commRingSheafToRingSheaf.{u, u, u} X.sheaf).over V)).mapIso
      (e.trans Equiv.ulift.symm).toIso
  have ρ : Retract (F.over V) (_root_.SheafOfModules.free
      (R := (commRingSheafToRingSheaf.{u, u, u} X.sheaf).over V) (ULift.{u} (Fin n))) :=
    ⟨i ≫ φ.hom, φ.inv ≫ r, by simp [hir]⟩
  exact ⟨V, hxV, n, ⟨ρ⟩⟩

/-- A flat sheaf of modules of finite presentation on a ringed space is locally a direct summand of
a finite free one ([Stacks, Tag 08BL]). -/
@[stacks 08BL]
theorem isLocallyFiniteFreeSummand_of_isFlat_of_isFinitePresentation
    (F : _root_.SheafOfModules.{u} (structureSheafRing X))
    [hfp₀ : F.IsFinitePresentation]
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) F) :
    IsLocallyFiniteFreeSummand X F :=
  isLocallyFiniteFreeSummand_of_isFlat_ringSheafSpelling F (hfp := hfp₀)
    hF

end DCAG.SheafOfModules

end
