/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SupportedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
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
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Support

/-!
# Sections supported in a closed subset

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule`: the submodule of a module on a
  scheme of the sections whose germs outside a subset `Z` are zero ([Stacks, Tag 084L]).

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_iff`: its sections.

## References

* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
* [Stacks Project, Tag 01AY](https://stacks.math.columbia.edu/tag/01AY)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat
open AlgebraicGeometry.SheafOfModules (supportedSections)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The presheaf of modules of a module on a scheme, over the structure presheaf of commutative
rings. It is reducible, so that the action on stalks is found. -/
abbrev modulePresheaf (F : X.Modules) :
    _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val

/-- The submodule of `F` of the sections whose germs outside `Z` are zero ([Stacks, Tag 084L]). -/
@[stacks 084L]
noncomputable def supportedSectionsSubmodule (Z : Set X)
    (F : X.Modules) : F.Submodule where
  toSubmodule :=
    { obj := fun U ↦
        { carrier := {s | ∀ (x : X) (hx : x ∈ unop U), x ∉ Z →
              TopCat.Presheaf.germ (modulePresheaf F).presheaf (unop U) x hx s = 0}
          zero_mem' := by
            intro x hx _
            exact map_zero (TopCat.Presheaf.germ (modulePresheaf F).presheaf (unop U) x hx).hom
          add_mem' := by
            intro s t hs ht x hx hxZ
            exact (map_add
              (TopCat.Presheaf.germ (modulePresheaf F).presheaf (unop U) x hx).hom s t).trans
              ((congrArg₂ (· + ·) (hs x hx hxZ) (ht x hx hxZ)).trans (add_zero _))
          smul_mem' := by
            intro r s hs x hx hxZ
            refine (PresheafOfModules.germ_smul (R := X.presheaf) (modulePresheaf F) x
              (unop U) hx r s).trans ?_
            rw [hs x hx hxZ, smul_zero] }
      map := by
        intro U V i s hs x hx hxZ
        exact (TopCat.Presheaf.germ_res_apply' (modulePresheaf F).presheaf i x hx s).trans
          (hs x (i.unop.le hx) hxZ) }
  isSheaf := by
    intro U s hs
    change ∀ (x : X) (hx : x ∈ unop U), x ∉ Z →
      TopCat.Presheaf.germ (modulePresheaf F).presheaf (unop U) x hx s = 0
    rw [Opens.mem_grothendieckTopology] at hs
    intro x hx hxZ
    obtain ⟨W, g, hg, hxW⟩ := hs x hx
    exact (TopCat.Presheaf.germ_res_apply (modulePresheaf F).presheaf g x hxW s).symm.trans
      (hg x hxW hxZ)

/-- A section lies in `supportedSectionsSubmodule Z F` if and only if its germs outside `Z` are
zero. -/
@[simp]
lemma mem_supportedSectionsSubmodule_iff (Z : Set X) (F : X.Modules) (U : X.Opens)
    (s : Γ(F, U)) :
    s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) ↔
      ∀ (x : X) (hx : x ∈ U), x ∉ Z →
        TopCat.Presheaf.germ F.val.presheaf U x hx s = 0 :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Modules
