/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/SupportedSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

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
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.SheavesOfModules.Support
import Preliminaries.Tags.StacksAttribute

/-!
# The submodule of sections with support in a subset

## Main definitions

* `AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule`: the sections of a module `F` on a
  ringed space whose germs outside `Z` vanish.  Nothing is asked of `Z` or `F`.

## Main results

* `AlgebraicGeometry.SheafOfModules.mem_supportedSectionsSubmodule_iff_map_eq_zero`

## Implementation notes

The sheaf of rings has the type `CategoryTheory.Sheaf`, which `SheafOfModules` expects, not
`TopCat.Sheaf`.

## References

* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}} {R : CategoryTheory.Sheaf (Opens.grothendieckTopology ↥X) RingCat.{u}}

/-- The submodule of `F` of sections with support in `Z`: the sections over `U` whose germs at the
points of `U` outside `Z` vanish. -/
@[stacks 084L]
noncomputable def supportedSectionsSubmodule (Z : Set X)
    (F : _root_.SheafOfModules.{u} R) : F.Submodule where
  toSubmodule :=
    { obj := fun U ↦
        { carrier := {s | ∀ (x : X) (hx : x ∈ unop U), x ∉ Z →
              TopCat.Presheaf.germ F.val.presheaf (unop U) x hx s = 0}
          zero_mem' := fun _ _ _ ↦ map_zero _
          add_mem' := fun {s t} hs ht x hx hxZ ↦
            (map_add _ s t).trans
              ((congrArg₂ (· + ·) (hs x hx hxZ) (ht x hx hxZ)).trans (add_zero 0))
          smul_mem' := fun r s hs x hx hxZ ↦
            (PresheafOfModules.germ_ringCat_smul F.val x (unop U) hx r s).trans (by
              rw [hs x hx hxZ, smul_zero]) }
      map := fun {_ _} i s hs x hx hxZ ↦
        (TopCat.Presheaf.germ_res_apply' F.val.presheaf i x hx s).trans
          (hs x (i.unop.le hx) hxZ) }
  isSheaf := by
    intro U s hs x hx hxZ
    rw [Opens.mem_grothendieckTopology] at hs
    obtain ⟨W, g, hg, hxW⟩ := hs x hx
    exact (TopCat.Presheaf.germ_res_apply F.val.presheaf g x hxW s).symm.trans (hg x hxW hxZ)

/-- A section over `U` has support in `Z` if and only if its restriction to the open `W = U \ Z` is
zero. -/
lemma mem_supportedSectionsSubmodule_iff_map_eq_zero (Z : Set X)
    (F : _root_.SheafOfModules.{u} R) {U W : Opens X} (i : op U ⟶ op W)
    (hW : (W : Set X) = (U : Set X) ∩ Zᶜ) (s : F.val.obj (op U)) :
    s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) ↔
      F.val.presheaf.map i s = 0 := by
  constructor
  · intro hs
    refine TopCat.Presheaf.section_ext ⟨F.val.presheaf, F.isSheaf⟩ W _ 0 fun x hx ↦ ?_
    rw [map_zero, TopCat.Presheaf.germ_res_apply' F.val.presheaf i x hx s]
    have hx' : x ∈ (U : Set X) ∩ Zᶜ := hW ▸ hx
    exact hs x hx'.1 hx'.2
  · intro hs x hxU hxZ
    have hxW : x ∈ W := by
      rw [← SetLike.mem_coe, hW]
      exact ⟨hxU, hxZ⟩
    refine (TopCat.Presheaf.germ_res_apply' F.val.presheaf i x hxW s).symm.trans ?_
    rw [hs, map_zero]

end AlgebraicGeometry.SheafOfModules
