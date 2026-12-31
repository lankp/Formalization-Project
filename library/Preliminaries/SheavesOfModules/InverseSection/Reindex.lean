/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InverseSection/Reindex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.SheavesOfModules.TensorPowers.Basic

/-!
# The canonical pairing of an invertible module with its inverse

## Main definitions

* `DCAG.InverseSection.tensorPowReindexIso`: equal exponents give equal tensor powers, hence an
  isomorphism between them.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u w

open CategoryTheory Opposite DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules (IsInvertible)

namespace DCAG.InverseSection

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) [IsInvertible 𝒪 h𝒪 L]

open AlgebraicGeometry.SheafOfModules

/-- The isomorphism of `L^{⊗ n}` with `L^{⊗ m}` for `n = m`. -/
@[reducible] noncomputable def tensorPowReindexIso {n m : ℤ} (h : n = m) :
    tensorPow 𝒪 h𝒪 L n ≅ tensorPow 𝒪 h𝒪 L m :=
  eqToIso (by rw [h])

end Site

end DCAG.InverseSection

end
