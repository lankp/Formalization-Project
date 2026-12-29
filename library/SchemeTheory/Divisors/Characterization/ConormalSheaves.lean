/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/Characterization/ConormalSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.Divisors.QuasiRegular.Basic
public import SchemeTheory.Divisors.Basic
public import SchemeTheory.Divisors.RingedSpace.IdealSheafGenerators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf

/-!
# Quasi-regular ideal sheaves: the conormal sheaves

The sectionwise graded pieces and symmetric powers of an ideal, their functoriality, the
presheaves and sheaves `O_X/J`, `Jⁿ/Jⁿ⁺¹`, `J/J²`, `Symⁿ(J/J²)` with the canonical map between
the last two, and the comparison in degrees zero and one.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.RingTheory.QuasiRegular
open scoped BigOperators
universe u v

/- The structure sheaf of a `RingedSpace` is packaged as a `TopCat.Sheaf`, while every
sheafification and every `sheafCompose` below speaks of
`Sheaf (Opens.grothendieckTopology _)`.  The two are the same definition, so unification is
allowed to see through these abbreviations. -/
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local implicit_reducible] SheafOfModules.toSheaf PresheafOfModules.presheaf

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-- A section generating an ideal sheaf over `U` is a section of that ideal sheaf. -/
theorem mem_of_isGeneratedByOn (X : RingedSpace.{u})
    (J : (DCAG.RingedSpace.structureSheafModule X).Submodule) (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (h : IsGeneratedByOn X J U f) (i : Fin r) :
    f i ∈ J.obj (op U) := by
  rw [h U le_rfl]
  exact mem_generatedIdealOn X U f i

end DCAG.AlgebraicGeometry.RegularIdealSheaf

/- Everything downstream names `quotientSheaf X J` where the sheafification machinery
produces `(presheafToSheaf _ _).obj (quotientPresheaf X J)`, and names `gradedPresheaf X J n`
where it produces that functor's components. Mathlib's own links in those chains --
`sheafify`, `toSheafify`, `Sheaf.over`, `overPullback` -- are all `abbrev`, so they already
unfold at `implicit` transparency; these three definitions of ours were the only semireducible
steps left, which is why unification could not see through them without raising transparency
wholesale. Naming them here is what makes the three local constructions as transparent as the
Mathlib abbreviations they expand into. -/

/- The remaining chain runs through Mathlib's free-module and sheaf-pullback machinery:
`PresheafOfModules.freeObj F` has `obj V := (ModuleCat.free (R.obj V)).obj (F.obj V)`, and
`Sheaf.over`/`overPullback` bottom out in `Functor.sheafPushforwardContinuous`. Those three are
the only `def`s in it -- every other step is already an `abbrev` -- so naming them lets
unification reach the `Finsupp` module structure that the free presheaf of modules is built
from, and the sections functor that `Sheaf.over` is. -/
attribute [local implicit_reducible] PresheafOfModules.freeObj ModuleCat.free
  CategoryTheory.Functor.sheafPushforwardContinuous

end
