/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.Tags.StacksAttribute

/-!
# K-flat complexes of sheaves of modules

Let `(C, O)` be a ringed site with `O` a sheaf of commutative rings. A cochain complex `K` of
`O`-modules is *K-flat* when `Tot(F ⊗_O K)` is acyclic for every acyclic cochain complex `F` of
`O`-modules. [Stacks, Tag 06Y9] states this for a ringed space.

## Main definitions

* `DCAG.SheafOfModules.IsKFlat`: K-flatness of a cochain complex of sheaves of modules on a ringed
  site. It is `CochainComplex.DerivedTensor.IsKFlat` for the canonical tensor product.

## References

* [Stacks Project, Tag 06Y9](https://stacks.math.columbia.edu/tag/06Y9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
  [HasBinaryBiproducts (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R))]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ X, ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).obj X).Additive]
  [∀ (K₁ K₂ : HomologicalComplex
      (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ)),
    K₁.HasMapBifunctorReg K₂ (DCAG.SheafOfModules.Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- A cochain complex `K` of sheaves of `R`-modules is **K-flat** if `Tot(F ⊗_R K)` is acyclic
for every acyclic cochain complex `F`. -/
@[stacks 06Y9,
  stacks 06YN]
abbrev IsKFlat
    (K : CochainComplex (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ) : Prop :=
  ∀ F : CochainComplex (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ,
    F.Acyclic → (((DCAG.SheafOfModules.Tensor.tensorComplex R).obj F).obj K).Acyclic

end DCAG.SheafOfModules
