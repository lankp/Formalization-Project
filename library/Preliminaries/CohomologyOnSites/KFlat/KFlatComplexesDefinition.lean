/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/KFlatComplexesDefinition.lean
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
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# K-flat complexes of sheaves of modules on a ringed site

Let `O` be a sheaf of commutative rings on a site. No universe of the site is related to that of the
sections of `O`.

## Main definitions

* `DCAG.SheafOfModules.KFlat`: K-flatness of a complex of `O`-modules.

## Main results

* `DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor`: this is K-flatness for the bifunctor `⊗_O`.

## References

* [Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ M, ((Tensor.sheafTensor.{_, _, _, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- A cochain complex `K` of sheaves of `O`-modules on a ringed site is K-flat if the total tensor
complex `Tot(F ⊗_O K)` is acyclic for every acyclic cochain complex `F` of sheaves of
`O`-modules. -/
@[stacks 06YN]
abbrev KFlat (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ) : Prop :=
  ∀ F : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ,
    F.Acyclic → (((Tensor.tensorComplex R).obj F).obj K).Acyclic

/-- K-flatness on a ringed site is K-flatness for the bifunctor `⊗_O`. -/
theorem KFlat.kFlat_iff_kFlatBifunctor
    (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ) :
    KFlat R K ↔ CochainComplex.KFlatBifunctor.KFlat (Tensor.sheafTensor R) K :=
  Iff.rfl

end DCAG.SheafOfModules

end
