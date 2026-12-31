/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatEquivalenceIff.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalenceConverse

/-!
# Flatness of a sheaf of modules in terms of relations

## Main results

* `DCAG.SheafOfModules.isFlat_iff_hasLocalSingleRelationFactorizations_freeUniverse`: a sheaf of
  modules on a ringed site is flat if and only if every relation between its sections factors
  locally through a finite free module.

## References

* [Stacks Project, Lemma 18.28.14 (Tag 08FC)](https://stacks.math.columbia.edu/tag/08FC)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- A sheaf of modules on a ringed site is flat if and only if every relation `∑ᵢ aᵢ • sᵢ = 0`
between its sections factors locally through a finite free module by a matrix that annihilates the
relation. -/
@[sga "4 V 8.2.11" "(a), special case"]
theorem isFlat_iff_hasLocalSingleRelationFactorizations_freeUniverse
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    AlgebraicGeometry.SheafOfModules.IsFlat F ↔ HasLocalSingleRelationFactorizations O F :=
  ⟨hasLocalSingleRelationFactorizations_of_isFlat_freeUniverse,
    isFlat_of_hasLocalSingleRelationFactorizations_freeUniverse O F⟩

end DCAG.SheafOfModules
