/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Varieties/Kunneth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
import Preliminaries.Tags.StacksAttribute

/-!
# Complexes of vector spaces are K-flat

Every cochain complex of vector spaces over a field is K-flat. So the derived tensor product of two
such complexes is their tensor product, without a condition on boundedness; this is the algebraic
input of the Künneth formula over a field ([Stacks, Tag 0BEF]).

## Main results

* `CochainComplex.Kunneth.kFlat_of_field`: every cochain complex of vector spaces over a field
  is K-flat.

## References

* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped DirectSum TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace CochainComplex.Kunneth

/-- **Every cochain complex of vector spaces over a field is K-flat.** Each truncation is a
bounded above complex of flat modules, and K-flatness passes to the filtered colimit. -/
theorem kFlat_of_field {k : Type u} [Field k] (C : CochainComplex (ModuleCat.{u} k) ℤ) :
    C.KFlat := by
  have h : (colimit (CochainComplex.KFlat.truncLESequence C)).KFlat :=
    CochainComplex.KFlat.kFlat_colimit (CochainComplex.KFlat.truncLESequence C) (fun n ↦
      CochainComplex.KFlat.kFlat_of_flat (C.truncLE (n : ℤ)) n)
  let e := (colimit.isColimit (CochainComplex.KFlat.truncLESequence C)).coconePointUniqueUpToIso
    (CochainComplex.KFlat.isColimitTruncLECocone C)
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso
    ((MonoidalCategory.tensorLeft M).mapIso e) (h M hM)

end CochainComplex.Kunneth

end
