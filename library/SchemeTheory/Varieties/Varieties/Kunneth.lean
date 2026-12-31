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
# The Künneth formula over a field

Let `k` be a field and let `X` and `Y` be schemes over `k` carrying quasi-coherent modules `F`
and `G`. The cohomology of the external tensor product `pr₁^*F ⊗ pr₂^*G` on `X ×_k Y` is the
direct sum of the products `Hᵖ(X, F) ⊗_k Hᑫ(Y, G)` over the pairs with `p + q = n`.

## Main results

* `CochainComplex.Kunneth.kFlat_of_field`: every cochain complex of vector spaces over a field
  is K-flat.

## Implementation notes

Schemes over `k` are represented by explicit structure morphisms to `Spec k`, and the
cohomology of a module on such a scheme is the `k`-module `AlgebraicGeometry.cohomologyOverField`.
Because every complex of vector spaces is K-flat, the Künneth isomorphism for the derived tensor
product needs no boundedness hypothesis; the comparison of the cohomology of `X ×_k Y` with the
derived tensor product of the cohomologies of the factors is the content of Tag 0FLQ and enters
as `AlgebraicGeometry.KunnethDerivedData`.

## References

* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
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
    (CochainComplex.KFlat.truncLECocone_isColimit C)
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso
    ((MonoidalCategory.tensorLeft M).mapIso e) (h M hM)

end CochainComplex.Kunneth

end
