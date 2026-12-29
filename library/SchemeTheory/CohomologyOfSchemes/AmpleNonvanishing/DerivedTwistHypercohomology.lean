/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/DerivedTwistHypercohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.TwistHomology
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOfSheaves.InternalHom.GlobalDerivedHomOnASpace
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# A cocycle in the twist makes the twisted hypercohomology nonzero

Let `X` be a scheme, `L` an invertible `𝒪_X`-module and `H` a complex of `𝒪_X`-modules. A global
section of the degree-`p` cycles of the termwise twist `p ↦ H^p ⊗_{𝒪_X} L` whose class in the
cohomology sheaf `H^p(H ⊗ L)` is nonzero makes the derived hypercohomology

`H^p(X, Q(H) ⊗^𝐋_{𝒪_X} L[0])`

nonzero.

## Main definitions

* `DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIsoStandard`:
  `K ⊗^𝐋_{𝒪_X} L[0] ≅ Q(p ↦ K^p ⊗_{𝒪_X} L)` at the **standard** model of the derived category.

## Implementation notes

**Why the derived twist is rebuilt here.**
`DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIso` is the same isomorphism at the
*locally small* model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, which is what
instance search finds in its file; the hypercohomology identification of [Stacks, Tag 08JA] that
the conclusion of [Stacks, Tag 0BQR] is stated through exists only at
`CategoryTheory.HasDerivedCategory.standard`, and a morphism of one model cannot be composed with
a morphism of the other. The derived tensor product of [Stacks, Tag 06YH] carries a *free*
`HasDerivedCategory` binder (`DCAG.Cohomology.TorAmplitude.derTensor`), so its `comparisonRight`
field is available at the standard model verbatim, and the second half of the composite —
`DCAG.AmpleNonvanishing.totalTensorSingleTermwiseIso` — mentions no derived category at all.
So the only thing re-read at the standard model is the one-sided K-flat comparison, with the same
K-flatness input `DCAG.AmpleNonvanishing.kFlat_single_of_isInvertibleModule`.

**The spelling of the derived tensor product.** `DCAG.Duality.derivedTensor X` is an
abbreviation for `(DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor` whose type is
written over `X.Modules`; writing it that way in a statement sends instance search for
`HasDerivedCategory X.Modules` to the *global* locally small instance even with
`CategoryTheory.HasDerivedCategory.standard` installed at priority 10000, and the resulting
`Iso.{u, u+1}` cannot receive the `Iso.{u+1, u+1}` that `comparisonRight` produces. So the derived
tensor product is written out as `derTensor` at the single spelling
`DCAG.DerivedTensor.RingedSite.Modules X.sheaf`, which is also the spelling the K-flatness
predicate, the total tensor complex and `DCAG.AmpleNonvanishing.termwiseTwist` are stated at.

**The spelling of the unit, and why `≠ 0` depends on it.** The domain of `ψ` is written
`SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)`, the same sheaf of rings
the twist itself is stated over, and *not*
`DCAG.SheafOfModules.structureSheaf X.toRingedSpace.sheaf`, which is the spelling
`DCAG.SheafOfModules.not_isZero_homology_derivedModuleGlobalSections_of_cycleHom` uses. The two
sheaves of rings are definitionally equal, so the statement elaborates either way and the
morphism is passed to that lemma unchanged. But `Tensor.ringSheaf` is a plain `def` while
`structureSheaf` is a reducible abbreviation, and instance search unfolds neither: with the two
spellings mixed, the category instance of the morphism type comes from the twist and the object
from the unit, and `AddCommGroup (M ⟶ N)` can be matched against the pair only by unfolding
`Tensor.ringSheaf`. The numeral `0` of `ψ ≫ homologyπ p ≠ 0` is then rejected for want of
`OfNat _ 0`. Writing both at `Tensor.ringSheaf` removes the mismatch.

For the same reason the cocycle condition fed to that lemma is a term and not a `rw`: its
expected type reads the differential and the inclusion of cycles at the `structureSheaf`
spelling while `DCAG.AmpleNonvanishing.termwiseTwist` carries the other one, so the composition
operators in the goal are not syntactically equal and `rw [Category.assoc]` reports that it
cannot find `(f ≫ g) ≫ h`. `Category.assoc` applied as a term is elaborated at default
transparency, where the two meet.

## References

* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Ample
open DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.AmpleNonvanishing

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The derived twist by an invertible module is the termwise twist**, at the standard model of
the derived category. This is
`DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIso` re-read at the model the
hypercohomology identification of [Stacks, Tag 08JA] lives at; see the implementation notes. -/
def derivedTensorSingleInvertibleTermwiseIsoStandard (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] (K : DCAG.Duality.TensorComplex X) :
    (((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor.obj
          (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj
          ((HomologicalComplex.single (DCAG.DerivedTensor.RingedSite.Modules X.sheaf)
            (ComplexShape.up ℤ) 0).obj L))) ≅
      DerivedCategory.Q.obj (termwiseTwist X L K) :=
  (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparisonRight K _
      (kFlat_single_of_isInvertibleModule X L) ≪≫
    DerivedCategory.Q.mapIso (totalTensorSingleTermwiseIso X L K)

end DCAG.AmpleNonvanishing

end
