/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/QcqsTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration

/-!
# The trace map of the right adjoint of derived direct image

Let `f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated schemes and `a` the right adjoint
of `Rf_*` on `D_QCoh` ([Stacks, Tag 0A9E]).  The counit of the adjunction is the trace map
`Tr_f : Rf_* ∘ a ⟶ id` of [Stacks, Tag 0AWG].

## Main definitions

* `DCAG.Duality.qcqsTrace`: the trace map `Tr_f`.

## Main results

* `DCAG.Duality.twistedInverseImageAdjunction_homEquiv_symm_qcqs`: the bijection
  `Hom_X(L, a(K)) ⟶ Hom_Y(Rf_*L, K)` is `φ ↦ Tr_{f,K} ∘ Rf_*φ`.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0AWG](https://stacks.math.columbia.edu/tag/0AWG)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] (f : X ⟶ Y)

/-- **The trace map `Tr_f : Rf_* ∘ a ⟶ id`** of a morphism `f : X ⟶ Y` of quasi-compact and
quasi-separated schemes: the counit of the adjunction `Rf_* ⊣ a` on `D_QCoh`. -/
@[stacks 0AWG]
def qcqsTrace :
    twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f) ⋙
        quasiCoherentDerivedPushforward f (isQuasicoherent_homology_derivedPushforward_of_qcqs f) ⟶
      𝟭 _ :=
  (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).counit

/-- **The bijection `Hom_X(L, a(K)) ⟶ Hom_Y(Rf_*L, K)` of the adjunction `Rf_* ⊣ a` is
`φ ↦ Tr_{f,K} ∘ Rf_*φ`** for a morphism `f : X ⟶ Y` of quasi-compact and quasi-separated schemes.
See also [Stacks, Tag 0AWG]. -/
theorem twistedInverseImageAdjunction_homEquiv_symm_qcqs (L : quasiCoherentDerivedCategory X)
    (K : quasiCoherentDerivedCategory Y)
    (φ : L ⟶ (twistedInverseImage f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj K) :
    ((twistedInverseImageAdjunction f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).homEquiv L K).symm φ =
      (quasiCoherentDerivedPushforward f
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map φ ≫
        (qcqsTrace f).app K :=
  (twistedInverseImageAdjunction f
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).homEquiv_counit L K φ

end DCAG.Duality

end
