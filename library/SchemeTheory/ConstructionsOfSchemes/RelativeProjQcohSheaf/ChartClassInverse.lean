/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartClassInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassifyingTransport

/-!
# Quadruples on a scheme and on an open of the base

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S` and `V` an open of `S`. Classes of
quadruples for `𝒜` over morphisms `T ⟶ V ⟶ S` correspond to classes of quadruples for the
restriction `𝒜|_V` over the morphisms `T ⟶ V`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv`: the map from classes for `𝒜|_V`
  to classes for `𝒜`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv_chartClass`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClass_chartClassInv`: it is inverse to
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClass`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv_pullback`: it is natural in `T`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (V : S.Opens) {k : ℤ} {T : Scheme.{u}}

/-! ### The map -/

/-- An element of `F_d(T)` for the restriction `𝒜|_V` gives an element of `F_d(T)` for `𝒜`, over the
composite with the inclusion `V ⟶ S`. -/
def Fd.chartClassInv (η : Fd (situationAlgebra (A.restrict V.ι)) k T) :
    Fd (situationAlgebra A) k T :=
  Fd.baseChangeUp V.ι (situationAlgebra A) k (Fd.restrictPullbackEquiv A V.ι k T η)

/-- The morphism to `S` of this element is the composite of the morphism to `V` with the
inclusion. -/
@[simp] theorem Fd.chartClassInv_fst (η : Fd (situationAlgebra (A.restrict V.ι)) k T) :
    (Fd.chartClassInv A V η).1 = η.1 ≫ V.ι := rfl

/-! ### The two composites -/

/-- Equal elements of `F_d(T)` have equal classes of quadruples. -/
theorem Fd.heq_snd
    {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    {T : Scheme.{u}} {ξ η : Fd B d T} (h : ξ = η) : HEq ξ.2 η.2 := by
  subst h; rfl

/-- A class of quadruples for `𝒜` over a composite `T ⟶ V ⟶ S` is recovered from its class for
`𝒜|_V`. -/
theorem Fd.chartClassInv_chartClass (gV : T ⟶ V.toScheme)
    (q : Quotient (Quadruple.setoid (gV ≫ V.ι) (situationAlgebra A) k)) :
    Fd.chartClassInv A V (Fd.chartClass A V gV q) = ⟨gV ≫ V.ι, q⟩ := by
  change Fd.baseChangeUp V.ι (situationAlgebra A) k
      (Fd.restrictPullbackEquiv A V.ι k T
        ((Fd.restrictPullbackEquiv A V.ι k T).symm
          (Fd.baseChangeDownQ V.ι (situationAlgebra A) k gV q))) = _
  rw [Equiv.apply_symm_apply]
  exact Fd.baseChangeUp_baseChangeDownQ V.ι (situationAlgebra A) k gV q

/-- A class of quadruples for `𝒜|_V` is recovered from its class for `𝒜`. -/
theorem Fd.chartClass_chartClassInv (η : Fd (situationAlgebra (A.restrict V.ι)) k T) :
    Fd.chartClass A V η.1 (Fd.chartClassInv A V η).2 = η := by
  have h : Fd.baseChangeDownQ V.ι (situationAlgebra A) k η.1
        (Fd.chartClassInv A V η).2
      = Fd.restrictPullbackEquiv A V.ι k T η :=
    Fd.baseChangeDownQ_baseChangeUp V.ι (situationAlgebra A) k
      (Fd.restrictPullbackEquiv A V.ι k T η)
  change (Fd.restrictPullbackEquiv A V.ι k T).symm
      (Fd.baseChangeDownQ V.ι (situationAlgebra A) k η.1 (Fd.chartClassInv A V η).2) = η
  rw [h]
  exact (Fd.restrictPullbackEquiv A V.ι k T).symm_apply_apply η

/-! ### Naturality -/

/-- The map from `F_d(T)` for `𝒜|_V` to `F_d(T)` for `𝒜` is natural in `T`. -/
theorem Fd.chartClassInv_pullback {T' : Scheme.{u}} (g : T' ⟶ T)
    (η : Fd (situationAlgebra (A.restrict V.ι)) k T) :
    Fd.chartClassInv A V (Fd.pullback g η) = Fd.pullback g (Fd.chartClassInv A V η) := by
  rw [Fd.chartClassInv, Fd.chartClassInv, Fd.restrictPullbackEquiv_pullback]
  exact Fd.baseChangeUp_pullback V.ι (situationAlgebra A) k g _

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
