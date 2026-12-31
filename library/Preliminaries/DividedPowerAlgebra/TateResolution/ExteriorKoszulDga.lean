/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ExteriorKoszulDga.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorDividedPowers
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.MoreOnAlgebra.Cone
public import Preliminaries.MoreOnAlgebra.Semilinear

/-!
# The Koszul algebra as a differential graded algebra with divided powers

## Main definitions

* `DividedPowers.TateResolution.koszulGradedDPAlgebra`: the exterior algebra of $R^r$ as a graded
  algebra with divided powers.

## Main results

* `DividedPowers.TateResolution.isDifferentialGradedAlgebra_contraction`: the contraction by a
  linear form is a differential on the exterior algebra.

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 0GZ4](https://stacks.math.columbia.edu/tag/0GZ4)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

open scoped ExteriorAlgebra

section Map

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- For $l : M \to N$ and $\psi : N \to R$ the map $\bigwedge l$ carries the contraction by
$\psi \circ l$ to the contraction by $\psi$. -/
theorem contractLeft_exteriorAlgebraMap (l : M →ₗ[R] N) (ψ : Module.Dual R N)
    (u : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft ψ (ExteriorAlgebra.map l u) =
      ExteriorAlgebra.map l (CliffordAlgebra.contractLeft (ψ ∘ₗ l) u) := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, _root_.map_zero]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, hx, hy]
  | ι_mul x m hx =>
    rw [_root_.map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, _root_.map_sub, _root_.map_smul, _root_.map_mul,
      ExteriorAlgebra.map_apply_ι, hx, LinearMap.comp_apply]

end Map

section Dga

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The exterior algebra with the contraction by a linear form is a differential graded algebra. -/
@[ega "III 1.1.1" "partial"]
theorem isDifferentialGradedAlgebra_contraction (φ : Module.Dual R E) :
    IsDifferentialGradedAlgebra (exteriorGrade R E) (Koszul.contraction φ) where
  d_grade_zero := fun hx ↦
    Koszul.contraction_eq_zero_of_mem_zero φ hx
  d_mem := fun {n _} hx ↦ Koszul.contraction_mem φ n hx
  d_sq_zero := fun x ↦ CliffordAlgebra.contractLeft_contractLeft φ x
  leibniz := fun {i _ _ y} hx _ ↦ Koszul.contraction_mul_of_mem φ i hx y

end Dga

section Bundle

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The exterior algebra of $R^r$, graded by the exterior powers, with its divided powers. -/
noncomputable def koszulGradedDPAlgebra : GradedDPAlgebra.{u, u} R where
  carrier := ExteriorAlgebra R (Fin r → R)
  ring := inferInstance
  algebra := inferInstance
  grade := exteriorGrade R (Fin r → R)
  graded := inferInstance
  strict := inferInstance
  gamma := exteriorDividedPowerStructure R r

end Bundle

end DividedPowers.TateResolution
