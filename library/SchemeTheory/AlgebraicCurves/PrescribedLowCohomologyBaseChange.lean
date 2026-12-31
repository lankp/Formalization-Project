/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PrescribedLowCohomologyBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Varieties.Curves.PrescribedLowCohomology

/-!
# Prescribed low cohomology of twists on a base change

Let $p \colon X' \to X$ be a morphism and $f' \colon X' \to \operatorname{Spec} K$ a scheme over a
field. An $\mathcal{O}_{X'}$-module can be twisted by the inverse image of an
$\mathcal{O}_X$-module.  The descending induction on $\dim_K H^0$ that reaches $\dim_K H^0 = 1$
and $H^1 = 0$ rests on one short exact sequence.

## Main definitions

* `AlgebraicGeometry.baseChangeTwist`: the twist $\mathcal{M} \otimes p^*\mathcal{L}_0$.
* `AlgebraicGeometry.HasPrescribedLowCohomology`: $H^1 = 0$ and $\dim_K H^0 = t$.

## Main results

* `AlgebraicGeometry.hasPrescribedLowCohomology_of_shortExact`: the dimension of $H^0$ drops by
  one along $0 \to \mathcal{F}_1 \to \mathcal{F}_2 \to \mathcal{F}_3 \to 0$ when $\dim_K
  H^0(\mathcal{F}_3) = 1$ and $H^0(\mathcal{F}_2) \to H^0(\mathcal{F}_3)$ is not zero.

## References

* [Stacks Project, Tag 0B9Y](https://stacks.math.columbia.edu/tag/0B9Y)
* [Stacks Project, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The twist $\mathcal{M} \otimes_{\mathcal{O}_{X'}} p^*\mathcal{L}_0$ of an
$\mathcal{O}_{X'}$-module $\mathcal{M}$ by the inverse image of an $\mathcal{O}_X$-module
$\mathcal{L}_0$ along $p \colon X' \to X$. -/
def baseChangeTwist {X X' : Scheme.{u}} (p : X' ⟶ X) (M : X'.Modules)
    (L₀ : X.Modules) : X'.Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X'.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ X'.presheaf (forget₂ CommRingCat RingCat)
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X')⟩).obj M).obj
    ((Scheme.Modules.pullback p).obj L₀)

/-- The module $\mathcal{M}$ on a scheme over a field $K$ satisfies $H^1(\mathcal{M}) = 0$, and
$H^0(\mathcal{M})$ is finite dimensional of dimension $t$. -/
structure HasPrescribedLowCohomology (K : Type u) [Field K] {X' : Scheme.{u}}
    (f' : X' ⟶ Spec (.of K)) (M : X'.Modules) (t : ℕ) : Prop where
  /-- The first cohomology vanishes. -/
  isZero_one : IsZero (cohomologyOverField K f' M 1)
  /-- The space of global sections is finite dimensional. -/
  finiteDimensional_zero : FiniteDimensional K (cohomologyOverField K f' M 0)
  /-- The space of global sections has dimension `t`. -/
  finrank_zero : Module.finrank K (cohomologyOverField K f' M 0) = t

/-- If $\mathcal{M}$ has prescribed low cohomology, then $\dim_K H^1(\mathcal{M}) = 0$. -/
theorem HasPrescribedLowCohomology.finrank_one {K : Type u} [Field K] {X' : Scheme.{u}}
    {f' : X' ⟶ Spec (.of K)} {M : X'.Modules} {t : ℕ}
    (h : HasPrescribedLowCohomology K f' M t) :
    Module.finrank K (cohomologyOverField K f' M 1) = 0 :=
  have := ModuleCat.subsingleton_of_isZero h.isZero_one
  Module.finrank_zero_of_subsingleton

/-- Prescribed low cohomology is invariant under isomorphism of modules. -/
theorem HasPrescribedLowCohomology.of_iso {K : Type u} [Field K] {X' : Scheme.{u}}
    {f' : X' ⟶ Spec (.of K)} {M N : X'.Modules} (e : M ≅ N) {t : ℕ}
    (h : HasPrescribedLowCohomology K f' M t) : HasPrescribedLowCohomology K f' N t where
  isZero_one := h.isZero_one.of_iso (cohomologyOverFieldIso K f' e 1).symm
  finiteDimensional_zero :=
    have := h.finiteDimensional_zero
    LinearEquiv.finiteDimensional (cohomologyOverFieldIso K f' e 0).toLinearEquiv
  finrank_zero := (finrank_cohomologyOverField_eq_of_iso K f' e 0).symm.trans h.finrank_zero

/-- Let $0 \to \mathcal{F}_1 \to \mathcal{F}_2 \to \mathcal{F}_3 \to 0$ be exact with
$H^1(\mathcal{F}_2) = 0$, $\dim_K H^0(\mathcal{F}_2) = t + 1$ and $\dim_K H^0(\mathcal{F}_3) = 1$,
and let some class of $H^0(\mathcal{F}_2)$ have nonzero image in $H^0(\mathcal{F}_3)$.  Then
$H^1(\mathcal{F}_1) = 0$ and $\dim_K H^0(\mathcal{F}_1) = t$. -/
theorem hasPrescribedLowCohomology_of_shortExact (K : Type u) [Field K] {X' : Scheme.{u}}
    (f' : X' ⟶ Spec (.of K)) {S : ShortComplex X'.Modules} (hS : S.ShortExact) (t : ℕ)
    (hmid : HasPrescribedLowCohomology K f' S.X₂ (t + 1))
    (hright : Module.finrank K (cohomologyOverField K f' S.X₃ 0) = 1)
    {a : cohomologyOverField K f' S.X₂ 0}
    (ha : cohomologyOverFieldMap K f' S.g 0 a ≠ 0) :
    HasPrescribedLowCohomology K f' S.X₁ t := by
  obtain ⟨hrk, hvan, hfd⟩ := finrank_cohomologyOverField_zero_add_one_eq_of_shortExact K f' hS
    hmid.finiteDimensional_zero hright hmid.isZero_one ha
  refine ⟨hvan, hfd, ?_⟩
  rw [hmid.finrank_zero] at hrk
  lia

end AlgebraicGeometry

end
