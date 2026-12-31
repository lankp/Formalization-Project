/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Trivialize

/-!
# Multiplication by a global section on its nonvanishing locus

Let `u` be a global section of an invertible module `M` on a scheme. Over an open `W` in the
nonvanishing locus of `u`, multiplication by `u` is an isomorphism from `Γ(X, W)` to `Γ(M, W)`
([Stacks, Tag 01CY]).

## Main definitions

* `DCAG.TensorPowerTrivialize.resTop`: the restriction of a global section to an open.
* `DCAG.TensorPowerTrivialize.smulSpan`: multiplication by `u`, as a linear map
  `Γ(X, W) →ₗ Γ(M, W)`.
* `DCAG.TensorPowerTrivialize.trivEquiv`: the same as a linear equivalence, for `W` in the
  nonvanishing locus of `u`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorSheafification

universe u

namespace DCAG.TensorPowerTrivialize

variable {X : Scheme.{u}} (M : X.Modules)

/-! ### Restriction of a global section -/

/-- The restriction of a global section of a module to an open. -/
noncomputable abbrev resTop (u : Γ(M, ⊤)) (W : X.Opens) : Γ(M, W) :=
  M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op u

/-- Restricting the restriction of a global section is restricting the section. -/
theorem res_resTop (u : Γ(M, ⊤)) {W W' : X.Opens} (h : W' ⟶ W) :
    M.presheaf.map h.op (resTop M u W) = resTop M u W' := by
  exact (M.presheaf.map_comp_apply _ _ u).symm

/-- The restriction of `a • u` is the restriction of `a` times that of `u`. -/
theorem map_smul_resTop (u : Γ(M, ⊤)) {W W' : X.Opens} (h : W' ⟶ W) (a : Γ(X, W)) :
    M.presheaf.map h.op (a • resTop M u W) = X.presheaf.map h.op a • resTop M u W' := by
  rw [Scheme.Modules.map_smul, res_resTop]

/-! ### Multiplication by a global section -/

/-- Multiplication by a global section, as a `Γ(X, W)`-linear map from `Γ(X, W)` to `Γ(M, W)`. -/
noncomputable def smulSpan (u : Γ(M, ⊤)) (W : X.Opens) : Γ(X, W) →ₗ[Γ(X, W)] Γ(M, W) :=
  LinearMap.toSpanSingleton _ _ (resTop M u W)

/-- `smulSpan M u W` sends `a` to `a • u`. -/
@[simp] theorem smulSpan_apply (u : Γ(M, ⊤)) (W : X.Opens) (a : Γ(X, W)) :
    smulSpan M u W a = a • resTop M u W := rfl

variable [DCAG.Ample.IsInvertibleModule X M]

/-- Over an open `W` in the nonvanishing locus of a global section `u` of an invertible module `M`,
multiplication by `u` is an isomorphism `Γ(X, W) ≃ₗ Γ(M, W)` ([Stacks, Tag 01CY]). -/
noncomputable def trivEquiv (u : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M u) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective (smulSpan M u W)
    (DCAG.NonvanishingSpelling.bijective_smul X M u hW)

/-- `trivEquiv M u hW` sends `a` to `a • u`. -/
@[simp] theorem trivEquiv_apply (u : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M u) (a : Γ(X, W)) :
    trivEquiv M u hW a = a • resTop M u W := rfl

/-- The ratio of a section `m` by `u`, times `u`, is `m`. -/
theorem trivEquiv_symm_smul (u : Γ(M, ⊤)) {W : X.Opens}
    (hW : W ≤ DCAG.NonvanishingOpen.nonvanishingOpen X M u) (m : Γ(M, W)) :
    (trivEquiv M u hW).symm m • resTop M u W = m :=
  (trivEquiv M u hW).apply_symm_apply m

end DCAG.TensorPowerTrivialize
