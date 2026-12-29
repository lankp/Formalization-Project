/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/IdealPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Ideal powers in the limit of an adic inverse system

Let `X` be a scheme, `I` a quasi-coherent ideal sheaf of finite type on `X` and `(F_n)` an adic
inverse system of quasi-coherent modules with limit `F = lim F_n`. The subsheaf `I^n F` of the
limit is the limit of the subsheaves `I^n F_m`: a morphism `T ⟶ F` factors through `I^n F`
exactly when each of its projections `T ⟶ F_m`, for `m` large enough, factors through
`I^n F_m`.

## Main results

* `DCAG.Algebraization.idealPowerMultiple_le_sheafSubmoduleComap` — a morphism carries `I^n M`
  into any subsheaf of the target containing `I^n N`.
* `DCAG.Algebraization.comp_sheafBot_ι_eq_zero` — a morphism factoring through the zero
  subsheaf is zero.

## Implementation notes

The system is zero-indexed, so the source's condition `m ≥ n` on the index of the term reads
`n ≤ m + 1` here. Only one projection is ever needed: once `n = k + 1`, the term `F_k` already
has `I^(k+1) F_k = 0`, so a morphism whose projection to `F_k` lands in `I^(k+1) F_k` has
vanishing projection to `F_k`, and therefore factors through the kernel of that projection,
which is `I^(k+1) F` by `exists_idealPowerQuotientIso`. The other direction is functoriality
of `I^n`.

Comparison of two subsheaves is stated through the preimage subsheaf
`AlgebraicGeometry.sheafSubmoduleComap` and the induced morphism
`AlgebraicGeometry.sheafSubmoduleMap`.

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf` and the two
presentations carry separately declared category instances, so a rewrite under a composite that
mixes them is not type-correct at the transparency `rw` builds its motive at; several proofs
below are therefore written as explicit `Category.assoc` and `congrArg` chains. For the same
reason the equalities whose right-hand side is a zero morphism carry an explicit type ascription
naming the category.

## References

* [Stacks Project, Tag 0EI8](https://stacks.math.columbia.edu/tag/0EI8)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-! ### Bridging instances for the scalar action on sections

The module structure on sections is declared over `X.ringCatSheaf.obj.obj U` in
`Mathlib.Algebra.Category.ModuleCat.Sheaf` and over `Γ(X, U)` in
`Mathlib.AlgebraicGeometry.Modules.Sheaf`, and instance search cannot cross the `TopCat.Sheaf`
definition to see that the two agree. The bridging instances are stated once in
`Completion.IdealPowerQuasicoherent` and re-enabled here. -/

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf
  sectionsModuleRingCatSheaf monoSubmoduleι

/-- A morphism of sheaves of modules carries `I ^ n M` into any subsheaf of the target
containing `I ^ n N`. -/
public lemma idealPowerMultiple_le_sheafSubmoduleComap {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) {M N : X.Modules} (f : M ⟶ N) (Q : N.Submodule)
    (hq : idealPowerMultiple I n N ≤ Q) :
    idealPowerMultiple I n M ≤ AlgebraicGeometry.sheafSubmoduleComap f Q := by
  refine (idealPowerMultiple_le_iff I n M _).2 fun U => ?_
  have hqU : I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(N, U)) ≤ Q.toSubmodule.obj (op U.1) :=
    (idealPowerMultiple_le_iff I n N Q).mp hq U
  exact (Submodule.smul_top_le_comap_smul_top (I.ideal U ^ n)
    (ModuleCat.Hom.hom (f.val.app (op U.1)))).trans (Submodule.comap_mono hqU)

/-- A morphism factoring through the zero subsheaf of `M` is the zero morphism. -/
public lemma comp_sheafBot_ι_eq_zero {X : Scheme.{u}} {M T : X.Modules}
    (g : T ⟶ (⊥ : M.Submodule).toSheafOfModules) :
    g ≫ (⊥ : M.Submodule).ι = (0 : T ⟶ M) := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext x
  have hx : ((g.app V).hom x).1 ∈ (⊥ : Submodule (X.ringCatSheaf.obj.obj (op V)) Γ(M, V)) :=
    (SetLike.ext_iff.mp (SheafOfModules.Submodule.bot_obj M (op V)) _).mp
      ((g.app V).hom x).property
  simp only [Scheme.Modules.Hom.zero_app]
  exact (Submodule.mem_bot _).mp hx

end DCAG.Algebraization

end

end
