/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/PowerAnnihilated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient

/-!
# Sheaves annihilated by a power of an ideal sheaf

Let `X` be a scheme, `I` a quasi-coherent sheaf of ideals on `X` presented by its affine-local
ideal data, and `M` a sheaf of modules on `X`. The algebraization theorems of Stacks chapter 52
measure the failure of a comparison map to be an isomorphism by asking that its kernel and
cokernel be *annihilated by a power of `I`*: that `I ^ n M = 0` for some `n`, where `I ^ n M` is
the subsheaf `DCAG.Algebraization.idealPowerMultiple`. For an inverse system one asks for a
single `n` that works for every term at once.

This file introduces the two predicates and translates them into the elementwise module language
in which the affine descent arguments are phrased: `I ^ n M = 0` holds exactly when, on every
affine open `U`, every `r ∈ I(U) ^ n` kills every section of `M` over `U`. The translation is an
immediate consequence of the affine-local universal property of `I ^ n M` together with the
vanishing of the sections of the zero subsheaf, and in particular needs no quasi-coherence of
`M`: the condition `I ^ n M ≤ 0` is tested against a submodule whose sections are zero, which is
precisely a family of affine-local inequalities.

Two further facts make the predicates usable. The annihilation condition is preserved on
increasing the exponent, because `I ^ m ≤ I ^ n` for `n ≤ m`; this is what allows two
power-annihilated objects to be put under one common exponent. And on each affine open the
sections of a power-annihilated sheaf are an `I(U)`-power torsion module in the sense of
`IsIPowerTorsion`, which is the hypothesis consumed by the formal glueing descent over the
affine charts.

The elementwise translation also makes the condition *local on the base*: `I ^ n M = 0` may be
checked on an open covering, which is the converse of
`DCAG.Algebraization.idealPowerMultiple_restrict_eq_bot`. Both sides are conditions on the
sections over affine opens, every affine open of `X` is covered by affine opens contained in a
member of the covering, and over such an affine open the restriction map carries `I(V) ^ n` onto
`I(A) ^ n`; the sheaf condition on `M` then promotes the local vanishing of a product `r • x` to
its vanishing. Passing from a *fixed* exponent to the predicate `IsPowerAnnihilated` costs the
quasi-compactness of `X`, since the predicate demands one exponent valid on every affine open
while the local data supply one exponent per open: on a Noetherian scheme the affine opens admit
a finite subcovering and the largest of the finitely many exponents works everywhere. This is why
Stacks 0889 is stated for a Noetherian rather than a locally Noetherian scheme.

## Main results

* `DCAG.Algebraization.bot_submodule_obj_eq_bot` — the sections of the zero subsheaf vanish.
* `DCAG.Algebraization.idealPowerMultiple_eq_bot_iff_affine_smul_top` and
  `DCAG.Algebraization.idealPowerMultiple_eq_bot_iff_affine_sections_annihilated` — the
  affine-local translation of `I ^ n M = 0`, in submodule and in elementwise form.
* `DCAG.Algebraization.affine_sections_annihilated_of_idealPowerMultiple_eq_bot` — the
  direction of that translation used to produce annihilation of sections.
* `DCAG.Algebraization.eq_zero_of_affine_cover` — a section vanishes as soon as it vanishes over
  every affine open subordinate to a given open covering.

## Implementation notes

The predicates do *not* require the exponent to be positive. This is harmless and it is the
weaker of the two possible conventions, because the exponent `0` does not trivialize the
condition: `I(U) ^ 0` is the unit ideal, so by
`idealPowerMultiple_eq_bot_iff_affine_sections_annihilated` the case `n = 0` says that `1` kills
every section, that is, that `M` is the zero sheaf. Dropping the positivity hypothesis therefore
makes the predicate easier to establish and no harder to use, and
`IsPowerAnnihilated.exists_pos` lets any consumer that needs a positive exponent — for instance
to produce an `IsIPowerTorsion` hypothesis, whose definition does demand positivity — recover
one by replacing `n` with `n + 1` through `idealPowerMultiple_eq_bot_of_le`.

`IsKernelCokernelAnnihilatedByPower` does by contrast demand a positive exponent, because the
condition it formalizes is stated for `t ≥ 1`. Nothing is lost: the exponent may always be
increased by `IsKernelCokernelAnnihilatedByPower.of_le`, which is what makes the positivity
costless to supply, and carrying it in the predicate means a consumer needing a positive power
of `I` — for instance to obtain `IsIPowerTorsion` sections of a levelwise kernel — reads it off
directly.

The condition on a morphism is phrased with the *levelwise* kernels and cokernels
`kernel (α.app (op k))`, formed in the abelian category `X.Modules`. This is what the source
condition says, and it is not interchangeable with a kernel formed in a category of coherent
adic systems: there the cokernel is computed levelwise but the kernel is not, the discrepancy
being exactly the Artin–Rees stabilization. No abelian structure on a category of adic systems
is therefore presupposed here, and a morphism of inverse systems is all that is required.

An inverse system is a functor out of `ℕᵒᵖ`, matching
`DCAG.Algebraization.AdicInverseSystem`; the predicate quantifies over the natural number
index rather than over objects of `ℕᵒᵖ`, since that is the form in which the terms of an adic
system are named.

The elementwise characterization is stated with the quantifiers in the order
`∀ r ∈ I(U) ^ n, ∀ x`, mirroring `IsIPowerTorsion`, and is derived from the submodule form
`I(U) ^ n · Γ(M, U) = 0` through `Submodule.le_annihilator_iff`, so no induction over products
of ideal elements is needed in either direction.

## References

* [Stacks Project, Tag 0888](https://stacks.math.columbia.edu/tag/0888)
* [Stacks Project, Tag 0889](https://stacks.math.columbia.edu/tag/0889)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u v

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X : Scheme.{u}}

/-- An ideal annihilates the whole of a module exactly when each of its elements kills each
element of the module. -/
public lemma ideal_smul_top_eq_bot_iff {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (J : Ideal R) :
    J • (⊤ : Submodule R M) = ⊥ ↔ ∀ r ∈ J, ∀ x : M, r • x = 0 := by
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  simp [IsConcreteLE.le_iff, Module.mem_annihilator]

/-- The sections of the zero subsheaf of a module on a scheme vanish over every open.

This is `SheafOfModules.Submodule.bot_obj` for a module presented as `X.Modules`. -/
@[simp]
public lemma bot_submodule_obj_eq_bot (M : X.Modules) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    (⊥ : M.Submodule).toSubmodule.obj U = ⊥ :=
  SheafOfModules.Submodule.bot_obj M U

/-- **The affine-local translation of annihilation by `I ^ n`.** The subsheaf `I ^ n M` is zero
exactly when `I(U) ^ n · Γ(M, U)` is zero for every affine open `U`.

No quasi-coherence of `M` is needed: the condition `I ^ n M ≤ 0` is the affine-local universal
property of `I ^ n M` tested against a submodule all of whose sections vanish. -/
public theorem idealPowerMultiple_eq_bot_iff_affine_smul_top (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) :
    idealPowerMultiple I n M = ⊥ ↔
      ∀ U : X.affineOpens, I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) = ⊥ := by
  rw [eq_bot_iff, idealPowerMultiple_le_iff]
  simp only [bot_submodule_obj_eq_bot]
  exact forall_congr' fun _ ↦ le_bot_iff

/-- **The elementwise form of annihilation by `I ^ n`.** The subsheaf `I ^ n M` is zero exactly
when, on every affine open `U`, every element of `I(U) ^ n` kills every section of `M` over
`U`. -/
public theorem idealPowerMultiple_eq_bot_iff_affine_sections_annihilated (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) :
    idealPowerMultiple I n M = ⊥ ↔
      ∀ U : X.affineOpens, ∀ r ∈ I.ideal U ^ n, ∀ x : Γ(M, U), r • x = 0 := by
  rw [idealPowerMultiple_eq_bot_iff_affine_smul_top]
  exact forall_congr' fun U ↦ ideal_smul_top_eq_bot_iff _

/-- If `I ^ n M` is zero then `I(U) ^ n` kills the sections of `M` over every affine open `U`. -/
public theorem affine_sections_annihilated_of_idealPowerMultiple_eq_bot {I : X.IdealSheafData}
    {n : ℕ} {M : X.Modules} (hM : idealPowerMultiple I n M = ⊥) (U : X.affineOpens)
    {r : Γ(X, U)} (hr : r ∈ I.ideal U ^ n) (x : Γ(M, U)) : r • x = 0 :=
  (idealPowerMultiple_eq_bot_iff_affine_sections_annihilated I n M).1 hM U r hr x

/-- **Separatedness in the form the covering argument needs.** A section of a sheaf of modules on
a scheme vanishes as soon as its restriction vanishes over every affine open contained both in
its domain and in a member of a given open covering.

Those affine opens do cover the domain, because the affine opens of a scheme form a basis of its
topology; the conclusion is then the sheaf condition for the zero subsheaf of `M`, whose sections
vanish over every open. -/
public theorem eq_zero_of_affine_cover {X : Scheme.{u}} {M : X.Modules} {V : X.Opens}
    (s : Γ(M, V)) {J : Type v} (U : J → X.Opens) (hU : iSup U = ⊤)
    (hs : ∀ (A : X.affineOpens) (j : J) (hAV : A.1 ≤ V), A.1 ≤ U j →
      M.val.map (homOfLE hAV).op s = 0) :
    s = 0 := by
  have hmem : s ∈ (⊥ : M.Submodule).toSubmodule.obj (op V) := by
    refine (⊥ : M.Submodule).isSheaf s ?_
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    have hxU : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (V ⊓ U j : X.Opens) from ⟨hx, hj⟩) (V ⊓ U j).2
    refine ⟨A, homOfLE (le_trans hAV inf_le_left), ?_, hxA⟩
    have hz := hs ⟨A, hA⟩ j (le_trans hAV inf_le_left) (le_trans hAV inf_le_right)
    exact Eq.mpr (congrArg (fun y => y ∈ (⊥ : M.Submodule).toSubmodule.obj (op A)) hz)
      (Submodule.zero_mem _)
  have hbot : s ∈ (⊥ : Submodule Γ(X, V) Γ(M, V)) := bot_submodule_obj_eq_bot M (op V) ▸ hmem
  exact (Submodule.mem_bot _).1 hbot

end DCAG.Algebraization

end
