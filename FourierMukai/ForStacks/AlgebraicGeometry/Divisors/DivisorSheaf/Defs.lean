/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sheaf
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.SubmoduleKernel

/-!
# The sheaf of a Weil divisor

The sheaf $\mathcal{O}_W(D)$ of a Weil divisor `D` on a normal scheme is the subsheaf of the
rational functions `f` with $\operatorname{div}(f) + D \geq 0$.

## Main definitions

* `AlgebraicGeometry.divisorSections`: the sections of $\mathcal{O}_W(D)$ over an open subset.
* `AlgebraicGeometry.divisorSubsheaf`, `AlgebraicGeometry.divisorSheaf`: the sheaf
  $\mathcal{O}_W(D)$.
* `AlgebraicGeometry.divisorSheafValues`: a section of $\mathcal{O}_W(D)$ as a rational function.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1).
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Order

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- The sections of $\mathcal{O}_W(D)$ over `U`, as a submodule of the rational functions on `U`. -/
noncomputable def divisorSections (D : AlgebraicCycle W ℤ) (U : W.Opens) :
    Submodule Γ(W, U) Γ(W.genericFunctionsSheaf, U) where
  carrier := {s | IsDivisorSection D U (Scheme.genericValues U s)}
  zero_mem' := by
    rw [Set.mem_ofPred, map_zero]
    exact fun x _ _ h0 ↦ absurd rfl h0
  add_mem' hs ht := by
    rw [Set.mem_ofPred, map_add]
    exact hs.add ht
  smul_mem' r s hs := by
    classical
    let g : W.GenericFunctions := fun η ↦ if hη : η.1 ∈ U then W.presheaf.germ U η.1 hη r else 0
    have hg (η : genericPoints W) (hη : η.1 ∈ U) : g η = W.presheaf.germ U η.1 hη r :=
      dite_eq_left hη
    have h0 := (Scheme.exists_section_iff_forall_orderAt_nonneg U g).1
      ⟨r, fun η hη ↦ (hg η hη).symm⟩
    refine (IsDivisorSection.mul hs h0).congr fun η hη ↦ ?_
    rw [Scheme.genericValues_smul r s hη, Pi.mul_apply, hg η hη]

/-- **Definition 9.2 (1)** (`def:vanishing-divisors`), the sheaf $\mathcal{O}_W(D)$ of a Weil
divisor, as a subsheaf of the sheaf of rational functions.

Source statement: "The sheaf $\mathcal{O}_W(D)$ of a Weil divisor $D$ is the following subsheaf of
the constant sheaf of rational functions.  Its sections over an open subscheme $U \subseteq W$ are
the rational functions $f$ such that $\operatorname{div}(f)|_V + D|_V \geq 0$ for every connected
component $V$ of $U$ on which $f \neq 0$." -/
@[paper Lan26m "def:vanishing-divisors" "(1, sheaf of a divisor)"]
noncomputable def divisorSubsheaf (D : AlgebraicCycle W ℤ) :
    _root_.SheafOfModules.Submodule W.genericFunctionsSheaf where
  obj U := divisorSections D U.unop
  map {U V} i s hs := (IsDivisorSection.mono hs i.unop.le).congr
    fun _ hη ↦ (Scheme.genericValues_map i.unop s hη).symm
  isSheaf {U} s hs := fun x hx ↦ by
    obtain ⟨V, i, hi, hxV⟩ := hs x hx
    exact IsDivisorSection.congr hi (fun _ hη ↦ Scheme.genericValues_map i s hη) x hxV

/-- The sheaf $\mathcal{O}_W(D)$ of a Weil divisor, as a sheaf of modules. -/
noncomputable abbrev divisorSheaf (D : AlgebraicCycle W ℤ) : W.Modules :=
  SheafOfModules.Submodule.asModules (divisorSubsheaf D)

/-- A section of $\mathcal{O}_W(D)$ over `U` as a rational function of `W`, extended by zero to the
components which do not meet `U`. -/
noncomputable def divisorSheafValues (D : AlgebraicCycle W ℤ) (U : W.Opens) :
    Γ(divisorSheaf D, U) →+ W.GenericFunctions :=
  (Scheme.genericValues U).comp ((SheafOfModules.Submodule.ιModules (divisorSubsheaf D)).app U).hom

end AlgebraicGeometry
