/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Preliminaries.Tags.StacksAttribute

/-!
# The cycle associated to a coherent sheaf

Let `X` be a scheme locally of finite type over the base scheme `S` of chapter 42 of the Stacks
Project and let `F` be a coherent `𝒪_X`-module. Each irreducible component `Z' ⊆ Supp(F)` carries
a multiplicity: at its generic point `ξ` the stalk `F_ξ` is an `𝒪_{X,ξ}`-module of finite length,
and that length is `m_{Z',F}`. The cycle associated to `F` in dimension `k` is
`[F]_k = ∑ m_{Z',F} [Z']`, the sum running over those components of delta-dimension `k`.

As in the source, `[F]_k` is formed only when the delta-dimension of the support does not exceed
`k`; that bound is what makes every point of the support contributing a nonzero coefficient the
generic point of a component, so that the coefficient family has locally finite support.

## Main definitions

* `DCAG.Chow.sheafMultiplicity` — the multiplicity `m_{Z',F}`, read at a point of `X` as the
  length of the stalk there (Stacks 02QX, part (1)).

## Implementation notes

The multiplicity is defined at every point of `X`, as the length of the stalk there; it is the
multiplicity of the source exactly at a generic point of a component of the support, where the
length is finite by `DCAG.Chow.isFiniteLength_stalk_of_isGenericPoint_component_supp`.
`Module.length` is `ℕ∞`-valued and `ENat.toNat` lands the multiplicity in `ℤ`, so no information
is lost at such a point.

Mathlib's `AlgebraicGeometry.AlgebraicCycle` indexes a prime cycle by the generic point of its
support, so the condition "the component has delta-dimension `k`" is recorded at a point `x` as
`DCAG.Chow.relativeDimension C.dimensionFunction f x = k`, the delta-dimension of `closure {x}`.
This is the same convention as `DCAG.Chow.closedSubschemeCycleCoeff`, the corresponding
coefficient function for a closed subscheme.

## References

* [Stacks Project, Tag 02QW](https://stacks.math.columbia.edu/tag/02QW)
* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- **Stacks 02QX.** The length of the stalk of a sheaf of modules at a point, as an integer. At
a generic point of an irreducible component of the support of a coherent sheaf this length is
finite and is the multiplicity of that component in the sheaf. -/
@[stacks 02QX "part (1): multiplicity"]
def sheafMultiplicity (F : X.Modules) (x : X) : ℤ :=
  (Module.length (X.presheaf.stalk x) (F.presheaf.stalk x)).toNat

/-- Away from the support of a sheaf of modules its multiplicity vanishes: the stalk is zero, so
its length is zero. -/
theorem sheafMultiplicity_eq_zero_of_notMem_supp (F : X.Modules) {x : X}
    (hx : x ∉ SheafOfModules.supp F) : sheafMultiplicity F x = 0 := by
  have : Subsingleton (F.presheaf.stalk x) :=
    not_nontrivial_iff_subsingleton.mp fun hn ↦
      hx ((SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mpr hn)
  simp [sheafMultiplicity]

end DCAG.Chow
