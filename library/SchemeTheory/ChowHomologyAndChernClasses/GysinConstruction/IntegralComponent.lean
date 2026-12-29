/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GysinConstruction/IntegralComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The fundamental cycle of an integral closed subscheme

A cycle on `X` is presented in chapter 42 of the Stacks Project as a locally finite formal sum
`∑ n_j [W_j]` of *integral* closed subschemes `W_j ⊆ X`, whereas Mathlib's `AlgebraicCycle`
indexes a prime cycle by the generic point of its support. Translating between the two
presentations is the first step of every construction of chapter 42 that is specified by its
values on integral components — the Gysin map of a zero scheme (Stacks 02T8), intersection with
a first Chern class (Stacks 02SO), the sum of a locally finite family of principal divisors
(Stacks 02RW).

The translation is the content of this file. For an integral closed subscheme `W ⊆ X` with
generic point `σ`:

* the support of `W` is the closure of `σ` (`DCAG.Chow.support_eq_closure_genericPointOf`), so
  local finiteness of a family of integral closed subschemes is local finiteness of the family
  of closures of their generic points;
* the fundamental cycle `[W]_k` of Stacks 02QU is the prime cycle `σ` with coefficient one when
  `W` has delta-dimension `k`, and zero elsewhere
  (`DCAG.Chow.cycleAssociatedToClosedSubscheme_integral_apply` and
  `DCAG.Chow.cycleAssociatedToClosedSubscheme_integral_apply_of_ne`).

The multiplicity of the single component is one because the stalk of `W` at `σ` is a field on
which the stalk of `X` at `σ` acts through a surjection, hence a simple module. The
delta-dimension of `W` is computed at `σ` because the residue field of a closed subscheme at a
point agrees with the residue field of the ambient scheme, so the two transcendence degrees
entering `DCAG.Chow.relativeDimension` agree.

## Main results

* `DCAG.Chow.componentMultiplicity_eq_one` — an integral closed subscheme has multiplicity one
  at its generic point.

## References

* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02T8](https://stacks.math.columbia.edu/tag/02T8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### A field is a simple module over any ring surjecting onto it -/

/-- A field is a simple module over any commutative ring mapping onto it: a nonzero submodule
contains some `a ≠ 0`, and every element of the field is a multiple of `a` by a scalar. -/
theorem isSimpleModule_of_surjective_toField {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (hf : Function.Surjective f) :
    letI : Module R K := Module.compHom K f
    IsSimpleModule R K := by
  let _ : Module R K := Module.compHom K f
  refine { eq_bot_or_eq_top := fun N => ?_ }
  rcases eq_or_ne N ⊥ with h | h
  · exact Or.inl h
  refine Or.inr (eq_top_iff.2 fun b _ => ?_)
  obtain ⟨a, haN, ha0⟩ : ∃ a ∈ N, a ≠ 0 := Submodule.ne_bot_iff N |>.1 h
  obtain ⟨r, hr⟩ := hf (b * a⁻¹)
  have hmem : r • a ∈ N := N.smul_mem r haN
  rwa [show r • a = f r * a from rfl, hr, inv_mul_cancel_right₀ ha0] at hmem

/-! ### The multiplicity of the single component of an integral closed subscheme -/

/-- The generic point of an irreducible scheme is one of its generic points. -/
theorem genericPoint_mem_genericPoints (Z : Scheme.{u}) [IrreducibleSpace Z] :
    genericPoint Z ∈ genericPoints Z := by
  rw [genericPoints_eq_singleton]
  exact Set.mem_singleton _

/-- **Stacks 02QU.** An integral closed subscheme has multiplicity one at its generic point: the
stalk there is a field, and the stalk of the ambient scheme acts on it through a surjection, so
it is a simple module and has length one. -/
theorem componentMultiplicity_eq_one {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIntegral Z] (hξ : genericPoint Z ∈ genericPoints Z) :
    componentMultiplicity i ⟨genericPoint Z, hξ⟩ = 1 := by
  let _ : Module (X.presheaf.stalk (i (genericPoint Z))) (Z.presheaf.stalk (genericPoint Z)) :=
    Module.compHom (Z.presheaf.stalk (genericPoint Z)) (i.stalkMap (genericPoint Z)).hom
  have hsimple : IsSimpleModule (X.presheaf.stalk (i (genericPoint Z)))
      (Z.presheaf.stalk (genericPoint Z)) :=
    isSimpleModule_of_surjective_toField (i.stalkMap (genericPoint Z)).hom
      (SurjectiveOnStalks.stalkMap_surjective i _)
  change ((Module.length (X.presheaf.stalk (i (genericPoint Z)))
    (Z.presheaf.stalk (genericPoint Z))).toNat : ℤ) = 1
  rw [Module.length_eq_one_iff.2 hsimple]
  rfl

end DCAG.Chow

end
