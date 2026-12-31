/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalenceDefs.lean
StacksFrontier/AlgebraicGeometry/Chow/GysinConstruction/IntegralComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The multiplicity of a component of a closed subscheme

## Main definitions

* `DCAG.Chow.componentMultiplicity`: the multiplicity of an irreducible component of a closed
  subscheme, computed at its generic point as the length of the stalk of the subscheme over the
  stalk of the ambient scheme.

## Main results

* `DCAG.Chow.componentMultiplicity_eq_one`: an integral closed subscheme has multiplicity one at its
  generic point: the stalk there is a field, and the stalk of the ambient scheme acts on it through
  a surjection.

## References

* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DCAG.Chow

/-- The multiplicity of an irreducible component of a closed subscheme, computed at its generic
point as the length of the stalk of the subscheme over the stalk of the ambient scheme. -/
@[stacks 02QU "part (1): multiplicity"]
def componentMultiplicity {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (ξ : genericPoints Z) : ℤ :=
  letI : Module (X.presheaf.stalk (i ξ.1)) (Z.presheaf.stalk ξ.1) :=
    Module.compHom (Z.presheaf.stalk ξ.1) (i.stalkMap ξ.1).hom
  (Module.length (X.presheaf.stalk (i ξ.1)) (Z.presheaf.stalk ξ.1)).toNat

/-- A field is a simple module over any commutative ring mapping onto it: a nonzero submodule
contains some `a ≠ 0`, and every element of the field is a multiple of `a` by a scalar. -/
theorem isSimpleModule_of_surjective_toField {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (hf : Function.Surjective f) :
    letI : Module R K := Module.compHom K f
    IsSimpleModule R K := by
  let _ : Module R K := Module.compHom K f
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }
  rcases eq_or_ne N ⊥ with h | h
  · exact Or.inl h
  refine Or.inr (eq_top_iff.2 fun b _ ↦ ?_)
  obtain ⟨a, haN, ha0⟩ : ∃ a ∈ N, a ≠ 0 := Submodule.ne_bot_iff N |>.1 h
  obtain ⟨r, hr⟩ := hf (b * a⁻¹)
  have hmem : r • a ∈ N := N.smul_mem r haN
  rwa [show r • a = f r * a from rfl, hr, inv_mul_cancel_right₀ ha0] at hmem

/-- The generic point of an irreducible scheme is one of its generic points. -/
theorem genericPoint_mem_genericPoints (Z : Scheme.{u}) [IrreducibleSpace Z] :
    genericPoint Z ∈ genericPoints Z := by
  rw [genericPoints_eq_singleton]
  exact Set.mem_singleton _

/-- An integral closed subscheme has multiplicity one at its generic point: the stalk there is a
field, and the stalk of the ambient scheme acts on it through a surjection. -/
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
  simp

end DCAG.Chow
