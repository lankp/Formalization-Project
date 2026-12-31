/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Vocabulary/PrincipalCycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The principal divisor of a rational function

Let `X` be a locally Noetherian integral scheme and let `f` be a rational function on `X`. For a
prime divisor `Z ⊆ X`, that is, a point `ξ` of `X` with `Order.coheight ξ = 1`, the order of
vanishing `ord_Z(f)` is the order of `f` in the local ring `𝒪_{X,ξ}`. The principal divisor of `f`
is the sum `div(f) = ∑_Z ord_Z(f) [Z]`, here a locally finitely supported function on the points of
`X`.

The prime divisors at whose generic point `f` does not lie in the local ring, and those along which
`f` has nonzero order, form locally finite families in `X` ([Stacks, Tag 02RL]).

## Main definitions

* `DCAG.Chow.principalCycle`

## Main results

* `DCAG.Chow.finite_notMem_coheight_eq_one`: on a Noetherian irreducible scheme only finitely many
  points of codimension one lie outside a given nonempty open subscheme `U`
* `DCAG.Chow.locallyFiniteSupport_ord`
* `DCAG.Chow.principalCycle_apply`: the coefficient of the principal divisor of `f` at a point is
  the order of vanishing of `f` there

## References

* [Stacks Project, Tag 02RL](https://stacks.math.columbia.edu/tag/02RL)
* [Stacks Project, Tag 0BE3](https://stacks.math.columbia.edu/tag/0BE3)
* [Stacks Project, Tag 02RP](https://stacks.math.columbia.edu/tag/02RP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Codimension-one points outside an open set -/

/-- A point of codimension one of an irreducible scheme has no proper generization besides the
generic point. -/
private theorem eq_of_specializes_of_coheight_eq_one {X : Scheme.{u}} [IrreducibleSpace X]
    {z τ : X} (hz : coheight z = 1) (h : τ ⤳ z) (hτ : τ ≠ genericPoint X) : z = τ := by
  have hlt {a b : X} (hab : a ≤ b) (hne : a ≠ b) : a < b :=
    lt_iff_le_not_ge.mpr ⟨hab, fun h ↦ hne (Specializes.antisymm h hab).eq⟩
  by_contra hne
  have h₁ := coheight_add_one_le (hlt h hne)
  have h₂ := coheight_add_one_le (hlt (genericPoint_specializes τ) hτ)
  exact absurd ((add_le_add (le_add_self.trans h₂) le_rfl).trans (h₁.trans hz.le) :
    (1 : ℕ∞) + 1 ≤ 1) (by decide)

/-- On a Noetherian irreducible scheme only finitely many points of codimension one lie outside a
given nonempty open subscheme `U`. -/
theorem finite_notMem_coheight_eq_one {X : Scheme.{u}} [IrreducibleSpace X] [NoetherianSpace X]
    (U : X.Opens) [Nonempty U] :
    {z : X | z ∉ U ∧ coheight z = 1}.Finite := by
  obtain ⟨𝒮, hfin, hclosed, hirr, hcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := X) (s := (U : Set X)ᶜ)
      U.isOpen.isClosed_compl
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  refine (hfin.biUnion (t := fun t ↦ {z : X | IsGenericPoint z t}) fun t _ ↦
    Set.Subsingleton.finite fun a ha b hb ↦ ha.eq hb).subset fun z ⟨hzU, hzc⟩ ↦ ?_
  obtain ⟨t, ht, hzt⟩ := hcover.le hzU
  have hτ := (hirr t ht).isGenericPoint_genericPoint (hclosed t ht)
  refine Set.mem_biUnion ht (?_ : IsGenericPoint z t)
  rwa [eq_of_specializes_of_coheight_eq_one hzc (hτ.specializes hzt) fun h ↦
    hcover.ge (Set.mem_sUnion_of_mem hτ.mem ht) (h ▸ hη)]

/-! ### Local finiteness of the prime divisors of a rational function -/

/-- Around every point `x` of a locally Noetherian integral scheme there is a neighbourhood `V`
containing only finitely many codimension-one points outside a given nonempty open set `U`. -/
private theorem exists_mem_nhds_finite_notMem_coheight_eq_one (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (x : X) (U : X.Opens) [Nonempty U] :
    ∃ V ∈ nhds x, {z : X | z ∈ V ∧ z ∉ U ∧ coheight z = 1}.Finite := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨(V : Set X), V.isOpen.mem_nhds hxV, ?_⟩
  -- transfer the counting problem to the Noetherian open subscheme `V`
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : NoetherianSpace V.toScheme := noetherianSpace_of_isAffineOpen V hV
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have : Nonempty (V.ι ⁻¹ᵁ U) := ⟨⟨⟨genericPoint X, hηV⟩, hηU⟩⟩
  refine ((finite_notMem_coheight_eq_one (X := V.toScheme) (V.ι ⁻¹ᵁ U)).image
    (fun w ↦ (V.ι.base w : X))).subset ?_
  rintro z ⟨hzV, hzU, hzc⟩
  obtain ⟨w, hw⟩ : ∃ w : ↥V.toScheme, V.ι.base w = z := ⟨⟨z, hzV⟩, rfl⟩
  have hco : coheight (V.ι.base w) = coheight w := coheight_eq_of_isOpenImmersion V.ι
  subst hw
  exact ⟨w, ⟨hzU, hco ▸ hzc⟩, rfl⟩

/-- On a locally Noetherian integral scheme the prime divisors along which a rational function `f`
has nonzero order form a locally finite collection: the support of `z ↦ ord_z(f)` meets a
neighbourhood of every point in a finite set ([Stacks, Tag 02RL]). -/
@[stacks 02RL "the prime divisors with ord_Z(f) ≠ 0"]
theorem locallyFiniteSupport_ord (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (f : X.functionField) : LocallyFiniteSupport (X.ord f) := by
  intro x
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨Set.univ, Filter.univ_mem, by simp⟩
  -- `f` is a unit section on a nonempty affine open `U`, so its order vanishes on `U`.
  obtain ⟨U, hU, f', hUne, hgerm, hunit⟩ := exists_isUnit_germ_eq X f hf
  have hordU : ∀ z : X, z ∈ U → X.ord f z = 0 := fun z hz ↦ by
    rw [← hgerm]; exact X.ord_of_isUnit hunit hz
  obtain ⟨V, hV, hfin⟩ := exists_mem_nhds_finite_notMem_coheight_eq_one X x U
  refine ⟨V, hV, hfin.subset ?_⟩
  rintro z ⟨hzV, hz⟩
  exact ⟨hzV, fun h ↦ hz (hordU z h), by
    by_contra hne
    exact hz (X.ord_eq_zero_of_coheight_neq_one hne f)⟩

/-! ### The principal divisor -/

/-- The principal divisor `div(f) = ∑_Z ord_Z(f) [Z]` of a rational function on a locally Noetherian
integral scheme, as an algebraic cycle: the integral closed subscheme `closure {z}` has the
coefficient `ord_z(f)` ([Stacks, Tag 0BE3]). -/
@[stacks 0BE3, ega "IV 21.6.7" "partial"]
def principalCycle (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (f : X.functionField) : AlgebraicCycle X ℤ where
  toFun := X.ord f
  supportWithinDomain' := by simp
  supportLocallyFiniteWithinDomain' z _ := locallyFiniteSupport_ord X f z

/-- The coefficient of the principal divisor of `f` at a point is the order of vanishing of `f`
there. -/
@[simp]
theorem principalCycle_apply (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (f : X.functionField) (z : X) : principalCycle X f z = X.ord f z :=
  rfl

end DCAG.Chow
