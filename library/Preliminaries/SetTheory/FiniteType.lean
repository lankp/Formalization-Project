/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SetTheory.OpenCover
import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# The size of a scheme of finite type

## Main results

* `Cardinal.mk_le_of_algebra_finiteType`: a bound for the cardinality of an algebra of finite type.
* `AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType`: a quasi-compact scheme locally of
  finite type over `S` is not larger than `S`.

## References

* [Stacks Project, Tag 04T7](https://stacks.math.columbia.edu/tag/04T7)
-/

@[expose] public section

open CategoryTheory Cardinal Opposite TopologicalSpace

universe u

namespace Cardinal

/-- An `R`-algebra of finite type has cardinality at most `max ℵ₀ #R`. -/
lemma mk_le_of_algebra_finiteType (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] : #A ≤ max ℵ₀ #R := by
  obtain ⟨s, f, hf⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial (R := R) (S := A)).mp inferInstance
  calc #A ≤ #(MvPolynomial s R) := mk_le_of_surjective hf
    _ ≤ #R ⊔ #(s : Type u) ⊔ ℵ₀ := MvPolynomial.cardinalMk_le_max
    _ ≤ max ℵ₀ #R := sup_le (sup_le (le_max_right _ _)
        (mk_le_aleph0.trans (le_max_left _ _))) (le_max_left _ _)

end Cardinal

namespace AlgebraicGeometry

/-- Let `f : X ⟶ S` be a morphism with `X` quasi-compact. Then `X` is covered by finitely many
affine opens that `f` maps into affine opens of `S`. -/
theorem Scheme.Hom.exists_finite_affineCover {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace X] :
    ∃ (I : Type u) (_ : Finite I) (U : I → X.affineOpens) (V : I → S.affineOpens),
      ⨆ i, (U i).1 = ⊤ ∧ ∀ i, (U i).1 ≤ f ⁻¹ᵁ (V i).1 := by
  have h (x : X) : ∃ (U : X.affineOpens) (V : S.affineOpens), x ∈ U.1 ∧ U.1 ≤ f ⁻¹ᵁ V.1 := by
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := S) (x := f x) (U := ⊤) trivial
    obtain ⟨U, hU, hxU, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := f ⁻¹ᵁ V) hxV
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxU, hUV⟩
  choose U V hx hUV using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ ((U x).1 : Set X))
    (fun x ↦ (U x).1.isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨t, inferInstance, fun x ↦ U x, fun x ↦ V x, eq_top_iff.2 fun x _ ↦ ?_, fun x ↦ hUV x⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩

/-- Let `f : X ⟶ S` be locally of finite type and `X` quasi-compact. Then `size X ≤ size S`. -/
@[stacks 04T7]
theorem Scheme.size_le_of_locallyOfFiniteType {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [CompactSpace X] :
    Scheme.size X ≤ Scheme.size S := by
  obtain ⟨I, _, U, V, hU, hUV⟩ := f.exists_finite_affineCover
  refine Scheme.size_le_of_affineCover U hU S.aleph0_le_size
    ((lt_aleph0_of_finite I).le.trans S.aleph0_le_size) fun i ↦ ?_
  let := (f.appLE (V i).1 (U i).1 (hUV i)).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, (V i).1) Γ(X, (U i).1) :=
    f.finiteType_appLE (V i).2 (U i).2 (hUV i)
  exact (mk_le_of_algebra_finiteType Γ(S, (V i).1) Γ(X, (U i).1)).trans
    (max_le S.aleph0_le_size (S.mk_sections_le_size (V i)))

end AlgebraicGeometry
