/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjClosedImmersion/Quotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.Basic

/-!
# The quotient of a graded ring by a homogeneous ideal

The quotient of a graded ring `A` by a homogeneous ideal `I` is graded by the images of the
pieces of `A`.  So `Proj (𝒜 ⧸ I)` is a closed subscheme of `Proj 𝒜`.

## Main definitions

* `DCAG.HomogeneousIdeal.quotientGrading`: the grading of `A ⧸ I`.
* `DCAG.HomogeneousIdeal.quotientMk`: the quotient map, as a map of graded rings.

## Main results

* `DCAG.HomogeneousIdeal.instGradedRingQuotientGrading`: `A ⧸ I` is a graded ring.
* `AlgebraicGeometry.Proj.isClosedImmersion_map_quotientMk`: `Proj (𝒜 ⧸ I) ⟶ Proj 𝒜` is a closed
  immersion.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public section

open DirectSum HomogeneousIdeal

namespace DCAG.HomogeneousIdeal

variable {ι σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [DecidableEq ι]
  [AddMonoid ι] {𝒜 : ι → σ} [GradedRing 𝒜] (I : _root_.HomogeneousIdeal 𝒜)

/-- The grading of `A ⧸ I` whose piece of degree `i` is the image of `𝒜 i`. -/
def quotientGrading (i : ι) : AddSubgroup (A ⧸ I.toIdeal) :=
  (AddSubgroup.ofClass (𝒜 i)).map (Ideal.Quotient.mk I.toIdeal).toAddMonoidHom

/-- An element of `A ⧸ I` has degree `i` if and only if it is the class of an element of `𝒜 i`. -/
theorem mem_quotientGrading_iff {i : ι} (x : A ⧸ I.toIdeal) :
    x ∈ quotientGrading I i ↔ ∃ a ∈ 𝒜 i, Ideal.Quotient.mk I.toIdeal a = x :=
  Iff.rfl

/-- The class of an element of `𝒜 i` has degree `i`. -/
theorem mk_mem_quotientGrading {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    Ideal.Quotient.mk I.toIdeal a ∈ quotientGrading I i :=
  ⟨a, ha, rfl⟩

/-- The grading of `A ⧸ I` is multiplicative. -/
instance instGradedMonoidQuotientGrading : SetLike.GradedMonoid (quotientGrading I) where
  one_mem := mk_mem_quotientGrading I SetLike.GradedOne.one_mem
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha, rfl⟩ := (mem_quotientGrading_iff I x).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_quotientGrading_iff I y).mp hy
    have h := mk_mem_quotientGrading I (SetLike.GradedMul.mul_mem ha hb)
    rwa [map_mul] at h

/-- The quotient map from `𝒜 i` to the piece of degree `i` of `A ⧸ I`. -/
def quotientGradingMk (i : ι) : 𝒜 i →+ quotientGrading I i where
  toFun a := ⟨Ideal.Quotient.mk I.toIdeal a, mk_mem_quotientGrading I a.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (Ideal.Quotient.mk I.toIdeal) (a : A) (b : A))

/-- The quotient map in degree `i` is surjective. -/
theorem surjective_quotientGradingMk (i : ι) : Function.Surjective (quotientGradingMk I i) := by
  rintro ⟨b, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The sum of the classes of the components of `z` is the class of their sum. -/
private theorem coe_map_quotientGradingMk (z : ⨁ i, 𝒜 i) :
    DirectSum.coeAddMonoidHom (quotientGrading I) (DirectSum.map (quotientGradingMk I) z) =
      Ideal.Quotient.mk I.toIdeal (DirectSum.coeAddMonoidHom 𝒜 z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n a => simp only [DirectSum.map_of, DirectSum.coeAddMonoidHom_of]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The decomposition of `A ⧸ I` into its homogeneous pieces. -/
noncomputable instance instDecompositionQuotientGrading :
    DirectSum.Decomposition (quotientGrading I) where
  decompose' := QuotientAddGroup.lift I.toIdeal.toAddSubgroup
    ((DirectSum.map (quotientGradingMk I)).comp
      (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom) <| by
        intro a ha
        ext n
        change ((DirectSum.map (quotientGradingMk I) (DirectSum.decompose 𝒜 a)) n :
          A ⧸ I.toIdeal) = 0
        rw [DirectSum.map_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.IsHomogeneous.mem_iff 𝒜 I.2).mp ha n)
  left_inv := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change DirectSum.coeAddMonoidHom (quotientGrading I)
      (DirectSum.map (quotientGradingMk I) (DirectSum.decompose 𝒜 a)) = _
    rw [coe_map_quotientGradingMk]
    exact congrArg (Ideal.Quotient.mk I.toIdeal) ((DirectSum.decompose 𝒜).left_inv a)
  right_inv := by
    intro z
    obtain ⟨w, rfl⟩ := (DirectSum.map_surjective (quotientGradingMk I)).mpr
      (surjective_quotientGradingMk I) z
    rw [coe_map_quotientGradingMk]
    change DirectSum.map (quotientGradingMk I)
      (DirectSum.decompose 𝒜 (DirectSum.coeAddMonoidHom 𝒜 w)) = _
    exact congrArg (DirectSum.map (quotientGradingMk I)) ((DirectSum.decompose 𝒜).right_inv w)

/-- The quotient of a graded ring by a homogeneous ideal is a graded ring. -/
noncomputable instance instGradedRingQuotientGrading : GradedRing (quotientGrading I) where
  __ := instGradedMonoidQuotientGrading I
  __ := instDecompositionQuotientGrading I

/-- The quotient map `A → A ⧸ I`, as a map of graded rings. -/
def quotientMk : 𝒜 →+*ᵍ quotientGrading I where
  __ := Ideal.Quotient.mk I.toIdeal
  map_mem ha := mk_mem_quotientGrading I ha

/-- The graded quotient map is `Ideal.Quotient.mk`. -/
@[simp]
theorem quotientMk_apply (a : A) : quotientMk I a = Ideal.Quotient.mk I.toIdeal a := rfl

/-- The graded quotient map is surjective. -/
theorem surjective_quotientMk : Function.Surjective (quotientMk I) :=
  Ideal.Quotient.mk_surjective

end DCAG.HomogeneousIdeal

namespace AlgebraicGeometry.Proj

open DCAG.HomogeneousIdeal

universe u

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜)

/-- The morphism `Proj (𝒜 ⧸ I) ⟶ Proj 𝒜` is a closed immersion ([Stacks, Tag 01N0], parts (1) and
(2)). -/
@[ega "II 2.9.2" "(i), special case", ega "II 3.6.2" "(i), special case"]
theorem isClosedImmersion_map_quotientMk :
    IsClosedImmersion (Proj.map (quotientMk I)
      (irrelevant_le_map_of_surjective (quotientMk I) (surjective_quotientMk I))) :=
  isClosedImmersion_map_of_surjective _ (surjective_quotientMk I)

end AlgebraicGeometry.Proj
