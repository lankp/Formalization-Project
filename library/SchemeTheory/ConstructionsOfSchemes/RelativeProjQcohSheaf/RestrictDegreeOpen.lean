/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RestrictDegreeOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Restrict

/-!
# The degree-`d` open of a graded algebra restricted to an open subscheme

Let `A` be a quasi-coherent graded algebra on a scheme `S` and `U` an open of `S`. The graded ring
of global sections of `A|_U` is the graded ring of sections of `A` over `U`, so the opens
`Proj.degreeOpen` of the two rings are the same scheme. This carries results over an affine base to
the charts of a relative `Proj`.

## Main results

* `AlgebraicGeometry.Proj.gradedRing_eq`: a grading has at most one structure of graded ring.
* `AlgebraicGeometry.Proj.degreeOpen_toScheme_congr`: equal gradings have equal degree-`d` opens.
* `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme`: the
  equality for `A|_U` and `A`.
* `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.restrictDegreeOpenHomEquiv`: the
  bijection between the morphisms into them.

## Implementation notes

The two structures of graded ring differ in the base scheme, and comparing them by unfolding is
expensive. In `degreeOpen_toScheme_congr` they are therefore explicit arguments, shown to be equal
by `gradedRing_eq` after the gradings have been identified. The equalities it needs are separate
lemmas.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Proj

/-- Two structures of graded ring on one grading are equal. -/
theorem gradedRing_eq {σ : Type v} {R : Type u} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] {𝒜 : ℕ → σ} (i j : GradedRing 𝒜) : i = j :=
  congrArg
    (fun dec : DirectSum.Decomposition 𝒜 ↦
      ({ toGradedMonoid := i.toGradedMonoid, toDecomposition := dec } : GradedRing 𝒜))
    (Subsingleton.elim i.toDecomposition j.toDecomposition)

/-- Two graded rings that are equal, with all their structure, have the same degree-`d` open. The
structures of graded ring need no hypothesis, by `AlgebraicGeometry.Proj.gradedRing_eq`. -/
theorem degreeOpen_toScheme_congr {σ₁ σ₂ : Type v} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    (d : ℕ) :
    (@AlgebraicGeometry.Proj.degreeOpen σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d).toScheme
      = (@AlgebraicGeometry.Proj.degreeOpen σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d).toScheme := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := gradedRing_eq i j
  rfl

/-- In a family of graded rings, equal indices give the same degree-`d` open. -/
theorem degreeOpen_toScheme_congr_index {ι : Type*} {σ : ι → Type v} {R : ι → Type u}
    [∀ a, CommRing (R a)] [∀ a, SetLike (σ a) (R a)] [∀ a, AddSubgroupClass (σ a) (R a)]
    (𝒜 : ∀ a, ℕ → σ a) [∀ a, GradedRing (𝒜 a)] {a b : ι} (h : a = b) (d : ℕ) :
    (AlgebraicGeometry.Proj.degreeOpen (𝒜 a) d).toScheme
      = (AlgebraicGeometry.Proj.degreeOpen (𝒜 b) d).toScheme := by
  subst h; rfl

end AlgebraicGeometry.Proj

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

namespace SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### The restricted graded ring -/

/-- The graded ring of global sections of `A|_U` is the graded ring of sections of `A` over the
image of `⊤`. -/
theorem restrict_ι_sectionRing_image (U : S.Opens) :
    (A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)
      = A.sectionRing (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) := rfl

/-- The carriers of the two gradings are the same type of additive subgroups. -/
theorem restrict_ι_addSubgroup_eq (U : S.Opens) :
    (AddSubgroup ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)) : Type u)
      = AddSubgroup (A.sectionRing (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) := rfl

/-- The two `CommRing` structures on the graded ring of sections agree. -/
theorem restrict_ι_commRing_heq (U : S.Opens) :
    HEq (inferInstance : CommRing ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)))
      (inferInstance : CommRing (A.sectionRing (U.ι ''ᵁ (⊤ : U.toScheme.Opens)))) := HEq.rfl

/-- The two `SetLike` structures on the additive subgroups of the graded ring of sections agree. -/
theorem restrict_ι_setLike_heq (U : S.Opens) :
    HEq (inferInstance :
        SetLike (AddSubgroup ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)))
          ((A.restrict U.ι).sectionRing (⊤ : U.toScheme.Opens)))
      (inferInstance :
        SetLike (AddSubgroup (A.sectionRing (U.ι ''ᵁ (⊤ : U.toScheme.Opens))))
          (A.sectionRing (U.ι ''ᵁ (⊤ : U.toScheme.Opens)))) := HEq.rfl

/-- The grading of the global sections of the restriction of `A` to an open `U` is that of the
sections of `A` over the image of `U`, as a heterogeneous equality. -/
theorem restrict_ι_grading_heq (U : S.Opens) :
    HEq ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens))
      (A.grading (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) := HEq.rfl

/-! ### The identification -/

/-- The degree-`d` open of the graded ring of global sections of `A|_U` is that of the graded ring
of sections of `A` over the image of `⊤`. -/
theorem restrict_ι_degreeOpen_toScheme_image (U : S.Opens) (d : ℕ) :
    (AlgebraicGeometry.Proj.degreeOpen
        ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) d).toScheme
      = (AlgebraicGeometry.Proj.degreeOpen
        (A.grading (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) d).toScheme :=
  AlgebraicGeometry.Proj.degreeOpen_toScheme_congr _ _ _ _ (restrict_ι_sectionRing_image A U)
    (restrict_ι_addSubgroup_eq A U) (restrict_ι_commRing_heq A U) (restrict_ι_setLike_heq A U)
    (restrict_ι_grading_heq A U) d

/-- The degree-`d` open of the graded ring of global sections of `A|_U` is that of the graded ring
of sections of `A` over `U`. -/
theorem restrict_ι_degreeOpen_toScheme (U : S.Opens) (d : ℕ) :
    (AlgebraicGeometry.Proj.degreeOpen
        ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) d).toScheme
      = (AlgebraicGeometry.Proj.degreeOpen (A.grading U) d).toScheme :=
  (restrict_ι_degreeOpen_toScheme_image A U d).trans
    (AlgebraicGeometry.Proj.degreeOpen_toScheme_congr_index (fun W : S.Opens ↦ A.grading W)
      U.ι_image_top d)

/-! ### The identification on morphisms -/

/-- The bijection between the morphisms into the degree-`d` open of the global sections of `A|_U`
and those into the degree-`d` open of the sections of `A` over `U`. -/
def restrictDegreeOpenHomEquiv (U : S.Opens) (d : ℕ) (T : Scheme.{u}) :
    (T ⟶ (AlgebraicGeometry.Proj.degreeOpen
        ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) d).toScheme)
      ≃ (T ⟶ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) d).toScheme) :=
  (eqToIso (restrict_ι_degreeOpen_toScheme A U d)).homToEquiv

/-- The bijection of `restrictDegreeOpenHomEquiv` is natural in the test scheme. -/
theorem restrictDegreeOpenHomEquiv_comp (U : S.Opens) (d : ℕ) {T T' : Scheme.{u}} (g : T' ⟶ T)
    (φ : T ⟶ (AlgebraicGeometry.Proj.degreeOpen
      ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) d).toScheme) :
    restrictDegreeOpenHomEquiv A U d T' (g ≫ φ) = g ≫ restrictDegreeOpenHomEquiv A U d T φ :=
  Category.assoc g φ _

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end
