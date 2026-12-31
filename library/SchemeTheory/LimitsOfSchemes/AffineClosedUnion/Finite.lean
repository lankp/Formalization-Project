/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Global
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.LiftInvertible.ClosedCover
public import SchemeTheory.Varieties.LiftInvertible.Surjective

/-!
# A reduced scheme covered by finitely many affine closed subschemes is affine

This is the case of a reduced scheme of [Stacks, Tag 09NL], on finite unions of affine closed
subschemes.

## Main results

* `DCAG.AffineClosedUnion.isAffine_of_isClosedImmersion_iUnion`: a reduced scheme covered by
  finitely many affine closed subschemes is affine.

## References

* [Stacks Project, Tag 09NL](https://stacks.math.columbia.edu/tag/09NL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace DCAG.AffineClosedUnion

variable {X : Scheme.{u}}

section Range

/-- A point of the closed subscheme cut out by `I` lies in the image of the closed subscheme cut out
by a larger `J` exactly when it lies in the support of `J`. -/
theorem mem_range_inclusion {I J : X.IdealSheafData} (h : I ≤ J) (x : I.subscheme) :
    x ∈ Set.range (inclusion h).base ↔ I.subschemeι x ∈ J.support := by
  have e : ∀ y : J.subscheme, I.subschemeι ((inclusion h).base y) = J.subschemeι y := fun y ↦ by
    rw [← Scheme.Hom.comp_apply, inclusion_subschemeι]
  constructor
  · rintro ⟨y, rfl⟩
    rw [e y]
    exact (range_subschemeι J).le ⟨y, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ := (range_subschemeι J).ge hx
    exact ⟨y, I.subschemeι.isClosedEmbedding.injective ((e y).trans hy)⟩

/-- The closed subschemes cut out by `A` and by `B` cover the one cut out by `A ⊓ B`. -/
theorem range_inclusion_union (A B : X.IdealSheafData) :
    Set.range (inclusion (inf_le_left : A ⊓ B ≤ A)).base ∪
      Set.range (inclusion (inf_le_right : A ⊓ B ≤ B)).base = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : (A ⊓ B).subschemeι x ∈ (A ⊓ B).support :=
    (range_subschemeι (A ⊓ B)).le ⟨x, rfl⟩
  rw [DCAG.IdealSheafData.support_inf] at hx
  rcases hx with h | h
  · exact Or.inl ((mem_range_inclusion inf_le_left x).mpr h)
  · exact Or.inr ((mem_range_inclusion inf_le_right x).mpr h)

end Range

section Radical

/-- The radical of an ideal sheaf is its own radical. -/
theorem radical_radical (I : X.IdealSheafData) : I.radical.radical = I.radical := by
  ext U : 2
  rw [radical_ideal, radical_ideal, Ideal.radical_idem]

/-- An ideal sheaf equal to its own radical is componentwise radical. -/
theorem isRadical_ideal_of_radical_eq {J : X.IdealSheafData} (hJ : J.radical = J)
    (U : X.affineOpens) : (J.ideal U).IsRadical := by
  rw [← Ideal.radical_eq_iff, ← radical_ideal, hJ]

/-- The closed subscheme cut out by an ideal sheaf equal to its own radical is reduced. -/
theorem isReduced_subscheme_of_radical_eq {J : X.IdealSheafData} (hJ : J.radical = J) :
    IsReduced J.subscheme :=
  isReduced_subscheme J (isRadical_ideal_of_radical_eq hJ)

/-- A finite intersection of radical ideal sheaves is radical. -/
theorem radical_finsetInf {ι : Type*} (I : ι → X.IdealSheafData)
    (hrad : ∀ i, (I i).radical = I i) (s : Finset ι) : (s.inf I).radical = s.inf I := by
  refine Finset.inf_induction (p := fun J : X.IdealSheafData ↦ J.radical = J) radical_top
    (fun a ha b hb ↦ ?_) fun i _ ↦ hrad i
  rw [radical_inf, ha, hb]

/-- The support of a finite intersection of ideal sheaves is the union of the supports. -/
theorem support_finsetInf {ι : Type*} (I : ι → X.IdealSheafData) (s : Finset ι) :
    (s.inf I).support = s.sup fun i ↦ (I i).support := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.inf_empty, Finset.sup_empty, support_top]
  | insert a s _ ih =>
      rw [Finset.inf_insert, Finset.sup_insert, DCAG.IdealSheafData.support_inf, ih]

end Radical

section Induction

/-- The scheme-theoretic union of two affine closed subschemes is affine if it is reduced. -/
theorem isAffine_subscheme_inf (A B : X.IdealSheafData) [IsReduced (A ⊓ B).subscheme]
    [IsAffine A.subscheme] [IsAffine B.subscheme] : IsAffine (A ⊓ B).subscheme :=
  isAffine_of_isClosedImmersion_union (inclusion (inf_le_left : A ⊓ B ≤ A))
    (inclusion (inf_le_right : A ⊓ B ≤ B)) (range_inclusion_union A B)

/-- If finitely many radical ideal sheaves cut out affine closed subschemes, so does their
intersection. -/
theorem isAffine_subscheme_finsetInf {ι : Type*} (I : ι → X.IdealSheafData)
    (hrad : ∀ i, (I i).radical = I i) (haff : ∀ i, IsAffine (I i).subscheme) (s : Finset ι) :
    IsAffine (s.inf I).subscheme := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.inf_empty]; infer_instance
  | insert a s _ ih =>
      rw [Finset.inf_insert]
      have hred : IsReduced (I a ⊓ s.inf I).subscheme :=
        isReduced_subscheme_of_radical_eq
          (by rw [radical_inf, hrad a, radical_finsetInf I hrad s])
      have := haff a
      exact isAffine_subscheme_inf (I a) (s.inf I)

end Induction

section Main

/-- A reduced scheme whose points are covered by finitely many affine closed subschemes is affine
([Stacks, Tag 09NL], the reduced case). -/
theorem isAffine_of_isClosedImmersion_iUnion [IsReduced X] {ι : Type*} [Finite ι]
    {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)] [∀ i, IsAffine (Z i)]
    (hcov : ⋃ i, Set.range (f i).base = Set.univ) : IsAffine X := by
  classical
  cases nonempty_fintype ι
  have hrad : ∀ i, ((f i).ker.radical).radical = (f i).ker.radical := fun i ↦ radical_radical _
  have haff : ∀ i, IsAffine ((f i).ker.radical).subscheme := fun i ↦ by
    have := isAffine_ker_subscheme (f i)
    exact isAffine_of_isAffineHom (inclusion (le_radical (f i).ker))
  have hsupp : (Finset.univ.inf fun i ↦ (f i).ker.radical).support = ⊤ := by
    rw [support_finsetInf, eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    refine Finset.le_sup (f := fun i ↦ ((f i).ker.radical).support) (Finset.mem_univ i) ?_
    rw [support_radical]
    exact (support_ker_eq_range (f i)).ge hi
  have hA := isAffine_subscheme_finsetInf (fun i ↦ (f i).ker.radical) hrad haff Finset.univ
  rw [Scheme.IdealSheafData.support_eq_top_iff.mp hsupp] at hA
  exact (IsAffine.iff_of_isIso (Scheme.IdealSheafData.subschemeι (⊥ : X.IdealSheafData))).mp hA

end Main

end DCAG.AffineClosedUnion
