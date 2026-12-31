/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/DivisorDegreeSum.lean
StacksFrontier/AlgebraicGeometry/Picard/DivisorDegreeDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of two files in one, on one
formula for the ranks; texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import SchemeTheory.Divisors.EffectiveCartier.Difference
import SchemeTheory.Divisors.EffectiveCartier.RelativeDifference
import SchemeTheory.Divisors.EffectiveCartierComplement
import SchemeTheory.Divisors.IdealSheafSections
import SchemeTheory.Divisors.RegularImmersion.RelativeSum
import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# The degree of sums and differences of divisors on a smooth relative curve

Let $X \to S$ be smooth of relative dimension one and let $D_1$ and $D_2$ be closed subschemes of
$X$, finite locally free over $S$ of degrees $d_1$ and $d_2$. Then $D_1 + D_2$ is finite locally
free of degree $d_1 + d_2$, and if $D_1 \subseteq D_2$, then $D_2 = D_1 + D$ with $D$ finite locally
free of degree $d_2 - d_1$.

A closed subscheme is given by its ideal sheaf, and the sum is given by the product of the ideals.

## Main results

* `AlgebraicGeometry.isFiniteLocallyFreeOfRank_mul`: the sum.
* `AlgebraicGeometry.exists_isFiniteLocallyFreeOfRank_sub_mul_eq_of_le`: the difference.

## References

* [Stacks Project, Tag 0B9E](https://stacks.math.columbia.edu/tag/0B9E)
* [Stacks Project, Tag 0B9F](https://stacks.math.columbia.edu/tag/0B9F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-- Let `X' = X ×_S S'`. The restriction to `X'` of a closed subscheme `D` of `X` is `D ×_S S'`. -/
theorem exists_isPullback_subschemeι_baseChange {X S X' S' : Scheme.{u}} {f : X ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} (sq : IsPullback g' f' f g) (I : X.IdealSheafData) :
    ∃ a : (I.comap g').subscheme ⟶ I.subscheme,
      IsPullback a ((I.comap g').subschemeι ≫ f') (I.subschemeι ≫ f) g :=
  ⟨(I.comapIso g').hom ≫ pullback.snd g' I.subschemeι,
    (IsPullback.of_iso_pullback ⟨by simp⟩ (I.comapIso g') (by simp)
      rfl).flip.paste_vert sq⟩

variable {X S : Scheme.{u}}

/-! ### The sum of two divisors is finite -/

/-- If `p : Y ⟶ Z` is finite and surjective and `Y` is finite over `S`, then a scheme `Z` locally
quasi-finite and locally of finite type over `S` is finite over `S`. -/
private theorem isFinite_of_surjective_of_isFinite_comp {Y Z : Scheme.{u}} (p : Y ⟶ Z) (g : Z ⟶ S)
    [Surjective p] [IsFinite p] [IsFinite (p ≫ g)] [LocallyOfFiniteType g]
    [LocallyQuasiFinite g] : IsFinite g := by
  have : UniversallyClosed g := .of_comp_surjective p g
  let e : Over.mk (p ≫ g) ⟶ Over.mk g := Over.homMk p rfl
  have : Surjective e.left := ‹Surjective p›
  have : UniversallyClosed e.left := inferInstanceAs (UniversallyClosed p)
  have : IsSeparated (Over.mk (p ≫ g)).hom := inferInstanceAs (IsSeparated (p ≫ g))
  have : IsSeparated g := isSeparated_of_surjective_universallyClosed e
  have : IsProper g := (isProper_iff g).2 ⟨inferInstance, inferInstance, inferInstance⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

/-- A product of two ideal sheaves is contained in the first. -/
private theorem mul_le_fst (I J : X.IdealSheafData) : I * J ≤ I := fun U ↦ by
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_left

/-- A product of two ideal sheaves is contained in the second. -/
private theorem mul_le_snd (I J : X.IdealSheafData) : I * J ≤ J := fun U ↦ by
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_right

/-- The sum of two closed subschemes is covered by the two. -/
private theorem surjective_coprod_desc_inclusion (I J : X.IdealSheafData) :
    Surjective (coprod.desc (Scheme.IdealSheafData.inclusion (mul_le_fst I J))
      (Scheme.IdealSheafData.inclusion (mul_le_snd I J))) := by
  refine ⟨fun z ↦ ?_⟩
  have hz : (I * J).subschemeι z ∈ ((I * J).support : Set X) :=
    (I * J).range_subschemeι.le ⟨z, rfl⟩
  rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ← I.range_subschemeι,
    ← J.range_subschemeι] at hz
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := hz
  · refine ⟨(coprod.inl : I.subscheme ⟶ I.subscheme ⨿ J.subscheme) y,
      (I * J).subschemeι.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, coprod.inl_desc,
      Scheme.IdealSheafData.inclusion_subschemeι, hy]
  · refine ⟨(coprod.inr : J.subscheme ⟶ I.subscheme ⨿ J.subscheme) y,
      (I * J).subschemeι.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, coprod.inr_desc,
      Scheme.IdealSheafData.inclusion_subschemeι, hy]

/-- A finite locally free morphism is finite, flat and locally of finite presentation. -/
private theorem isFinite_flat_of_isFiniteLocallyFree (g : X ⟶ S) [IsFiniteLocallyFree g] :
    IsFinite g ∧ Flat g ∧ LocallyOfFinitePresentation g :=
  (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).1 inferInstance

variable (f : X ⟶ S) [SmoothOfRelativeDimension 1 f] (I J : X.IdealSheafData)

/-- The sum of two divisors that are finite locally free over the base is finite locally free. -/
theorem isFiniteLocallyFree_mul [IsFiniteLocallyFree (I.subschemeι ≫ f)]
    [IsFiniteLocallyFree (J.subschemeι ≫ f)] : IsFiniteLocallyFree ((I * J).subschemeι ≫ f) := by
  obtain ⟨_, hflat, _⟩ := (isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat f _).1
    (isRelativeEffectiveCartierDivisor_mul f I J
      (isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f I)
      (isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f J))
  have := (isFinite_flat_of_isFiniteLocallyFree (I.subschemeι ≫ f)).1
  have := (isFinite_flat_of_isFiniteLocallyFree (J.subschemeι ≫ f)).1
  have := surjective_coprod_desc_inclusion I J
  let p := coprod.desc (Scheme.IdealSheafData.inclusion (mul_le_fst I J))
    (Scheme.IdealSheafData.inclusion (mul_le_snd I J))
  have : IsFinite (p ≫ (I * J).subschemeι ≫ f) := by
    rw [coprod.desc_comp, Scheme.IdealSheafData.inclusion_subschemeι_assoc,
      Scheme.IdealSheafData.inclusion_subschemeι_assoc]
    infer_instance
  exact (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
    ⟨isFinite_of_surjective_of_isFinite_comp p _, hflat, inferInstance⟩

/-! ### Ranks -/

/-- The rank of a finite scheme `Z` over a field `k` is the dimension of `Γ(Z, 𝒪_Z)`. -/
private theorem finrank_eq_finrank_globalSections {k : Type u} [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsFinite g] (y : Spec (.of k)) :
    letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    g.finrank y = Module.finrank k Γ(Z, ⊤) := by
  have h := (isFiniteLocallyFreeOfRank_iff_finrank_eq g _).2 rfl
  have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree g _ (h := h)
  obtain ⟨-, _, -⟩ := isFinite_flat_of_isFiniteLocallyFree g
  exact (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g _).1 h y

/-- On a smooth curve over a field the rank of a sum of divisors is the sum of the ranks. -/
private theorem finrank_mul_of_field {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsFiniteLocallyFree (I.subschemeι ≫ f)]
    [IsFiniteLocallyFree (J.subschemeι ≫ f)] (y : Spec (.of k)) :
    ((I * J).subschemeι ≫ f).finrank y =
      (I.subschemeι ≫ f).finrank y + (J.subschemeι ≫ f).finrank y := by
  have := isFiniteLocallyFree_mul f I J
  have := (isFinite_flat_of_isFiniteLocallyFree (I.subschemeι ≫ f)).1
  have := (isFinite_flat_of_isFiniteLocallyFree (J.subschemeι ≫ f)).1
  have := (isFinite_flat_of_isFiniteLocallyFree ((I * J).subschemeι ≫ f)).1
  rw [finrank_eq_finrank_globalSections, finrank_eq_finrank_globalSections,
    finrank_eq_finrank_globalSections]
  exact finrank_globalSections_mul_subscheme f I J
    (isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f I).1
    (isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f J).1

omit [SmoothOfRelativeDimension 1 f] in
/-- The restriction to a fibre of a closed subscheme finite locally free over the base is finite
locally free, of the same rank. -/
private theorem isFiniteLocallyFree_comap_fiberι [IsFiniteLocallyFree (I.subschemeι ≫ f)] (s : S) :
    IsFiniteLocallyFree ((I.comap (f.fiberι s)).subschemeι ≫ f.fiberToSpecResidueField s) ∧
      ∀ y, ((I.comap (f.fiberι s)).subschemeι ≫ f.fiberToSpecResidueField s).finrank y =
        (I.subschemeι ≫ f).finrank s := by
  obtain ⟨_, _, _⟩ := isFinite_flat_of_isFiniteLocallyFree (I.subschemeι ≫ f)
  obtain ⟨a, h⟩ := exists_isPullback_subschemeι_baseChange
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) I
  refine ⟨(isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
    ⟨MorphismProperty.of_isPullback h ‹_›, MorphismProperty.of_isPullback h ‹_›,
      MorphismProperty.of_isPullback h ‹_›⟩, fun y ↦ ?_⟩
  exact (Scheme.Hom.finrank_of_isPullback a _ _ _ h y).trans
    (congrArg _ (Scheme.fromSpecResidueField_apply s y))

/-- On a smooth relative curve the rank of a sum of two divisors that are finite locally free over
the base is the sum of the ranks. -/
theorem finrank_mul_subschemeι_comp [IsFiniteLocallyFree (I.subschemeι ≫ f)]
    [IsFiniteLocallyFree (J.subschemeι ≫ f)] (s : S) :
    ((I * J).subschemeι ≫ f).finrank s =
      (I.subschemeι ≫ f).finrank s + (J.subschemeι ≫ f).finrank s := by
  have := isFiniteLocallyFree_mul f I J
  obtain ⟨_, hI⟩ := isFiniteLocallyFree_comap_fiberι f I s
  obtain ⟨_, hJ⟩ := isFiniteLocallyFree_comap_fiberι f J s
  obtain ⟨-, hIJ⟩ := isFiniteLocallyFree_comap_fiberι f (I * J) s
  let y : Spec (S.residueField s) := IsLocalRing.closedPoint (S.residueField s)
  rw [← hI y, ← hJ y, ← hIJ y, DCAG.IdealSheaf.comap_mul]
  exact finrank_mul_of_field (k := S.residueField s) _ _ (f.fiberToSpecResidueField s) y

/-- **Stacks Project, Tag 0B9E.** Let `X` be smooth of relative dimension one over `S`, and let `I`
and `J` be the ideals of closed subschemes `D₁` and `D₂` of `X`, finite locally free over `S` of
degrees `d₁` and `d₂`. The sum `D₁ + D₂`, with ideal `I * J`, is finite locally free over `S` of
degree `d₁ + d₂`. -/
@[stacks 0B9E]
theorem isFiniteLocallyFreeOfRank_mul (d₁ d₂ : ℕ)
    [h₁ : IsFiniteLocallyFreeOfRank (I.subschemeι ≫ f) d₁]
    [h₂ : IsFiniteLocallyFreeOfRank (J.subschemeι ≫ f) d₂] :
    IsFiniteLocallyFreeOfRank ((I * J).subschemeι ≫ f) (d₁ + d₂) := by
  have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (I.subschemeι ≫ f) d₁
  have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (J.subschemeι ≫ f) d₂
  have := isFiniteLocallyFree_mul f I J
  obtain ⟨_, _, -⟩ := isFinite_flat_of_isFiniteLocallyFree (I.subschemeι ≫ f)
  obtain ⟨_, _, -⟩ := isFinite_flat_of_isFiniteLocallyFree (J.subschemeι ≫ f)
  obtain ⟨_, _, -⟩ := isFinite_flat_of_isFiniteLocallyFree ((I * J).subschemeι ≫ f)
  rw [isFiniteLocallyFreeOfRank_iff_forall_finrank_eq] at h₁ h₂ ⊢
  intro s
  rw [finrank_mul_subschemeι_comp, h₁, h₂]

/-- **Stacks Project, Tag 0B9F.** Let `X` be smooth of relative dimension one over `S`, and let
`D₁` and `D₂` be the ideals of closed subschemes of `X`, finite locally free over `S` of degrees
`d₁` and `d₂`. If the first is contained in the second, that is `D₂ ≤ D₁`, then `D₂ = D₁ * D` for
the ideal `D` of a closed subscheme that is finite locally free over `S` of degree `d₂ - d₁`. -/
@[stacks 0B9F]
theorem exists_isFiniteLocallyFreeOfRank_sub_mul_eq_of_le (D₁ D₂ : X.IdealSheafData) (d₁ d₂ : ℕ)
    [h₁ : IsFiniteLocallyFreeOfRank (D₁.subschemeι ≫ f) d₁]
    [h₂ : IsFiniteLocallyFreeOfRank (D₂.subschemeι ≫ f) d₂] (hle : D₂ ≤ D₁) :
    ∃ D : X.IdealSheafData, D₂ = D₁ * D ∧
      IsFiniteLocallyFreeOfRank (D.subschemeι ≫ f) (d₂ - d₁) := by
  have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (D₁.subschemeι ≫ f) d₁
  have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (D₂.subschemeι ≫ f) d₂
  have hD₁ := isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f D₁
  have hD₂ := isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree f D₂
  obtain ⟨E, hE, rfl⟩ :=
    exists_isEffectiveCartierDivisor_mul_eq_of_le D₁ D₂ hD₁.1 hD₂.1 hle
  obtain ⟨_, _, hlfp⟩ := (isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat f E).1
    (DCAG.Divisors.isRelativeEffectiveCartierDivisor_of_mul_eq f D₁ _ E hD₁ hD₂ hE rfl)
  obtain ⟨_, _, -⟩ := isFinite_flat_of_isFiniteLocallyFree (D₁.subschemeι ≫ f)
  obtain ⟨_, _, -⟩ := isFinite_flat_of_isFiniteLocallyFree ((D₁ * E).subschemeι ≫ f)
  have : IsFinite (E.subschemeι ≫ f) := by
    rw [← Scheme.IdealSheafData.inclusion_subschemeι (mul_le_snd D₁ E), Category.assoc]
    infer_instance
  have : IsFiniteLocallyFree (E.subschemeι ≫ f) :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      ⟨inferInstance, inferInstance, hlfp⟩
  refine ⟨E, rfl, ?_⟩
  rw [isFiniteLocallyFreeOfRank_iff_forall_finrank_eq] at h₁ h₂ ⊢
  intro s
  rw [← h₁ s, ← h₂ s, finrank_mul_subschemeι_comp, Nat.add_sub_cancel_left]

end AlgebraicGeometry

end
