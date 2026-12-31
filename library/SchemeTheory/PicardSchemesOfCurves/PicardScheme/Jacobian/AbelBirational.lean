/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/AbelBirational.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.SheavesOfModules.PicardGroup.PullbackHom
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.FiniteLocallyFreeOfRank
public import SchemeTheory.Divisors.Modification.InvertibleFiltration
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.AbelMorphism
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.AbelSurjective
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChartFull
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AlgClosedField
import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SymmetricPower
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FieldTranslates
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Representability.TranslatedCharts
import SchemeTheory.Varieties.FibrePower

/-!
# The Abel morphisms to the degree components

Let $X$ be a smooth proper curve of genus $g$ over a field $k$ with a rational point, let $P$ be a
group scheme that represents its rigidified Picard functor, and let $H_d$ represent the Hilbert
functor of degree $d$. The Abel morphism $\gamma_d : H_d \to P$ factors through the component $P^d$
of degree $d$. It is surjective onto $P^d$ for $d \ge g$. If $k$ is separably closed, then
$\gamma_g$ is an open immersion on the nonempty open $W \subseteq H_g$ of the divisors with
invertible direct image, and so $\gamma_g : H_g \to P^g$ is birational.

## Main definitions

* `DCAG.RigidifiedPicard.abelMorphismDegree`: the Abel morphism $\gamma_d : H_d \to P^d$.

## Main results

* `DCAG.RigidifiedPicard.surjective_abelMorphismDegree`: $\gamma_d$ is surjective for $d \ge g$.
* `DCAG.RigidifiedPicard.irreducibleSpace_hilbert`: $H_d$ is irreducible.
* `DCAG.RigidifiedPicard.isBirational_abelMorphismDegree`: $\gamma_g$ is birational.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f]
  [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (P : Grp (Over (Spec (.of k))))
  (e : yonedaGrp.obj P ≅ functor f σ hσ)

section Degree

variable {d : ℕ} {H : Over (Spec (.of k))}
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H d)

/-- The Abel morphism $\gamma_d$ maps into the component $P^d$. -/
theorem range_abelMorphismFull_subset_degreeLocus :
    Set.range (abelMorphismFull f σ hσ hH P e).left ⊆
      (degreeLocus f hdim σ hσ P e d : Set P.X.left) := by
  rw [range_subset_degreeLocus_iff]
  intro t
  have h := homElt_comp_abelMorphismFull f σ hσ hH P e (𝟙 H)
  rw [Category.id_comp] at h
  rw [h, classOfElt_abelElementFull, relativeInvertibleDegreeHomAt_normalize f σ hσ hdim,
    relativeInvertibleDegreeHomAt_abelClass f hdim]

/-- The Abel morphism $\gamma_d$ as a morphism to the component $P^d$. -/
def abelMorphismDegree : H.left ⟶ (degreeLocus f hdim σ hσ P e d).toScheme :=
  IsOpenImmersion.lift (degreeLocus f hdim σ hσ P e d).ι (abelMorphismFull f σ hσ hH P e).left
    ((range_abelMorphismFull_subset_degreeLocus f hdim σ hσ P e hH).trans
      (Scheme.Opens.range_ι _).ge)

/-- The composite of $\gamma_d : H_d \to P^d$ with the inclusion of $P^d$ into $P$ is the Abel
morphism to $P$. -/
@[reassoc (attr := simp)]
theorem abelMorphismDegree_ι :
    abelMorphismDegree f hdim σ hσ P e hH ≫ (degreeLocus f hdim σ hσ P e d).ι =
      (abelMorphismFull f σ hσ hH P e).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- For $d \ge g$ the Abel morphism $\gamma_d : H_d \to P^d$ is surjective. -/
theorem surjective_abelMorphismDegree [GeometricallyIrreducible f] (hd : genus f ≤ d) :
    Surjective (abelMorphismDegree f hdim σ hσ P e hH) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨h, hh⟩ := degreeLocus_subset_range_abelMorphismFull f hdim σ hσ P e hH hd p.2
  refine ⟨h, (degreeLocus f hdim σ hσ P e d).ι.isOpenEmbedding.injective ?_⟩
  have hι := abelMorphismDegree_ι f hdim σ hσ P e hH
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    ((congrArg (fun φ : H.left ⟶ P.X.left ↦ φ h) hι).trans hh)

end Degree

variable (H : ℕ → Over (Spec (.of k)))
  (hH : ∀ d, DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) (H d) d)

omit [Smooth f] in
include hH in
/-- The scheme that represents the Hilbert functor of degree $d$ of a smooth proper geometrically
irreducible curve is irreducible: the power $X^d$ maps onto it. -/
theorem irreducibleSpace_hilbert [GeometricallyIrreducible f] (d : ℕ) :
    IrreducibleSpace (H d).left := by
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  have : GeometricallyIrreducible (Over.mk f).hom := ‹_›
  have : UniversallyOpen (Over.mk f).hom := inferInstanceAs (UniversallyOpen f)
  have := DCAG.Scheme.irreducibleSpace_fibrePower (Over.mk f) d
  have hs := DCAG.Morphisms.surjective_of_isFiniteLocallyFreeOfRank
    (DCAG.Hilbert.symmetricPowerMap hH d).left d.factorial d.factorial_ne_zero
  exact hs.surj.irreducibleSpace (DCAG.Hilbert.symmetricPowerMap hH d).left.continuous

variable [GeometricallyIrreducible f] [IsSepClosed k]

/-- If $k$ is separably closed, then there is a nonempty open $W \subseteq H_g$ on which the Abel
morphism $\gamma_g$ is an open immersion. -/
theorem exists_nonempty_isOpenImmersion_abelMorphismFull :
    ∃ W : (H (genus f)).left.Opens, Nonempty W ∧
      IsOpenImmersion (W.ι ≫ (abelMorphismFull f σ hσ (hH (genus f)) P e).left) := by
  obtain ⟨W, R, hR⟩ := exists_representableBy_cohomologySubfunctor f σ hσ 0 (hH (genus f))
  obtain ⟨j, hjo, hj⟩ := exists_isOpenImmersion_chart P e _ _ (Functor.representableByEquiv R)
    (isOpenSubfunctor_cohomologySubfunctor f σ hσ 0).isOpenImmersion_presheaf_ι
  have hjγ : j = DCAG.Hilbert.Over.restrictι _ W ≫ abelMorphismFull f σ hσ (hH (genus f)) P e := by
    have h : homElt f σ hσ P e (𝟙 _ ≫ j) = (R.homEquiv (𝟙 _)).1 :=
      congrArg (fun φ ↦ φ.app (op _) (𝟙 (DCAG.Hilbert.Over.restrict _ W))) hj
    refine homElt_injective f σ hσ P e (ext_functor f σ hσ ?_)
    rw [Category.id_comp] at h
    rw [h, hR, homElt_comp_abelMorphismFull, abelElementFull, classOfElt_mkElt, Category.id_comp]
  refine ⟨W, ?_, by rw [hjγ] at hjo; exact hjo⟩
  obtain ⟨-, a, -⟩ := exists_translate_mem_range P e _ _ (Functor.representableByEquiv R) j hj
    (exists_translate_mem_cohomologySubfunctor f σ hσ)
    ((eltHom f σ hσ P e 1 : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X).left (IsLocalRing.closedPoint k))
  exact ⟨a⟩

/-- If $k$ is separably closed, then the Abel morphism $\gamma_g : H_g \to P^g$ is birational. -/
theorem isBirational_abelMorphismDegree :
    IsBirational (abelMorphismDegree f hdim σ hσ P e (hH (genus f))) := by
  obtain ⟨W, hW, hWo⟩ := exists_nonempty_isOpenImmersion_abelMorphismFull f σ hσ P e H hH
  set γ := abelMorphismDegree f hdim σ hσ P e (hH (genus f)) with hγ
  have := irreducibleSpace_hilbert f H hH (genus f)
  have hsurj := surjective_abelMorphismDegree f hdim σ hσ P e (hH (genus f)) le_rfl
  have : IrreducibleSpace (degreeLocus f hdim σ hσ P e (genus f)).toScheme :=
    hsurj.surj.irreducibleSpace γ.continuous
  have : IsOpenImmersion ((W.ι ≫ γ) ≫ (degreeLocus f hdim σ hσ P e (genus f)).ι) := by
    rwa [Category.assoc, hγ, abelMorphismDegree_ι]
  have : IsOpenImmersion (W.ι ≫ γ) :=
    IsOpenImmersion.of_comp _ (degreeLocus f hdim σ hσ P e (genus f)).ι
  have : IrreducibleSpace W.toScheme := W.ι.isOpenEmbedding.irreducibleSpace
  have : IsDominant W.ι := ⟨W.ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (W.ι ≫ γ) :=
    ⟨(W.ι ≫ γ).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact DCAG.Divisors.isBirational_of_isOpenImmersion_factorization W.ι (W.ι ≫ γ) γ rfl

end DCAG.RigidifiedPicard

end
