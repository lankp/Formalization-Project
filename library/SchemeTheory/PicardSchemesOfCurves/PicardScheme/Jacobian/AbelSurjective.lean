/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/AbelSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.PicardSchemesOfCurves.Degree.LocallyConstant
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.AbelMorphism
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FieldTranslates
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardRepresentable
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardSchemeStructure
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.ProjectiveJacobian
public import SchemeTheory.Varieties.PicardScheme.Jacobian.PicardZeroAbelianVariety
import Preliminaries.CohomologyOfSheaves.PicardScheme.Jacobian.RiemannRochEffective
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.PicardSpecField
import SchemeTheory.Varieties.PicardScheme.Jacobian.RepresentedPicardZero

/-!
# The Abel morphism of a curve in degrees at least the genus

Let $X$ be a smooth proper geometrically irreducible curve of genus $g$ over a field $k$ with a
rational point, let $P$ be a group scheme that represents its rigidified Picard functor, and let
$\gamma_d : H \to P$ be the Abel morphism from the scheme $H$ that represents the Hilbert functor of
degree $d$. For $d \ge g$ every class of degree $d$ over a field is the class of an effective
divisor by the theorem of Riemann and Roch, so the image of $\gamma_d$ contains the component
$P^d$.

## Main results

* `DCAG.RigidifiedPicard.exists_comp_abelMorphismFull_eq`: the points over a field.
* `DCAG.RigidifiedPicard.degreeLocus_subset_range_abelMorphismFull`: the image contains $P^d$.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f]
  [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (P : Grp (Over (Spec (.of k))))
  (e : yonedaGrp.obj P ≅ functor f σ hσ) {d : ℕ} {H : Over (Spec (.of k))}
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H d)

omit [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f] in
/-- The base change of a curve to a field has the genus of the curve. -/
theorem genus_bc_spec {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of k)) :
    genus (bcProj f (Over.mk g)) = genus f := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  exact genus_eq_of_isPullback k K φ.hom (pullback.fst f _) (pullback.snd f _) f
    (IsPullback.of_hasPullback f _)

/-- Let $d \ge g$. A morphism from the spectrum of a field to $P$ whose class has degree $d$ factors
through the Abel morphism $\gamma_d$. -/
theorem exists_comp_abelMorphismFull_eq (hd : genus f ≤ d) {K : Type u} [Field K]
    {g : Spec (.of K) ⟶ Spec (.of k)} (b : Over.mk g ⟶ P.X)
    (hb : Set.range b.left ⊆ (degreeLocus f hdim σ hσ P e d : Set P.X.left)) :
    ∃ m : Over.mk g ⟶ H, m ≫ abelMorphismFull f σ hσ hH P e = b := by
  have := isIntegral_baseChange_field f g
  have := isIso_globalSections_baseChange_field f g
  have hdimK := topologicalKrullDim_bc_spec_le f g
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hc : invertibleCurveDegreeHom K (bcProj f (Over.mk g)) hdimK
      (classOfElt f σ hσ (homElt f σ hσ P e b)) = d :=
    (relativeInvertibleDegreeHomAt_eq_invertibleCurveDegreeHom (bcProj f (Over.mk g))
      (topologicalKrullDim_fiber_bcProj_le f hdim (Over.mk g)) hdimK t _).symm.trans
      ((range_subset_degreeLocus_iff f hdim σ hσ P e b d).1 hb t)
  obtain ⟨D, hD, d', hrank, hd', hclass⟩ :=
    exists_isEffectiveCartierDivisor_picardClass_eq K (bcProj f (Over.mk g)) hdimK
      (classOfElt f σ hσ (homElt f σ hσ P e b)) (by rw [hc, genus_bc_spec]; exact_mod_cast hd)
  obtain rfl : d' = d := by exact_mod_cast hd'.trans hc
  refine ⟨hH.family.symm ⟨D, hrank⟩, homElt_injective f σ hσ P e (ext_functor f σ hσ ?_)⟩
  rw [homElt_comp_abelMorphismFull, classOfElt_abelElementFull, Equiv.apply_symm_apply]
  exact (normalize_eq_self f σ hσ _ _ (DCAG.Picard.eq_zero_of_isField K _)).trans hclass

/-- For $d \ge g$ the image of the Abel morphism $\gamma_d$ contains the component $P^d$. -/
theorem degreeLocus_subset_range_abelMorphismFull (hd : genus f ≤ d) :
    (degreeLocus f hdim σ hσ P e d : Set P.X.left) ⊆
      Set.range (abelMorphismFull f σ hσ hH P e).left := by
  intro y hy
  obtain ⟨K, _, _, b, t, rfl⟩ := exists_fieldExtensionPoint_hom P.X y
  have : Subsingleton (fieldExtensionPoint k K).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨m, rfl⟩ := exists_comp_abelMorphismFull_eq f hdim σ hσ P e hH hd b
    (Set.range_subset_iff.2 fun s ↦ Subsingleton.elim t s ▸ hy)
  exact ⟨m.left t, rfl⟩

end DCAG.RigidifiedPicard

end
