/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardSchemeComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardSchemeDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Representability.TranslatedCharts

/-!
# Translation between the degree components of a Picard scheme

Let $P$ be a group scheme over a field $k$ that represents the rigidified Picard functor of a
relative curve $X \to \operatorname{Spec} k$ with a rational point. The class of $r \cdot a$ is the
sum of the classes of $r$ and $a$. Hence translation by a rational point $r$ whose class has degree
$d'$ is an isomorphism from the component $P^d$ to the component $P^{d + d'}$.

## Main results

* `DCAG.RigidifiedPicard.nonempty_degreeLocus_iso`: $P^d \cong P^{d + d'}$ over $k$.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (P : Grp (Over (Spec (.of k))))
  (e : yonedaGrp.obj P ≅ functor f σ hσ)

omit [IsProper f] in
/-- The class of the translate of a morphism `a` by a rational point `r` is the sum of the classes
of `r` and `a`. -/
theorem classOfElt_comp_grpTranslate {T : Over (Spec (.of k))} (a : T ⟶ P.X)
    (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X) :
    classOfElt f σ hσ (homElt f σ hσ P e (a ≫ grpTranslate P r)) =
      DCAG.Picard.schemePullbackClass (bcMap f (grpToBase T))
        (classOfElt f σ hσ (homElt f σ hσ P e r)) + classOfElt f σ hσ (homElt f σ hσ P e a) := by
  rw [comp_grpTranslate, homElt_mul, classOfElt_mul, homElt_comp, functor_map_val]

/-- The degree of the translate of a morphism `a` by a rational point `r` is the sum of the degrees
of `r` and `a`. -/
theorem degree_comp_grpTranslate {T : Over (Spec (.of k))} (a : T ⟶ P.X)
    (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
        (classOfElt f σ hσ (homElt f σ hσ P e (a ≫ grpTranslate P r))) =
      relativeInvertibleDegreeHomAt (bcProj f (Over.mk (𝟙 (Spec (.of k)))))
          (topologicalKrullDim_fiber_bcProj_le f hdim _) (T.hom t)
          (classOfElt f σ hσ (homElt f σ hσ P e r)) +
        relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
          (classOfElt f σ hσ (homElt f σ hσ P e a)) := by
  rw [classOfElt_comp_grpTranslate, map_add]
  exact congrArg (· + _) (relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
    (bcMap_isPullback_proj f (grpToBase T)) _ _ t _)

variable [Flat f] [LocallyOfFinitePresentation f] {d' : ℤ}
  (r : Over.mk (𝟙 (Spec (.of k))) ⟶ P.X)
  (hr : ∀ s, relativeInvertibleDegreeHomAt (bcProj f (Over.mk (𝟙 (Spec (.of k)))))
    (topologicalKrullDim_fiber_bcProj_le f hdim _) s (classOfElt f σ hσ (homElt f σ hσ P e r)) = d')

include hr in
/-- Translation by a rational point of degree $d'$ maps $P^d$ into $P^{d + d'}$. -/
theorem exists_translate_degreeLocus {d d'' : ℤ} (h : d + d' = d'') :
    ∃ τ : degreeLocusOver f hdim σ hσ P e d ⟶ degreeLocusOver f hdim σ hσ P e d'',
      τ ≫ degreeLocusι f hdim σ hσ P e d'' = degreeLocusι f hdim σ hσ P e d ≫ grpTranslate P r := by
  refine (exists_comp_degreeLocusι_eq_iff f hdim σ hσ P e _ _).2 fun t ↦ ?_
  have hd := degree_of_degreeLocus f hdim σ hσ P e d (𝟙 _) t
  rw [Category.id_comp] at hd
  rw [degree_comp_grpTranslate f hdim σ hσ P e, hr, hd, add_comm, h]

include hr in
/-- Translation by a rational point of degree $d'$ is an isomorphism $P^d \cong P^{d + d'}$ over
$k$. -/
theorem nonempty_degreeLocus_iso (d : ℤ) :
    Nonempty (degreeLocusOver f hdim σ hσ P e d ≅ degreeLocusOver f hdim σ hσ P e (d + d')) := by
  obtain ⟨τ, hτ⟩ := exists_translate_degreeLocus f hdim σ hσ P e r hr (d := d) rfl
  obtain ⟨τ', hτ'⟩ := exists_translate_degreeLocus f hdim σ hσ P e r⁻¹ (d' := -d')
    (fun s ↦ by rw [homElt_inv, classOfElt_inv, map_neg, hr]) (add_neg_cancel_right d d')
  refine ⟨⟨τ, τ', ?_, ?_⟩⟩
  · rw [← cancel_mono (degreeLocusι f hdim σ hσ P e d), Category.assoc, hτ', reassoc_of% hτ,
      grpTranslate_comp_grpTranslate, inv_mul_cancel, grpTranslate_one, Category.comp_id,
      Category.id_comp]
  · rw [← cancel_mono (degreeLocusι f hdim σ hσ P e (d + d')), Category.assoc, hτ,
      reassoc_of% hτ', grpTranslate_comp_grpTranslate, mul_inv_cancel, grpTranslate_one,
      Category.comp_id, Category.id_comp]

end DCAG.RigidifiedPicard

end
