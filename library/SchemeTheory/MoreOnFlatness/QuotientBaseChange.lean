/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/QuotientBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Base change of an affine closed subscheme

Let $R → A$ be a homomorphism of rings and let $I$ be an ideal of $R$. The base change of
$\mathrm{Spec}(R/I)$ to $\mathrm{Spec} A$ is $\mathrm{Spec}(A/IA)$.

## Main results

* `DCAG.Flatness.isPushout_quotient`: $A/IA$ is the pushout of $R → A$ and $R → R/I$
* `DCAG.Flatness.isPullback_SpecMap_quotient`: the cartesian square of spectra

## References

* [Stacks Project, Tag 01JY](https://stacks.math.columbia.edu/tag/01JY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace DCAG.Flatness

/-- The quotient `A ⧸ IA` is the pushout of `φ : R ⟶ A` and `R ⟶ R ⧸ I`. -/
theorem isPushout_quotient {R A : CommRingCat.{u}} (φ : R ⟶ A) (I : Ideal R) :
    IsPushout φ (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom)))
      (CommRingCat.ofHom (Ideal.quotientMap (I.map φ.hom) φ.hom Ideal.le_comap_map)) := by
  have hsq : φ ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom)) =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        CommRingCat.ofHom (Ideal.quotientMap (I.map φ.hom) φ.hom Ideal.le_comap_map) := by
    ext r
    simp [Ideal.quotientMap]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hsq) ?_
  have key : ∀ s : PushoutCocone φ (CommRingCat.ofHom (Ideal.Quotient.mk I)),
      ∀ r : R, s.inl.hom (φ.hom r) = s.inr.hom (Ideal.Quotient.mk I r) :=
    fun s r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
  refine PushoutCocone.IsColimit.mk hsq (fun s => CommRingCat.ofHom
    (Ideal.Quotient.lift (I.map φ.hom) s.inl.hom ?_)) ?_ ?_ ?_
  · intro a ha
    refine (Ideal.map_le_iff_le_comap.mpr fun i hi => ?_ : I.map φ.hom ≤ RingHom.ker s.inl.hom) ha
    simp only [Ideal.mem_comap, RingHom.mem_ker, key s i,
      Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]
  · intro s; ext a; rfl
  · intro s; ext r; exact key s r
  · intro s m h₁ _
    ext a
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) a

/-- The base change of `Spec (R ⧸ I) ⟶ Spec R` along `Spec φ` is `Spec (A ⧸ IA) ⟶ Spec A`. -/
theorem isPullback_SpecMap_quotient {R A : CommRingCat.{u}} (φ : R ⟶ A) (I : Ideal R) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map φ.hom))))
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map φ.hom) φ.hom Ideal.le_comap_map)))
      (Spec.map φ) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient φ I)

end DCAG.Flatness

end
