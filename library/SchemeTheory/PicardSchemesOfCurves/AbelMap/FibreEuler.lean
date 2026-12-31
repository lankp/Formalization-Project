/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/AbelMapFibreEuler.lean
StacksFrontier/AlgebraicGeometry/Picard/AbelMapSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.FibreDims
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.Varieties.Curve.Defs
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
import SchemeTheory.PicardSchemesOfCurves.Degree.EffectiveDivisor
import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.Degree
import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
import SchemeTheory.Varieties.Curve.SmoothRelativeDimension

/-!
# The Euler characteristic of the sheaf of a relative divisor on a curve

Let $X$ be a geometrically irreducible smooth proper curve of genus $g$ over a field $k$, let $T$
be a scheme over $k$ and let $D \subset X \times_k T$ be a closed subscheme that is finite locally
free of rank $d$ over $T$. Then the invertible sheaf $\mathcal{O}(D)$ has Euler characteristic
$$\dim H^0(X_t, \mathcal{O}(D)_t) - \dim H^1(X_t, \mathcal{O}(D)_t) = d + 1 - g$$
on the fibre over every point $t$ of $T$.

## Main results

* `DCAG.AbelMap.finrank_cohomologyOverField_eq_fibreCohomology`: over the spectrum of a field the
  fibre cohomology is the cohomology.
* `DCAG.AbelMap.euler_divisorSheaf_of_isPullback`: the Euler characteristic of $\mathcal{O}(D)$ on
  the base change of $X$ to a field.
* `DCAG.AbelMap.fibreEuler_divisorSheaf`: the Euler characteristic of $\mathcal{O}(D)$ on the
  fibres.

## References

* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Divisors (divisorSheaf IsEffectiveCartierDivisor)
open DCAG.FibreCohomology (fibreCohomology)

universe u

namespace DCAG.AbelMap

/-- **For a scheme over a field `K`, the cohomology of the fibre over the point of `Spec K` has the
dimension of the cohomology.** -/
theorem finrank_cohomologyOverField_eq_fibreCohomology {K : Type u} [Field K] {Z : Scheme.{u}}
    (fZ : Z ⟶ Spec (.of K)) [IsProper fZ] (L : Z.Modules) [L.IsQuasicoherent]
    (s : Spec (.of K)) (n : ℕ) :
    Module.finrank K (cohomologyOverField K fZ L n) =
      Module.finrank ((Spec (.of K)).residueField s) (fibreCohomology fZ L s n) := by
  have := isIso_fromSpecResidueField_of_field K s
  let φ : (Spec (.of K)).residueField s ⟶ CommRingCat.of K :=
    Spec.preimage (inv ((Spec (.of K)).fromSpecResidueField s))
  have hφ : Spec.map φ ≫ (Spec (.of K)).fromSpecResidueField s = 𝟙 _ := by
    simp only [φ, Spec.map_preimage, IsIso.inv_hom_id]
  exact DCAG.FibreCohomology.finrank_eq_of_isPullback fZ L s φ (𝟙 Z) fZ
    (hφ ▸ IsPullback.id_horiz fZ) L ((Scheme.Modules.pullbackId Z).app L).symm n

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f]
  [GeometricallyIrreducible f] [Smooth f] [IsProper f]

/-- **The Euler characteristic of `𝒪(D)` on the base change of the curve `X` to a field `K`**, for
an effective Cartier divisor `D` that is finite locally free of rank `d` over `K`: it is
`d + 1 - g`, where `g` is the genus of `X`. -/
theorem euler_divisorSheaf_of_isPullback {K : Type u} [Field K] [Algebra k K] {Z : Scheme.{u}}
    (gZ : Z ⟶ X) (fZ : Z ⟶ Spec (.of K))
    (hZ : IsPullback gZ fZ f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (D : Z.IdealSheafData) [IsEffectiveCartierDivisor D] {d : ℕ}
    (hD : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (D.subschemeι ≫ fZ) d) :
    (Module.finrank K (cohomologyOverField K fZ (divisorSheaf D) 0) : ℤ) -
        Module.finrank K (cohomologyOverField K fZ (divisorSheaf D) 1) =
      d + 1 - genus f := by
  have : IsProper fZ := MorphismProperty.of_isPullback hZ inferInstance
  have hc := isCurve_of_isPullback f gZ fZ hZ
  have := isIso_globalSections_of_isPullback f gZ fZ hZ
  let : Algebra K Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (D.subschemeι ≫ fZ).appTop).hom.toAlgebra
  have hrank : Module.finrank K Γ(D.subscheme, ⊤) = d :=
    ((DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_sections_eq (D.subschemeι ≫ fZ)
      d).mp hD).2.2
  rw [euler_divisorSheaf_eq K fZ hc.topologicalKrullDim_eq_one.le D, hrank,
    genus_baseChange k K gZ fZ f hZ]

/-- **The Euler characteristic of `𝒪(D)` on the fibres of `X ×_k T ⟶ T`**, for a closed subscheme
`D` that is finite locally free of rank `d` over `T`: it is `d + 1 - g`, where `g` is the genus
of `X`. -/
theorem fibreEuler_divisorSheaf {T XT : Scheme.{u}} {a : T ⟶ Spec (.of k)} {gT : XT ⟶ X}
    {fT : XT ⟶ T} (hT : IsPullback gT fT f a) (D : XT.IdealSheafData) {d : ℕ}
    (hD : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (D.subschemeι ≫ fT) d) (t : T) :
    (Module.finrank (T.residueField t) (fibreCohomology fT (divisorSheaf D) t 0) : ℤ) -
        Module.finrank (T.residueField t) (fibreCohomology fT (divisorSheaf D) t 1) =
      d + 1 - genus f := by
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
  have : SmoothOfRelativeDimension 1 fT :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback hT inferInstance
  have := DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (D.subschemeι ≫ fT) d
  have hDc := AlgebraicGeometry.isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree fT D
  have : IsEffectiveCartierDivisor D := hDc.1
  have hDt : IsEffectiveCartierDivisor (D.comap (fT.fiberι t)) :=
    AlgebraicGeometry.isEffectiveCartierDivisor_comap_fiberι fT D hDc t
  have : DCAG.Divisors.IsPullbackDefined (fT.fiberι t) D := hDt
  obtain ⟨q, hq⟩ := exists_isPullback_subschemeι_baseChange
    (IsPullback.of_hasPullback fT (T.fromSpecResidueField t)) D
  let := residueFieldAlgebra a t
  have h := euler_divisorSheaf_of_isPullback f (K := T.residueField t) _ _
    (isPullback_fiber f hT t) (D.comap (fT.fiberι t)) (.of_isPullback (d := d) hq)
  have e (n : ℕ) := (DCAG.FibreCohomology.cohomologyOverFieldMapIso (T.residueField t)
    (fT.fiberToSpecResidueField t) (DCAG.Divisors.invertibleSheafPullbackIso (fT.fiberι t) D)
    n).toLinearEquiv.finrank_eq
  rw [← h]
  exact congrArg₂ (fun m n : ℕ ↦ (m : ℤ) - n) (e 0) (e 1)

end DCAG.AbelMap
