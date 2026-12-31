/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/AbelMapSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.AbelMap.Basic
public import SchemeTheory.Varieties.Defs.Projective
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
import SchemeTheory.PicardSchemesOfCurves.Degree.EffectiveDivisor
import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardSchemeCurve.PointedCurveStructureSheaf

/-!
# Surjectivity of the Abel map

Let $X$ be a geometrically irreducible smooth projective curve of genus $g$ over a field $k$ with a
$k$-rational point. For $d \geq g$ the Abel map
$\gamma_d \colon \operatorname{Hilb}^d_{X/k} \to \operatorname{Pic}^d_{X/k}$ is surjective.

## Main results

* `DCAG.AbelMap.exists_isInvertible_of_mem`: every element of $\operatorname{Pic}^d_{X/k}(T)$ is the
  class of an invertible module on $X_T$ with Euler characteristic $d + 1 - g$ on the fibres.
* `DCAG.AbelMap.surjective_abelMap`: surjectivity.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.FibreCohomology (fibreCohomology)
open DCAG.PicardFunctor (picardFunctor toPicardFunctor baseChange testMap)

universe u

namespace DCAG.AbelMap

/-- **Riemann-Roch.** Let `X` be a geometrically irreducible smooth proper curve of genus `g ≤ d`
over `k` and `L` an invertible module on the base change of `X` to a field `K` with Euler
characteristic `d + 1 - g`. Then `L ≅ 𝒪(D)` for an effective divisor `D` of degree `d`. -/
private theorem exists_hilbertFamily_picardClass_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [GeometricallyIrreducible f]
    [SmoothOfRelativeDimension 1 f] [IsProper f] {K : Type u} [Field K]
    (a : Spec (.of K) ⟶ Spec (.of k)) {d : ℕ} (hd : genus f ≤ d) (L : (pullback f a).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible (pullback f a).presheaf
      (DCAG.RingedSpace.structureIsSheaf (pullback f a).toRingedSpace) L) (s : Spec (.of K))
    (hχ : (Module.finrank ((Spec (.of K)).residueField s)
          (fibreCohomology (pullback.snd f a) L s 0) : ℤ) -
        Module.finrank ((Spec (.of K)).residueField s)
          (fibreCohomology (pullback.snd f a) L s 1) = d + 1 - genus f) :
    ∃ D : DCAG.Hilbert.HilbertFamily (Over.mk f) (Over.mk a) d,
      D.picardClass = DCAG.SheafOfModules.picardClass _ _ L hL := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : Algebra k K := (Spec.preimage a).hom.toAlgebra
  have ha : Spec.map (CommRingCat.ofHom (algebraMap k K)) = a := Spec.map_preimage a
  have hZ : IsPullback (pullback.fst f a) (pullback.snd f a) f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := ha ▸ IsPullback.of_hasPullback f a
  have hc := isCurve_of_isPullback f _ _ hZ
  have hdim := hc.topologicalKrullDim_eq_one.le
  have := isIso_globalSections_of_isPullback f _ _ hZ
  have := DCAG.Picard.isQuasicoherent_of_isInvertible L hL
  have hL' : DCAG.SheafOfModules.IsInvertible (pullback f a).presheaf
      (pullback f a).ringCatSheaf.2 L  := hL
  have hRR := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus K (pullback.snd f a) hdim L
  rw [finrank_cohomologyOverField_eq_fibreCohomology _ L s 0,
    finrank_cohomologyOverField_eq_fibreCohomology _ L s 1, hχ,
    genus_baseChange k K _ _ f hZ] at hRR
  obtain ⟨D, d', hD, ⟨e⟩, hflf, hd'⟩ :=
    exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree K (pullback.snd f a) hdim L
      (by rw [genus_baseChange k K _ _ f hZ]; lia)
  obtain rfl : d' = d := by lia
  refine ⟨⟨D, hflf⟩, (DCAG.Hilbert.HilbertFamily.picardClass_eq _ hD).trans ?_⟩
  exact (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [Smooth (B.inclusion.map f)] {d : ℕ}
  {P : Subfunctor (picardFunctor B hX hk f)} (hP : IsDegreeComponent B hX hk f d P)

include hP in
/-- **Every element of `Pic^d_{X/k}(T)` is the class of an invertible module on `X_T` with Euler
characteristic `d + 1 - g` on the fibres**, for a smooth projective curve `X` with a rational
point. -/
theorem exists_isInvertible_of_mem [IsProjectiveVariety k (B.inclusion.map f)]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
    (T : BigFppfOver B (Spec (.of k)) hk) (y : P.toFunctor.obj (op T)) :
    ∃ (L : (baseChange B hX hk f T).Modules)
      (hL : DCAG.SheafOfModules.IsInvertible (baseChange B hX hk f T).presheaf
        (DCAG.RingedSpace.structureIsSheaf (baseChange B hX hk f T).toRingedSpace) L),
      (toPicardFunctor B hX hk f).app (op T) (DCAG.SheafOfModules.picardClass _ _ L hL) =
          y.1 ∧
        HasFibreEuler B hX hk f T L (d + 1 - genus (B.inclusion.map f)) := by
  obtain ⟨c, hc⟩ := DCAG.PicardFunctor.surjective_toPicardFunctorHom B hX hk f σ hσ
    (fun U ↦ isIso_c_baseChange_of_isCurve_of_section (B.inclusion.map f) σ hσ
      (B.inclusion.map U.hom)) T y.1
  obtain ⟨L, hL, rfl⟩ := DCAG.SheafOfModules.exists_picardClass_eq _ _ c
  exact ⟨L, hL, hc, (hP T L hL).1 (hc ▸ y.2)⟩

variable [GeometricallyIrreducible (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) d)
  {Pd : BigFppfOver B (Spec (.of k)) hk} (R : P.toFunctor.RepresentableBy Pd)

/-- A `T`-point of `Pic^d_{X/k}` that is the class of `𝒪(D)` is the image of the point of `D` under
the Abel map. -/
private theorem exists_comp_abelMap_eq {T : BigFppfOver B (Spec (.of k)) hk} (a : T ⟶ Pd)
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) d)
    (hD : (toPicardFunctor B hX hk f).app (op T) D.picardClass = (R.homEquiv a).1) :
    ∃ b : T ⟶ H, b ≫ abelMap B hX hk f H hH hP R = a := by
  let h := hH.family.symm D
  let b : T ⟶ H := Over.homMk (B.inclusion.preimage h.left)
    (B.inclusion.map_injective (by rw [Functor.map_comp, Functor.map_preimage]; exact Over.w h))
  have hb : testMap B hk b = h := Over.OverMorphism.ext (Functor.map_preimage B.inclusion h.left)
  refine ⟨b, R.homEquiv.injective ?_⟩
  rw [homEquiv_comp_abelMap, hb, Equiv.apply_symm_apply]
  exact Subtype.ext hD

/-- **The Abel map `γ_d : Hilb^d_{X/k} ⟶ Pic^d_{X/k}` is surjective for `d ≥ g`**, for a
geometrically irreducible smooth projective curve `X` of genus `g` over `k` with a rational
point. -/
@[stacks 0BA0 "(5), surjectivity"]
theorem surjective_abelMap [IsProjectiveVariety k (B.inclusion.map f)] (σ : Spec (.of k) ⟶ X)
    (hσ : σ ≫ B.inclusion.map f = 𝟙 _) (hd : genus (B.inclusion.map f) ≤ d) :
    Surjective (B.inclusion.map (abelMap B hX hk f H hH hP R).left) := by
  refine ⟨fun p ↦ ?_⟩
  let Y := B.inclusion.obj Pd.left
  have hK : B.Contains (Spec (Y.residueField p)) := B.residueField_spec_contains Pd.left.property p
  let T : BigFppfOver B (Spec (.of k)) hk :=
    Over.mk (ObjectProperty.homMk (Y.fromSpecResidueField p ≫ B.inclusion.map Pd.hom) :
      B.obj hK ⟶ B.obj hk)
  let a : T ⟶ Pd := Over.homMk (ObjectProperty.homMk (Y.fromSpecResidueField p)) rfl
  obtain ⟨L, hL, hcls, hχ⟩ := exists_isInvertible_of_mem B hX hk f hP σ hσ T (R.homEquiv a)
  obtain ⟨s⟩ : Nonempty (Spec (Y.residueField p)) := inferInstance
  obtain ⟨D, hD⟩ := exists_hilbertFamily_picardClass_eq (B.inclusion.map f)
    (K := Y.residueField p) (B.inclusion.map T.hom) hd L hL s (hχ s)
  obtain ⟨b, hb⟩ := exists_comp_abelMap_eq B hX hk f hP H hH R a D
    ((congrArg ((toPicardFunctor B hX hk f).app (op T)) hD).trans hcls)
  refine ⟨B.inclusion.map b.left s, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Over.comp_left, hb]
  exact Scheme.fromSpecResidueField_apply (X := Y) p s

end DCAG.AbelMap

end
