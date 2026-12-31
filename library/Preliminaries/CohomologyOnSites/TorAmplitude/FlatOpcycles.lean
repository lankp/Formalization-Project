/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/FlatOpcycles.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/FlatModuleOfTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a proof with the lowest term of the
truncation in place of mapping cones.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.LowestTerm
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso

/-!
# Flat modules and the truncations of complexes of flat modules

Let `(C, O)` be a ringed site. A module `M` is flat if `M[-a]` has tor-amplitude in `[a, ∞)`. Let
`P` be a bounded above complex of flat modules such that `τ_{≥a} P` has tor-amplitude in `[a, ∞)`.
Then `P^a / d(P^{a-1})` is flat. For there is a distinguished triangle of the complex of the `P^i`
for `i > a`, the truncation `τ_{≥a} P` and the module `P^a / d(P^{a-1})` in the degree `a`.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.isFlat_of_hasTorAmplitudeGE_singleFunctor`
* `DCAG.SheafOfModules.DerivedTensorProduct.isFlat_opcycles_of_hasTorAmplitudeGE_truncGE`

## References

* [Stacks Project, Tag 08G0](https://stacks.math.columbia.edu/tag/08G0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w d

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, v, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- A module `M` is flat if `M[-a]` has tor-amplitude in `[a, ∞)`. -/
theorem isFlat_of_hasTorAmplitudeGE_singleFunctor (T : DerivedTensorProduct.{u, v, w, d} X)
    (M : RingedSite.Modules.{u, v, w} X) (a : ℤ)
    (h : HasTorAmplitudeGE T ((DerivedCategory.singleFunctor _ a).obj M) a) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) M := by
  obtain ⟨K, hK, hK', ⟨e⟩⟩ := exists_flatRepresentative_of_hasTorAmplitudeGE T _ a a le_rfl h
  have h0 (i : ℤ) (hi : i ≠ a) : IsZero (K.X i) := hK' i fun h ↦ hi (le_antisymm h.2 h.1)
  let H := DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) a
  exact FlatRetract.isFlat_of_iso X.O
    ((K.iCyclesIso a (a + 1) (by simp) ((h0 (a + 1) (by lia)).eq_of_tgt _ _)).symm ≪≫
      K.isoHomologyπ (a - 1) a (by simp) ((h0 (a - 1) (by lia)).eq_of_src _ _) ≪≫
      ((DerivedCategory.homologyFunctorFactors _ a).app K).symm ≪≫ H.mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app M) (hK a)

/-- Let `P` be a complex of flat modules that is bounded above, such that `τ_{≥a} P` has
tor-amplitude in `[a, ∞)`. Then `P^a / d(P^{a-1})` is flat. -/
theorem isFlat_opcycles_of_hasTorAmplitudeGE_truncGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ) (a b : ℤ) [P.IsStrictlyLE b]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (P.X i))
    (hamp : HasTorAmplitudeGE T (DerivedCategory.Q.obj (P.truncGE a)) a) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (P.opcycles a) := by
  let Q := P.truncGE a
  have ha : IsZero (Q.X (a - 1)) := Q.isZero_of_isStrictlyGE a (a - 1) (by lia)
  let N := kernel (CochainComplex.bottomProjection Q a ha)
  have e (i : ℤ) (hi : i ≠ a) : N.X i ≅ Q.X i :=
    have := CochainComplex.isIso_kernel_ι_bottomProjection_f Q a ha i hi
    asIso ((kernel.ι (CochainComplex.bottomProjection Q a ha)).f i)
  have hN (i : ℤ) (hi : i < a + 1) : IsZero (N.X i) := by
    obtain rfl | h := eq_or_ne i a
    · exact CochainComplex.isZero_kernel_bottomProjection_X_self Q i ha
    · exact (Q.isZero_of_isStrictlyGE a i (by lia)).of_iso (e i h)
  have e' (i : ℤ) (hi : a < i) : P.X i ≅ N.X i := (P.truncGEXIso a i hi).symm ≪≫ (e i hi.ne').symm
  have hNflat (i : ℤ) : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O)
      (N.X i) := by
    obtain h | h := lt_or_ge a i
    · exact FlatRetract.isFlat_of_iso X.O (e' i h) (hflat i)
    · exact isFlat_of_isZero X.O (hN i (by lia))
  have hNb : N.IsStrictlyLE (max a b) := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    (P.isZero_of_isStrictlyLE b i (by lia)).of_iso (e' i (by lia)).symm
  have hS := CochainComplex.shortExact_bottomProjection Q a ha
  have h := hasTorAmplitudeGE_obj₃ T _ (DerivedCategory.triangleOfSES_distinguished hS) a
    (hasTorAmplitudeGE_of_kFlatRepresentative T _ (a + 1) N
      (kFlat_of_boundedAbove_of_flat X.O N ⟨_, hNb⟩ hNflat) hN (Iso.refl _)) hamp
  exact FlatRetract.isFlat_of_iso X.O (P.truncGEXIsoOpcycles a)
    (isFlat_of_hasTorAmplitudeGE_singleFunctor T (Q.X a) a
      (h.of_iso ((DerivedCategory.singleFunctorIsoCompQ _ a).app _)))

end DCAG.SheafOfModules.DerivedTensorProduct

end
