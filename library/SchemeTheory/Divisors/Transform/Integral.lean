/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/Integral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
public import SchemeTheory.Divisors.Transform.Reduced

/-!
# The blowup of an integral scheme

The blowup of an integral scheme `X` in a nonzero quasi-coherent ideal `I` is integral. It is
covered by the spectra of the affine blowup algebras `Γ(X, U)[I(U)/a]` with `a ≠ 0`. These are
domains, and their generic points lie over that of `X`.

## Main results

* `AlgebraicGeometry.isIntegral_blowUp`

## References

* [Stacks Project, Tag 02ND](https://stacks.math.columbia.edu/tag/02ND)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- An affine open with a nonzero section of `I` is nonempty. -/
theorem nonempty_of_ne_zero_ideal_section (U : X.affineOpens) (a : I.ideal U)
    (ha : (a : X.presheaf.obj (.op U.1)) ≠ 0) : Nonempty U.1 := by
  by_contra hU
  have hbot : U.1 = ⊥ := (Opens.not_nonempty_iff_eq_bot U.1).mp (by simpa using hU)
  have : Subsingleton (X.presheaf.obj (.op U.1)) := by rw [hbot]; infer_instance
  exact ha (congrArg Subtype.val (Subsingleton.elim a 0))

/-- The affine charts of the blowup given by nonzero sections of `I` cover it. -/
theorem exists_ne_zero_mem_range_blowUpAffineChart (x : blowUp I) :
    ∃ (U : X.affineOpens) (a : I.ideal U), (a : X.presheaf.obj (.op U.1)) ≠ 0 ∧
      x ∈ Set.range (blowUpAffineChart I U a) := by
  obtain ⟨U, a, hmem⟩ := exists_mem_range_blowUpAffineChart I x
  obtain ⟨z, hz⟩ := hmem
  refine ⟨U, a, fun hzero ↦ ?_, z, hz⟩
  exact (isEmpty_spec_blowUpAffineChartRing_of_eq_zero I U a hzero).elim z

variable [IsIntegral X]

/-- The affine blowup algebra `Γ(X, U)[I(U)/a]` is a domain if `a ≠ 0`. -/
theorem isDomain_blowUpAffineChartRing (U : X.affineOpens) (a : I.ideal U)
    (ha : (a : X.presheaf.obj (.op U.1)) ≠ 0) :
    IsDomain (blowUpAffineChartRing I U a) := by
  have : Nonempty U.1 := nonempty_of_ne_zero_ideal_section I U a ha
  have : IsDomain (X.presheaf.obj (.op U.1)) := IsIntegral.component_integral U.1
  have : IsDomain (Localization.Away (a : X.presheaf.obj (.op U.1))) :=
    Localization.Away.isDomain ha
  infer_instance

/-- The affine chart given by a nonzero section of `I` is integral. -/
theorem isIntegral_spec_blowUpAffineChartRing (U : X.affineOpens) (a : I.ideal U)
    (ha : (a : X.presheaf.obj (.op U.1)) ≠ 0) :
    IsIntegral (Spec (.of (blowUpAffineChartRing I U a))) :=
  have := nonempty_of_ne_zero_ideal_section I U a ha
  have := isDomain_blowUpAffineChartRing I U a ha
  (affine_isIntegral_iff (.of (blowUpAffineChartRing I U a))).2 inferInstance

/-- The generic point of the affine chart given by a nonzero section of `I` maps to the generic
point of `X`. -/
theorem blowUpToBase_genericPoint_blowUpAffineChart (U : X.affineOpens) (a : I.ideal U)
    (ha : (a : X.presheaf.obj (.op U.1)) ≠ 0) :
    haveI := isIntegral_spec_blowUpAffineChartRing I U a ha
    blowUpToBase I (blowUpAffineChart I U a
      (genericPoint (Spec (.of (blowUpAffineChartRing I U a))))) = genericPoint X := by
  have := isIntegral_spec_blowUpAffineChartRing I U a ha
  have : Nonempty U.1 := nonempty_of_ne_zero_ideal_section I U a ha
  have hR : IsDomain (X.presheaf.obj (.op U.1)) := IsIntegral.component_integral U.1
  have hB : IsDomain (blowUpAffineChartRing I U a) := isDomain_blowUpAffineChartRing I U a ha
  have hmap : Function.Injective
      (algebraMap (X.presheaf.obj (.op U.1)) (blowUpAffineChartRing I U a)) := fun p q hpq ↦
    IsLocalization.injective (Localization.Away (a : X.presheaf.obj (.op U.1)))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha)) (congrArg Subtype.val hpq)
  have hspec : Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.obj (.op U.1)) (blowUpAffineChartRing I U a)))
      (genericPoint (Spec (.of (blowUpAffineChartRing I U a)))) =
      genericPoint (Spec (.of (X.presheaf.obj (.op U.1)))) := by
    change PrimeSpectrum.comap _ _ = _
    rw [genericPoint_eq_bot_of_affine (CommRingCat.of (blowUpAffineChartRing I U a)),
      genericPoint_eq_bot_of_affine (CommRingCat.of (X.presheaf.obj (.op U.1)))]
    refine PrimeSpectrum.ext (Ideal.ext fun p ↦ ?_)
    change (algebraMap (X.presheaf.obj (.op U.1)) (blowUpAffineChartRing I U a) p = 0) ↔ p = 0
    exact ⟨fun hp ↦ hmap (hp.trans (map_zero _).symm), fun hp ↦ hp ▸ map_zero _⟩
  have hcomp := congrArg (fun f ↦ f (genericPoint
    (Spec (.of (blowUpAffineChartRing I U a))))) (blowUpAffineChart_comp_blowUpToBase I U a)
  simp only [Scheme.Hom.comp_apply] at hcomp
  rw [hcomp, hspec]
  exact genericPoint_eq_of_isOpenImmersion (U.2.isoSpec.inv ≫ U.1.ι)

/-- The generic point of `X` is not in the center if `I ≠ 0`. -/
theorem genericPoint_notMem_supportSet (hI : I ≠ ⊥) : genericPoint X ∉ I.supportSet := by
  intro hη
  refine hI (Scheme.IdealSheafData.support_eq_top_iff.mp (TopologicalSpace.Closeds.ext ?_))
  refine Set.eq_univ_of_univ_subset ?_
  rw [← genericPoint_closure X]
  exact closure_minimal (Set.singleton_subset_iff.mpr hη) I.support.isClosed

/-- The range of a morphism from a preirreducible scheme is preirreducible. -/
private theorem isPreirreducible_range_of_preirreducibleSpace {Y Z : Scheme.{u}}
    [PreirreducibleSpace Y] (f : Y ⟶ Z) : IsPreirreducible (Set.range f) := by
  simpa only [Set.image_univ] using (PreirreducibleSpace.isPreirreducible_univ (X := Y)).image f
    (continuousOn_univ.mpr f.continuous)

/-- For an open `U` with the generic point of `X`, every nonempty open of the blowup meets the
inverse image of `U`. -/
private theorem preimage_inter_nonempty {U : X.Opens} (hU : genericPoint X ∈ U)
    {O : Set (blowUp I)} (hO : IsOpen O) (hO' : O.Nonempty) :
    ((blowUpToBase I ⁻¹ᵁ U : (blowUp I).Opens) ∩ O : Set (blowUp I)).Nonempty := by
  obtain ⟨x, hxO⟩ := hO'
  obtain ⟨W, a, ha, z, hz⟩ := exists_ne_zero_mem_range_blowUpAffineChart I x
  have := isIntegral_spec_blowUpAffineChartRing I W a ha
  have hV : (Set.range (blowUpAffineChart I W a) ∩
      (blowUpToBase I ⁻¹ᵁ U : (blowUp I).Opens)).Nonempty := by
    refine ⟨blowUpAffineChart I W a (genericPoint (Spec (.of (blowUpAffineChartRing I W a)))),
      ⟨_, rfl⟩, ?_⟩
    change blowUpToBase I (blowUpAffineChart I W a _) ∈ U
    rwa [blowUpToBase_genericPoint_blowUpAffineChart I W a ha]
  obtain ⟨w, -, hw⟩ := isPreirreducible_range_of_preirreducibleSpace (blowUpAffineChart I W a) _ O
    (blowUpToBase I ⁻¹ᵁ U).isOpen hO hV ⟨x, ⟨z, hz⟩, hxO⟩
  exact ⟨w, hw⟩

/-- The blowup of an integral scheme in a nonzero quasi-coherent ideal is integral. -/
@[stacks 02ND, ega "II 8.1.4" "(i) integrality, blowup"]
theorem isIntegral_blowUp (hI : I ≠ ⊥) : IsIntegral (blowUp I) := by
  let U : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩
  let V : (blowUp I).Opens := blowUpToBase I ⁻¹ᵁ U
  have hηU : genericPoint X ∈ U := genericPoint_notMem_supportSet I hI
  have : Nonempty U.toScheme := ⟨⟨genericPoint X, hηU⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIso (blowUpToBase I ∣_ U) := isIso_blowUp_restrict_compl_support I
  have : IsIntegral V.toScheme := IsIntegral.of_isIso (asIso (blowUpToBase I ∣_ U)).inv
  have hV : IsPreirreducible (V : Set (blowUp I)) := by
    simpa only [Scheme.Opens.range_ι] using isPreirreducible_range_of_preirreducibleSpace V.ι
  have : PreirreducibleSpace (blowUp I) := by
    refine ⟨fun u v hu hv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦ ?_⟩
    obtain ⟨w, -, hw⟩ := hV u v hu hv (preimage_inter_nonempty I hηU hu ⟨x, hxu⟩)
      (preimage_inter_nonempty I hηU hv ⟨y, hyv⟩)
    exact ⟨w, Set.mem_univ w, hw⟩
  have : Nonempty (blowUp I) := Nonempty.map V.ι inferInstance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced (blowUp I)).2 ⟨⟨this⟩, isReduced_blowUp I⟩

end AlgebraicGeometry

end
