/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/OpenSubsetFaithfullyFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.OpenSubsetSingleMorphism

/-!
# Descent of opens along the spectrum of a faithfully flat ring map

Let $R \to A$ be a faithfully flat ring map, $C_0$ an $R$-algebra and $C = A \otimes_R C_0$. An open
of $\operatorname{Spec} C$ whose two preimages in
$\operatorname{Spec} C \times_{\operatorname{Spec} C_0} \operatorname{Spec} C$ agree is the preimage
of a unique open of $\operatorname{Spec} C_0$.

## Main results

* `AlgebraicGeometry.existsUnique_opens_preimage_eq_of_isPushout`: this statement.
* `AlgebraicGeometry.existsUnique_opens_preimage_eq_of_faithfullyFlat`: the case of a faithfully
  flat ring map.

## References

* [Stacks Project, Tag 03N0](https://stacks.math.columbia.edu/tag/03N0)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct

universe u

/-- A base change of a faithfully flat algebra is faithfully flat. See also [EGA, 0 6.6.3],
[EGA, IV 2.2.11]. -/
theorem Module.FaithfullyFlat.of_isPushout (R A C₀ C : Type u) [CommRing R] [CommRing A]
    [CommRing C₀] [CommRing C] [Algebra R A] [Algebra R C₀] [Algebra R C] [Algebra A C]
    [Algebra C₀ C] [IsScalarTower R A C] [IsScalarTower R C₀ C]
    [Algebra.IsPushout R A C₀ C] [Module.FaithfullyFlat R A] :
    Module.FaithfullyFlat C₀ C :=
  have h : Algebra.IsPushout R C₀ A C := Algebra.IsPushout.symm inferInstance
  Module.FaithfullyFlat.of_linearEquiv _ _ h.equiv.symm.toLinearEquiv

namespace AlgebraicGeometry

/-- Let `f : R' ⟶ B` be a faithfully flat map of commutative rings. An open of `Spec B` whose two
preimages in `Spec B ×[Spec R'] Spec B` agree is the preimage of a unique open of `Spec R'`. -/
theorem existsUnique_opens_preimage_eq_of_faithfullyFlat {R' B : CommRingCat.{u}} (f : R' ⟶ B)
    (hf : f.hom.FaithfullyFlat) (W' : (Spec B).Opens)
    (hcompat : (pullback.fst (Spec.map f) (Spec.map f)).base ⁻¹' (W' : Set (Spec B)) =
      (pullback.snd (Spec.map f) (Spec.map f)).base ⁻¹' (W' : Set (Spec B))) :
    ∃! W : (Spec R').Opens, Spec.map f ⁻¹ᵁ W = W' := by
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff f).mpr hf
  have := hflat
  have := hsurj
  exact existsUnique_opens_preimage_eq_of_flat_of_quasiCompact_of_surjective
    (Spec.map f) W' hcompat

/-- Let `R → A` be faithfully flat, `C₀` an `R`-algebra and `C` the base change of `C₀` to `A`. An
open of `Spec C` whose two preimages in `Spec C ×[Spec C₀] Spec C` agree is the preimage of a unique
open of `Spec C₀`. See also [SGA, 3 V 7.3]. -/
theorem existsUnique_opens_preimage_eq_of_isPushout (R A C₀ C : Type u) [CommRing R] [CommRing A]
    [CommRing C₀] [CommRing C] [Algebra R A] [Algebra R C₀] [Algebra R C] [Algebra A C]
    [Algebra C₀ C] [IsScalarTower R A C] [IsScalarTower R C₀ C]
    [Algebra.IsPushout R A C₀ C] [Module.FaithfullyFlat R A]
    (W' : (Spec (CommRingCat.of C)).Opens)
    (hcompat :
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap C₀ C)))
            (Spec.map (CommRingCat.ofHom (algebraMap C₀ C)))).base ⁻¹'
          (W' : Set (Spec (CommRingCat.of C))) =
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap C₀ C)))
            (Spec.map (CommRingCat.ofHom (algebraMap C₀ C)))).base ⁻¹'
          (W' : Set (Spec (CommRingCat.of C)))) :
    ∃! W : (Spec (CommRingCat.of C₀)).Opens,
      Spec.map (CommRingCat.ofHom (algebraMap C₀ C)) ⁻¹ᵁ W = W' := by
  have : Module.FaithfullyFlat C₀ C := Module.FaithfullyFlat.of_isPushout R A C₀ C
  refine existsUnique_opens_preimage_eq_of_faithfullyFlat
    (CommRingCat.ofHom (algebraMap C₀ C)) ?_ W' hcompat
  rw [CommRingCat.hom_ofHom]
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

end AlgebraicGeometry
