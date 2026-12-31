/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumResidueInvariants.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.DescentInvariantsProjections
public import SchemeTheory.Descent.OpenSubsetFaithfullyFlatBaseChange

/-!
# Open subsets of the spectrum of the ring of invariants

## Main results

* `ModuleCat.existsUnique_opens_preimage_eq_descentInvariants`: an open subset of the spectrum of an
  algebra with descent datum descends to the spectrum of the ring of invariants if its two preimages
  agree.

## References

* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

universe u

namespace ModuleCat

variable {R A C : Type u} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra A C]
    [Algebra R C] [IsScalarTower R A C] {P Q : CommRingCat.{u}}
    {iC : CommRingCat.of C ⟶ P} {iA : CommRingCat.of A ⟶ P}
    {kA : CommRingCat.of A ⟶ Q} {kC : CommRingCat.of C ⟶ Q}

variable (hP : IsPushout (CommRingCat.ofHom (algebraMap R C))
      (CommRingCat.ofHom (algebraMap R A)) iC iA)
    (hQ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R C)) kA kC)
    (Φ : P ≅ Q)
    (h1 : CommRingCat.ofHom (algebraMap A C) ≫ iC ≫ Φ.hom = kA)
    (h2 : iA ≫ Φ.hom = CommRingCat.ofHom (algebraMap A C) ≫ kC)

include h1 h2 in
/-- Let `R → A` be faithfully flat and `C` an `A`-algebra that is the base change of the ring of
invariants `C₀` of a descent datum `Φ`. An open subset of `Spec C` whose preimages under the two
maps from `Spec (A ⊗[R] C)` agree is the preimage of exactly one open subset of `Spec C₀`. -/
theorem existsUnique_opens_preimage_eq_descentInvariants [Module.FaithfullyFlat R A]
    (hpo : Algebra.IsPushout R A
      (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)
    (W' : (Spec (CommRingCat.of C)).Opens)
    (hlegs : (Spec.map (iC ≫ Φ.hom)).base ⁻¹' (W' : Set (Spec (CommRingCat.of C))) =
      (Spec.map kC).base ⁻¹' (W' : Set (Spec (CommRingCat.of C)))) :
    ∃! W₀ : (Spec (CommRingCat.of
        (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)))).Opens,
      Spec.map (CommRingCat.ofHom (algebraMap
          (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)) ⁻¹ᵁ W₀ = W' :=
  have := hpo
  existsUnique_opens_preimage_eq_of_isPushout R A _ C W'
    (preimage_pullback_eq_of_preimage_specMap_eq hP hQ Φ h1 h2 hpo
      (W' : Set (Spec (CommRingCat.of C))) hlegs)

end ModuleCat
