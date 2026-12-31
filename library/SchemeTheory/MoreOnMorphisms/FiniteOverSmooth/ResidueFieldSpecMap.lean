/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/ResidueFieldSpecMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The residue field map of a morphism of affine schemes

For a ring homomorphism `φ : R ⟶ S` and a prime ideal `𝔮` of `S`, the residue field map of `Spec φ`
at `𝔮` is the homomorphism `κ(φ⁻¹(𝔮)) ⟶ κ(𝔮)` of residue fields of prime ideals.

## Main results

* `AlgebraicGeometry.residueFieldMap_specMap`

## References

* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For a ring homomorphism `φ : R ⟶ S` and a prime `𝔮 ⊂ S`, the map `κ(Spec φ 𝔮) ⟶ κ(𝔮)` of residue
fields of schemes induced by `Spec φ` agrees with the map `κ(φ⁻¹(𝔮)) → κ(𝔮)` of residue fields of
ideals, under the canonical isomorphisms of `Scheme.Spec.residueFieldIso`. -/
theorem residueFieldMap_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (q : PrimeSpectrum S) :
    (Spec.map φ).residueFieldMap q =
      (Scheme.Spec.residueFieldIso R (PrimeSpectrum.comap φ.hom q)).hom ≫
        CommRingCat.ofHom
          (Ideal.ResidueField.map (PrimeSpectrum.comap φ.hom q).asIdeal q.asIdeal φ.hom rfl) ≫
        (Scheme.Spec.residueFieldIso S q).inv := by
  have : IsLocalRing ((Spec S).presheaf.stalk q) := (Spec S).toLocallyRingedSpace.isLocalRing q
  have : IsLocalRing ((Spec R).presheaf.stalk ((Spec.map φ).base q)) :=
    (Spec R).toLocallyRingedSpace.isLocalRing _
  apply CommRingCat.hom_ext
  ext z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  change IsLocalRing.residue _ ((Spec.map φ).stalkMap q w) =
    IsLocalRing.residue _ ((Spec.stalkIso S q).inv.hom
      (Localization.localRingHom (PrimeSpectrum.comap φ.hom q).asIdeal q.asIdeal φ.hom rfl
        ((Spec.stalkIso R (PrimeSpectrum.comap φ.hom q)).hom.hom w)))
  exact congrArg (IsLocalRing.residue _) (Scheme.localRingHom_comp_stalkIso_apply φ q w).symm

end AlgebraicGeometry
