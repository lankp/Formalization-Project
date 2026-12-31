/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalCohomology/RightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TorsionComplete.SmallLocalization

/-!
# The right adjoint defining local cohomology

Let `I` be a finitely generated ideal of a commutative ring `A`.  The inclusion into `D(A)` of the
full subcategory of the objects with `I`-power torsion cohomology has a right adjoint: this
subcategory is the common kernel of the derived localizations at the powers of finitely many
generators of `I`.

## Main definitions

* `Dualizing.localCohomologyRightAdjoint`: the right adjoint with its adjunction.
* `Dualizing.localCohomologyAdjunction`: the adjunction.

## References

* [Stacks Project, Tag 0952](https://stacks.math.columbia.edu/tag/0952)
* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- For every object `X` of `D(A)` there is `Y ⟶ X` such that `Y` has `I`-power torsion cohomology
and every morphism to `X` from an object with this property factors uniquely through `Y`. -/
private lemma exists_powerTorsion_coreflection {A : Type u} [CommRing A] {I : Ideal A} (hI : I.FG)
    (X : DerivedCategory (ModuleCat.{v} A)) :
    ∃ (Y : DerivedCategory (ModuleCat.{v} A)) (a : Y ⟶ X), derivedPowerTorsionProperty A I hI Y ∧
      ∀ W, derivedPowerTorsionProperty A I hI W →
        Function.Bijective (fun g : W ⟶ Y ↦ g ≫ a) := by
  obtain ⟨s, hs⟩ := id hI
  simp only [derivedPowerTorsionProperty_iff_isZero_mapDerivedCategory I hI s hs]
  exact Coreflection.exists_finite_localization_coreflection
    (fun f : A ↦ (smallLocalizationFunctor (Submonoid.powers f)).mapDerivedCategory)
    (fun f ↦ Coreflection.derivedUnit _ (smallLocalizationUnit (Submonoid.powers f)))
    (fun f ↦ Coreflection.isIso_derivedUnit_app_obj _ _ (isIso_smallLocalizationUnit_app_obj _))
    (fun f ↦ Coreflection.isIso_map_derivedUnit_app _ _
      (isIso_smallLocalizationFunctor_map_smallLocalizationUnit_app _))
    (fun f g ↦ isZero_mapDerivedCategory_smallLocalization_comp
      (Submonoid.powers g) (Submonoid.powers f)) s X

/-- The inclusion into `D(A)` of the objects with `I`-power torsion cohomology has a right
adjoint. -/
lemma nonempty_localCohomologyRightAdjoint
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    Nonempty (Σ F : DerivedCategory (ModuleCat.{v} A) ⥤
        PowerTorsionDerivedCategory A I hI,
      (derivedPowerTorsionProperty A I hI).ι ⊣ F) := by
  choose Y a hY ha using exists_powerTorsion_coreflection.{u, v} hI
  let P := derivedPowerTorsionProperty.{u, v} A I hI
  let G : DerivedCategory (ModuleCat.{v} A) → P.FullSubcategory := fun X ↦ ⟨Y X, hY X⟩
  have hb (X : DerivedCategory (ModuleCat.{v} A)) (W : P.FullSubcategory) :
      Function.Bijective (fun k : W ⟶ G X ↦ P.ι.map k ≫ a X) :=
    (ha X W.obj W.property).comp P.fullyFaithfulι.homEquiv.bijective
  let e (W : P.FullSubcategory) (X) : (P.ι.obj W ⟶ X) ≃ (W ⟶ G X) :=
    (Equiv.ofBijective _ (hb X W)).symm
  have he (W : P.FullSubcategory) (X) (k : P.ι.obj W ⟶ X) : P.ι.map (e W X k) ≫ a X = k :=
    (Equiv.ofBijective _ (hb X W)).apply_symm_apply k
  have hn (W' W : P.FullSubcategory) (X) (f : W' ⟶ W) (k : P.ι.obj W ⟶ X) :
      e W' X (P.ι.map f ≫ k) = f ≫ e W X k := by
    apply (hb X W').injective
    dsimp only
    rw [he, P.ι.map_comp, Category.assoc, he]
  exact ⟨⟨Adjunction.rightAdjointOfEquiv e hn, Adjunction.adjunctionOfEquivRight e hn⟩⟩

/-- The right adjoint `RΓ_Z` of the inclusion into `D(A)` of the objects with `I`-power torsion
cohomology, for a finitely generated ideal `I` and `Z = V(I)`, with its adjunction
([Stacks, Tag 0A6R]; the functor of (47.9.0.1), [Stacks, Tag 0952]). -/
@[stacks 0952 "RΓ_Z : D(A) → D_{I^∞-torsion}(A) of (47.9.0.1), right adjoint to the inclusion",
  stacks 0A6R "local_cohomology_right_adjoint"]
def localCohomologyRightAdjoint
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    Σ F : DerivedCategory (ModuleCat.{v} A) ⥤
        PowerTorsionDerivedCategory A I hI,
      (derivedPowerTorsionProperty A I hI).ι ⊣ F :=
  Classical.choice (nonempty_localCohomologyRightAdjoint A I hI)

/-- The adjunction between the inclusion and `RΓ_Z`. -/
def localCohomologyAdjunction
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (derivedPowerTorsionProperty A I hI).ι ⊣
      (localCohomologyRightAdjoint A I hI).1 :=
  (localCohomologyRightAdjoint A I hI).2

end Dualizing
