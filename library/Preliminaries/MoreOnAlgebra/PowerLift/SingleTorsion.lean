/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/PowerLift/SingleTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.MoreOnAlgebra.PowerLift.HomTorsion
import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleProjectiveDetection

/-!
# Morphisms from the ring in one degree to a complex with power-torsion cohomology

Let `A` be a commutative ring, `g ∈ A` and `E` an object of `D(A)`. If `H^p(E)` is `g`-power
torsion, then so is the group of morphisms from `A[-p]` to `E`.

## Main results

* `DCAG.Koszul.PowerLift.derivedHomologyMap_smul_id`: the scalars of `A` act on the cohomology of an
  object of `D(A)` through their action on the object.
* `DCAG.Koszul.PowerLift.homPowerTorsion_singleRing`: the statement above.

## References

* [Stacks Project, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace DCAG.Koszul.PowerLift

variable {A : Type u} [CommRing A]

/-- A scalar that kills the value at `1` of a linear map from the ring kills the map. -/
private theorem smul_eq_zero_of_smul_one_eq_zero {M : ModuleCat.{u} A}
    (f : ModuleCat.of A A ⟶ M) (r : A) (h : r • f.hom (1 : A) = 0) : r • f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  have ha : f.hom a = a • f.hom (1 : A) := by
    conv_lhs => rw [show a = a • (1 : A) by simp]
    exact map_smul _ _ _
  simp only [ModuleCat.hom_smul, ModuleCat.hom_zero, LinearMap.smul_apply,
    LinearMap.zero_apply, ha, smul_comm r a, h, smul_zero]

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The map induced on `H^p(E)` by the multiplication by `r` on `E` is the multiplication by `r`. -/
theorem derivedHomologyMap_smul_id (E : DerivedCategory (ModuleCat.{u} A)) (p : ℤ)
    (r : A) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) p).map (r • 𝟙 E) =
      r • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) p).obj E) := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- If `H^p(E)` is `g`-power torsion, then so is the group of morphisms in `D(A)` from the ring in
degree `p` to `E`. -/
theorem homPowerTorsion_singleRing (g : A) (p : ℤ)
    (E : DerivedCategory (ModuleCat.{u} A))
    (hE : ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) p).obj E,
      ∃ k : ℕ, g ^ k • x = 0) :
    HomPowerTorsion g
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) p).obj (ModuleCat.of A A)) E := by
  intro φ
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) p).app
    (ModuleCat.of A A)
  have : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis A A)
  obtain ⟨k, hk⟩ := hE ((e.inv ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) p).map φ).hom (1 : A))
  refine ⟨k, DerivedCategory.eq_zero_of_homologyFunctor_map_eq_zero_of_projective _ ?_⟩
  rw [show g ^ k • φ = φ ≫ (g ^ k • 𝟙 E) by rw [Linear.comp_smul, Category.comp_id],
    Functor.map_comp, derivedHomologyMap_smul_id, Linear.comp_smul, Category.comp_id,
    ← cancel_epi e.inv, comp_zero, Linear.comp_smul]
  exact smul_eq_zero_of_smul_one_eq_zero _ _ hk

end DCAG.Koszul.PowerLift
