/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal

/-!
# The derived tensor product of bounded above complexes of modules

## Main results

* `CochainComplex.DerivedTensor.exists_projective_isStrictlyLE_representative`: an object of
  `D^{≤ a}(R)` is represented by a complex of projective modules that is zero in degrees `> a`.
* `CochainComplex.DerivedTensor.kFlat_of_projective_isStrictlyLE`: a bounded above complex of
  projective modules is K-flat.
* `CochainComplex.DerivedTensor.isLE_of_kFlatComparison`: the derived tensor product of an object of
  `D^{≤ a}(R)` with one of `D^{≤ b}(R)` lies in `D^{≤ a + b}(R)`.

## References

* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v d

namespace CochainComplex.DerivedTensor

variable {R : Type u} [CommRing R]

/-- An object of `D^{≤ a}(R)` is represented by a complex of projective modules that is zero in
degrees `> a` ([Stacks, Tag 05T7]). -/
theorem exists_projective_isStrictlyLE_representative
    [HasDerivedCategory.{d} (ModuleCat.{max u v} R)]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a : ℤ) [K.IsLE a] :
    ∃ P : CochainComplex (ModuleCat.{max u v} R) ℤ,
      (∀ i, Projective (P.X i)) ∧ P.IsStrictlyLE a ∧
        Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  obtain ⟨L, e, hL⟩ := ‹K.IsLE a›
  let W : ObjectProperty (ModuleCat.{max u v} R) := fun X ↦ Projective X
  let : W.ContainsZero := ⟨ModuleCat.of R (Fin 0 → ULift.{v} R),
    ModuleCat.isZero_of_subsingleton _, inferInstance⟩
  obtain ⟨P, g, hq, hP, hPa⟩ := (CochainComplex.exists_quasiIso_prop W
    (fun X ↦ ⟨Projective.over X, inferInstance, Projective.π X, inferInstance⟩) a).2 L
  have := hq
  exact ⟨P, hP, hPa, ⟨e ≪≫ (asIso (DerivedCategory.Q.map g)).symm⟩⟩

/-- A bounded above complex of projective modules is K-flat ([Stacks, Tag 064K]). -/
theorem kFlat_of_projective_isStrictlyLE (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (a : ℤ)
    [P.IsStrictlyLE a] (hproj : ∀ i, Projective (P.X i)) : P.KFlat := by
  have (i : ℤ) : Module.Flat R (P.X i) := by
    have := hproj i
    infer_instance
  exact CochainComplex.KFlat.kFlat_of_flat P a

/-- Let `K` lie in `D^{≤ a}(R)` and `L` in `D^{≤ b}(R)`, and let `T` be an object of `D(R)` that is
isomorphic to `P ⊗ Q` for all K-flat complexes `P` and `Q` representing `K` and `L`. Then `T` lies
in `D^{≤ a + b}(R)`. -/
theorem isLE_of_kFlatComparison [HasDerivedCategory.{d} (ModuleCat.{max u v} R)]
    (T K L : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ) [K.IsLE a] [L.IsLE b]
    (comparison : ∀ P Q : CochainComplex (ModuleCat.{max u v} R) ℤ,
      (K ≅ DerivedCategory.Q.obj P) → (L ≅ DerivedCategory.Q.obj Q) → P.KFlat → Q.KFlat →
        Nonempty (T ≅ DerivedCategory.Q.obj (HomologicalComplex.tensorObj P Q))) :
    T.IsLE (a + b) := by
  obtain ⟨P, hP, hPa, ⟨eP⟩⟩ := exists_projective_isStrictlyLE_representative K a
  obtain ⟨Q, hQ, hQb, ⟨eQ⟩⟩ := exists_projective_isStrictlyLE_representative L b
  have := hPa
  have := hQb
  obtain ⟨e⟩ := comparison P Q eP eQ (kFlat_of_projective_isStrictlyLE P a hP)
    (kFlat_of_projective_isStrictlyLE Q b hQ)
  have := TotalTensorComplex.tensor_isStrictlyLE P Q a b
  have : (DerivedCategory.Q.obj (HomologicalComplex.tensorObj P Q)).IsLE (a + b) :=
    (DerivedCategory.isLE_Q_obj_iff _ _).2 inferInstance
  exact DerivedCategory.TStructure.t.isLE_of_iso e.symm (a + b)

end CochainComplex.DerivedTensor

end
