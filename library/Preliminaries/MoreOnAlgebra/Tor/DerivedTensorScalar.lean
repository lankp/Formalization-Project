/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorInvertibleScalar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# Scalars and the derived tensor product

For `K, L ∈ D(A)`, an element of the commutative ring `A` acts on the canonical derived tensor
product `K ⊗ᴸ_A L` as it acts on either factor. In the second variable this is read on K-flat
representatives; the first follows by the symmetry.

## Main results

* `DCAG.DerivedTensor.map_smul_id_right`, `DCAG.DerivedTensor.map_smul_id_left`.

## References

* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor

universe u

namespace DCAG.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

/-- The tensor product of the identity of `P` with `a • 𝟙 Q` is `a • 𝟙 (P ⊗ Q)`. -/
private lemma tensorHom_id_smul_id (P Q : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) :
    HomologicalComplex.tensorHom (𝟙 P) (a • 𝟙 Q) = a • 𝟙 (MonoidalCategory.tensorObj P Q) := by
  ext1 n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [curriedTensor_obj_obj, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    HomologicalComplex.smul_f_apply, curriedTensor_obj_map,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]
  exact (Category.comp_id _).symm

/-- Multiplication by `a` on `L` induces multiplication by `a` on `K ⊗ᴸ_A L`. -/
theorem map_smul_id_right [HasDerivedCategory (ModuleCat.{u} A)]
    (K L : DerivedCategory (ModuleCat.{u} A)) (a : A) :
    ((canonicalDerivedTensorProductFunctor A).obj K).map (a • 𝟙 L) =
      a • 𝟙 (((canonicalDerivedTensorProductFunctor A).obj K).obj L) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative K
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative L
  let T := canonicalDerivedTensorProduct A
  change (T.tensor.obj K).map (a • 𝟙 L) = a • 𝟙 ((T.tensor.obj K).obj L)
  have hPQ : (T.tensor.obj (DerivedCategory.Q.obj P)).map
      (a • 𝟙 (DerivedCategory.Q.obj Q)) =
        a • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj Q)) := by
    have h := T.comparison_naturality (𝟙 P) (a • 𝟙 Q) hP hP hQ hQ
    simp only [Functor.map_smul, DerivedCategory.Q.map_id, T.tensor.map_id, NatTrans.id_app,
      Category.id_comp] at h
    rw [← cancel_mono (T.comparison P Q hP hQ).hom, h]
    rw [tensorHom_id_smul_id, Functor.map_smul, DerivedCategory.Q.map_id]
    simp
  have hQ' : (T.tensor.obj (DerivedCategory.Q.obj P)).map (a • 𝟙 L) =
      a • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj L) := by
    rw [← cancel_epi ((T.tensor.obj (DerivedCategory.Q.obj P)).map eQ.hom),
      ← Functor.map_comp]
    simp only [Linear.comp_smul, Category.comp_id]
    rw [show a • eQ.hom = (a • 𝟙 _) ≫ eQ.hom by simp, Functor.map_comp, hPQ]
    simp
  have hnat := (T.tensor.map eP.hom).naturality (a • 𝟙 L)
  rw [← cancel_epi ((T.tensor.mapIso eP).app L).hom]
  dsimp
  rw [← hnat, hQ']
  simp

/-- Multiplication by `a` on `K` induces multiplication by `a` on `K ⊗ᴸ_A L`. -/
theorem map_smul_id_left (K L : DerivedCategory (ModuleCat.{u} A)) (a : A) :
    ((canonicalDerivedTensorProductFunctor A).map (a • 𝟙 K)).app L =
      a • 𝟙 (((canonicalDerivedTensorProductFunctor A).obj K).obj L) := by
  have hnat := NatTrans.congr_app
    ((derivedTensorProductKoszulBraiding A).iso.hom.naturality (a • 𝟙 K)) L
  simp only [NatTrans.comp_app] at hnat
  rw [show ((canonicalDerivedTensorProductFunctor A).flip.map (a • 𝟙 K)).app L =
      ((canonicalDerivedTensorProductFunctor A).obj L).map (a • 𝟙 K) from rfl,
    map_smul_id_right A L K a] at hnat
  refine (cancel_mono (((derivedTensorProductKoszulBraiding A).iso.hom.app K).app L)).mp ?_
  rw [hnat]
  simp

end DCAG.DerivedTensor
