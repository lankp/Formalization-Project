/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapMate
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.SingleDegreeFibreOverField
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars

/-!
# Pseudo-coherent complexes over a local ring with one-dimensional fibre

Let $R$ be a local ring, $\varphi \colon R \to L$ a local homomorphism to a field and $M$ a
pseudo-coherent complex of $R$-modules with $M \otimes^{\mathbf{L}}_R L \cong L[-i]$. By the minimal
free representative of $M$ ([Stacks, Tag 0BCC]), $M \cong R[-i]$.

## Main results

* `DerivedCategory.nonempty_iso_single_of_extendScalars_field`: the isomorphism $M \cong R[-i]$.

## References

* [Stacks, Tag 0BCC]
-/

public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open RingTheory.TorIndependence
  (totalDerivedExtensionScalarsCompOfEq totalDerivedExtensionScalarsIsoMapDerivedCategory)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DerivedCategory

/-- The dimensions of the cohomology of a complex of vector spaces do not change under an extension
of the field. -/
theorem finrank_homology_extendScalars_field {k l : Type u} [Field k] [Field l] (φ : k →+* l)
    (M : DerivedCategory (ModuleCat.{u} k)) (i : ℤ)
    [Module.Finite k ((homologyFunctor (ModuleCat.{u} k) i).obj M)] :
    Module.finrank l ((homologyFunctor (ModuleCat.{u} l) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj M)) =
      Module.finrank k ((homologyFunctor (ModuleCat.{u} k) i).obj M) := by
  let G := ModuleCat.extendScalars.{u, u, u} φ
  have hflat : φ.Flat := by
    let := φ.toAlgebra
    exact inferInstanceAs (Module.Flat k l)
  have : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : PreservesFiniteColimits G := ModuleCat.extendScalars_preservesFiniteColimits φ
  let e := (homologyFunctor _ i).mapIso
      ((totalDerivedExtensionScalarsIsoMapDerivedCategory φ G (Iso.refl _)).app M) ≪≫
    (G.mapDerivedCategoryHomologyIso i).app M
  exact e.toLinearEquiv.finrank_eq.trans
    (DCAG.Perfect.finrank_extendScalars_of_field.{u, u} φ _)

private theorem isZero_homology_singleFunctor {R : Type u} [CommRing R] (N : ModuleCat.{u} R)
    {i j : ℤ} (hj : j ≠ i) : IsZero ((homologyFunctor (ModuleCat.{u} R) j).obj
      ((singleFunctor (ModuleCat.{u} R) i).obj N)) := by
  obtain hj | hj := lt_or_gt_of_ne hj
  · exact isZero_of_isGE _ i j hj
  · exact isZero_of_isLE _ i j hj

/-- A complex with one nonzero term $P^i$ is $P^i[-i]$ in the derived category. -/
private theorem nonempty_iso_singleFunctor_of_isZero {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) {i : ℤ} (hzero : ∀ j, j ≠ i → IsZero (P.X j)) :
    Nonempty (Q.obj P ≅ (singleFunctor (ModuleCat.{u} R) i).obj (P.X i)) := by
  have : P.IsStrictlyGE i := (P.isStrictlyGE_iff i).2 fun j hj ↦ hzero j hj.ne
  have : P.IsStrictlyLE i := (P.isStrictlyLE_iff i).2 fun j hj ↦ hzero j hj.ne'
  obtain ⟨N, ⟨eN⟩⟩ := P.exists_iso_single i
  let eN' : P.X i ≅ N := (HomologicalComplex.eval _ _ i).mapIso eN ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N
  exact ⟨Q.mapIso eN ≪≫ (singleFunctorIsoCompQ _ i).symm.app N ≪≫
    (singleFunctor _ i).mapIso eN'.symm⟩

/-- Let $\varphi \colon R \to L$ be a local homomorphism from a local ring to a field and $M$ a
pseudo-coherent complex of $R$-modules. If $M \otimes^{\mathbf{L}}_R L \cong L[-i]$, then
$M \cong R[-i]$. -/
theorem nonempty_iso_single_of_extendScalars_field {R L : Type u} [CommRing R] [IsLocalRing R]
    [Field L] (φ : R →+* L) [IsLocalHom φ] {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : DCAG.PseudoCoherence.IsPseudoCoherent M) (i : ℤ)
    (e : (totalDerivedExtensionScalars.{u, u, u} φ).functor.obj M ≅
      (singleFunctor (ModuleCat.{u} L) i).obj (ModuleCat.of L L)) :
    Nonempty (M ≅ (singleFunctor (ModuleCat.{u} R) i).obj (ModuleCat.of R R)) := by
  obtain ⟨hfin, -, -, P, -, ⟨hP, ⟨eP⟩⟩, -⟩ :=
    DCAG.Perfect.exists_unique_boundedAbove_free_complex_representing.{u, u} M hM
  let ι := IsLocalRing.ResidueField.lift φ
  have hdim (j : ℤ) := finrank_homology_extendScalars_field ι
    ((totalDerivedExtensionScalars.{u, u, u} (IsLocalRing.residue R)).functor.obj M) j
  let c : (totalDerivedExtensionScalars.{u, u, u} ι).functor.obj
      ((totalDerivedExtensionScalars.{u, u, u} (IsLocalRing.residue R)).functor.obj M) ≅ _ :=
    (totalDerivedExtensionScalarsCompOfEq (IsLocalRing.residue R) ι φ
      (IsLocalRing.ResidueField.lift_comp_residue φ)).app M ≪≫ e
  have hzero (j : ℤ) (hj : j ≠ i) : IsZero (P.X j) := by
    obtain ⟨p⟩ := hP j
    have := ModuleCat.subsingleton_of_isZero
      ((isZero_homology_singleFunctor _ hj).of_iso ((homologyFunctor _ j).mapIso c))
    have hd := Module.finrank_zero_of_subsingleton (R := L)
      (M := (homologyFunctor (ModuleCat.{u} L) j).obj
        ((totalDerivedExtensionScalars.{u, u, u} ι).functor.obj
          ((totalDerivedExtensionScalars.{u, u, u} (IsLocalRing.residue R)).functor.obj M)))
    rw [← hdim j, hd] at p
    exact (ModuleCat.isZero_of_subsingleton _).of_iso p
  have hone : Nonempty (P.X i ≅ ModuleCat.of R R) := by
    obtain ⟨p⟩ := hP i
    have hd := ((homologyFunctor _ i).mapIso c ≪≫
      (singleFunctorCompHomologyFunctorIso _ i).app _).toLinearEquiv.finrank_eq.trans
        (Module.finrank_self L)
    rw [← hdim i, hd] at p
    exact ⟨p ≪≫ (ULift.moduleEquiv.trans (LinearEquiv.funUnique (Fin 1) R R)).toModuleIso⟩
  obtain ⟨p⟩ := nonempty_iso_singleFunctor_of_isZero P hzero
  exact ⟨eP.symm ≪≫ p ≪≫ (singleFunctor _ i).mapIso hone.some⟩

end DerivedCategory
