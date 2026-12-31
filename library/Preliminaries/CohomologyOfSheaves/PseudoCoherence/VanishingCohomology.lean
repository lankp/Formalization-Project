/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedAbove.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/ApproximationTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation

/-!
# Pseudo-coherence and vanishing of cohomology in high degrees

An object of the derived category of modules on a ringed space without cohomology in degrees `≥ m`
is `m`-pseudo-coherent. Conversely, the cohomology of an `m`-pseudo-coherent object vanishes in high
degrees near every point.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_isZero_homology_ge`: the first statement.
* `AlgebraicGeometry.RingedSpace.exists_isZero_homology_gt_derivedRestrict`: the second.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_approximation`: the target of an
  approximation by an `m`-pseudo-coherent object is `m`-pseudo-coherent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- A complex without cohomology in degrees `≥ m` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_of_isZero_homology_ge
    (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    (h : ∀ j : ℤ, m ≤ j → IsZero (E.homology j)) : IsPseudoCoherentComplexFrom E m := by
  intro x
  obtain ⟨P, hP⟩ := HasZeroObject.zero
    (C := CochainComplex (OXMod.{u, u} (X.restrict (⊤ : Opens X.carrier).isOpenEmbedding)) ℤ)
  have hE (j : ℤ) (hj : m ≤ j) := isZero_homology_restrictComplex E ⊤ j (h j hj)
  exact ⟨⊤, trivial, P,
    isStrictlyPerfect_of_forall_isZero fun i ↦ (HomologicalComplex.eval _ _ i).map_isZero hP, 0,
    fun j hj ↦ ((HomologicalComplex.homologyFunctor _ _ j).map_isZero hP).isIso (hE j hj.le) _,
    (hE m le_rfl).epi _⟩

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- An object of the derived category without cohomology in degrees `≥ m` is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_isZero_homology_ge
    (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ)
    (h : ∀ j : ℤ, m ≤ j → IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj E)) :
    IsPseudoCoherentFrom E m :=
  ⟨DerivedCategory.Q.objPreimage E,
    isPseudoCoherentComplexFrom_of_isZero_homology_ge _ m fun j hj ↦ (h j hj).of_iso
      (((DerivedCategory.homologyFunctorFactors _ j).app _).symm ≪≫
        (DerivedCategory.homologyFunctor _ j).mapIso (DerivedCategory.Q.objObjPreimageIso E)),
    ⟨DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- Let `φ : A ⟶ B` be a morphism in the derived category which is an isomorphism on cohomology in
degrees above `m` and an epimorphism in degree `m`. If `A` is `m`-pseudo-coherent, then so is
`B`. -/
theorem isPseudoCoherentFrom_of_approximation (m : ℤ)
    {A B : DerivedCategory (OXMod.{u, u} X)} (hA : IsPseudoCoherentFrom A m) (φ : A ⟶ B)
    (hiso : ∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map φ))
    (hepi : Epi ((DerivedCategory.homologyFunctor _ m).map φ)) :
    IsPseudoCoherentFrom B m := by
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle φ
  have : C.IsLE (m - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation (Triangle.mk φ g h) hT m hiso hepi
  exact isPseudoCoherentFrom_obj₂_of_distinguished m (Triangle.mk φ g h) hT hA
    (isPseudoCoherentFrom_of_isZero_homology_ge _ m fun j hj ↦
      DerivedCategory.isZero_of_isLE C (m - 1) j (by lia))

/-- Let `E` be `m`-pseudo-coherent. Every point has an open neighbourhood `U` such that the
cohomology of `E|_U` vanishes in degrees above some integer. -/
theorem exists_isZero_homology_gt_derivedRestrict
    [∀ U : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) (hE : IsPseudoCoherentFrom E m)
    (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧ ∃ b : ℤ, ∀ j : ℤ, b < j →
      IsZero ((DerivedCategory.homologyFunctor
        (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) j).obj
          ((derivedRestrictModules X U).obj E)) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  obtain ⟨U, hxU, P, hP, α, hα, -⟩ := hK x
  obtain ⟨a, ha⟩ := hP.exists_forall_gt_isZero
  refine ⟨U, hxU, max a m, fun j hj ↦ ?_⟩
  have := hα j ((le_max_right a m).trans_lt hj)
  exact (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc j)
      (ha j ((le_max_left a m).trans_lt hj))).of_iso
    ((DerivedCategory.homologyFunctor _ j).mapIso
        ((derivedRestrictModules X U).mapIso e.symm ≪≫ derivedRestrictModulesObjQIso X U K) ≪≫
      (DerivedCategory.homologyFunctorFactors _ j).app (restrictComplex K U) ≪≫
      (asIso (HomologicalComplex.homologyMap α j)).symm)

end AlgebraicGeometry.RingedSpace

end
