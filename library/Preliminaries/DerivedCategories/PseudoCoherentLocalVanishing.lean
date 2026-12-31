/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherentLocalVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalProperties.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalar
public import Preliminaries.DerivedCategories.ConeOfScalar
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Homology
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents

/-!
# Koszul objects

For elements `a₁, …, aᵣ` of a commutative ring `R` the Koszul object `N(a₁, …, aᵣ)` of `D(R)` is
built from `R` by taking successive cones of the multiplications by the `aᵢ`.

## Main definitions

* `DCAG.PseudoCoherence.iteratedSmulCone`: the Koszul object `N(a₁, …, aᵣ)`.

## Main results

* `DCAG.PseudoCoherence.isPerfect_iteratedSmulCone`: it is perfect.
* `DCAG.PseudoCoherence.exists_pow_smul_id_iteratedSmulCone_eq_zero`: a power of each `aᵢ`
  annihilates it.
* `DCAG.PseudoCoherence.exists_distTriang_tensor_iteratedSmulCone_cons`: the object `M ⊗ᴸ N(a, l)`
  is a cone of the multiplication by `a` on `M ⊗ᴸ N(l)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] DerivedCategory.homologyFunctor_linear

universe u

namespace DCAG.PseudoCoherence

/-! ### Koszul objects -/

section Koszul

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- The Koszul object of a list of elements of `R`: it is `R` in degree `0` for the empty list, and
a cone of the multiplication by `a` on the Koszul object of `l` for the list `a :: l`. -/
def iteratedSmulCone : List R → DerivedCategory (ModuleCat.{u} R)
  | [] => (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)
  | a :: l => (distinguished_cocone_triangle (a • 𝟙 (iteratedSmulCone l))).choose

/-- The distinguished triangle `N(l) ⟶ N(l) ⟶ N(a :: l) ⟶ N(l)⟦1⟧` whose first morphism is the
multiplication by `a`. -/
theorem exists_distTriang_iteratedSmulCone_cons (a : R) (l : List R) :
    ∃ (g : iteratedSmulCone l ⟶ iteratedSmulCone (a :: l))
      (k : iteratedSmulCone (a :: l) ⟶ (iteratedSmulCone l)⟦(1 : ℤ)⟧),
      Triangle.mk (a • 𝟙 (iteratedSmulCone l)) g k ∈ distTriang _ :=
  (distinguished_cocone_triangle (a • 𝟙 (iteratedSmulCone l))).choose_spec

/-- The module `R` in degree `0` is a perfect object of `D(R)`. -/
theorem isPerfect_singleFunctor_obj_self :
    DCAG.Perfect.IsPerfect
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) := by
  let P := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of R R)
  have hX : ∀ i : ℤ, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).symm
      exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Projective.of_equiv e.toLinearEquiv⟩
    · have : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨P, 0, 0, inferInstance, inferInstance, fun i ↦ (hX i).1, fun i ↦ (hX i).2,
    ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app _⟩⟩

/-- The Koszul objects are perfect. -/
theorem isPerfect_iteratedSmulCone :
    ∀ l : List R, DCAG.Perfect.IsPerfect (iteratedSmulCone l)
  | [] => isPerfect_singleFunctor_obj_self
  | a :: l => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
    exact (DCAG.Perfect.isPerfect_of_distinguished _ hT).1 (isPerfect_iteratedSmulCone l)
      (isPerfect_iteratedSmulCone l)

/-- A power of each element of the list annihilates the Koszul object. -/
theorem exists_pow_smul_id_iteratedSmulCone_eq_zero :
    ∀ (l : List R) (b : R), b ∈ l → ∃ N : ℕ, b ^ N • 𝟙 (iteratedSmulCone l) = 0
  | [], _, hb => absurd hb List.not_mem_nil
  | a :: l, b, hb => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨2, sq_smul_id_eq_zero_of_cone_smul_id b g k hT⟩
    · have ih := exists_pow_smul_id_iteratedSmulCone_eq_zero l b hb
      exact exists_pow_smul_id_eq_zero_of_distTriang b _ hT ih ih

/-- A power of each element of the list annihilates the cohomology of the Koszul object. -/
theorem exists_pow_smul_homology_iteratedSmulCone_eq_zero (l : List R) (b : R) (hb : b ∈ l) :
    ∃ N : ℕ, ∀ (i : ℤ)
      (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (iteratedSmulCone l)),
      b ^ N • z = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_smul_id_iteratedSmulCone_eq_zero l b hb
  refine ⟨N, fun i z ↦ ?_⟩
  have h0 : (b ^ N) • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (iteratedSmulCone l)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, hN, Functor.map_zero]
  exact congrArg (fun f ↦ f.hom z) h0

/-- The distinguished triangle `M ⊗ᴸ N(l) ⟶ M ⊗ᴸ N(l) ⟶ M ⊗ᴸ N(a :: l) ⟶ (M ⊗ᴸ N(l))⟦1⟧` whose first
morphism is the multiplication by `a`. -/
theorem exists_distTriang_tensor_iteratedSmulCone_cons (M : DerivedCategory (ModuleCat.{u} R))
    (a : R) (l : List R) :
    let F := (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor R).obj M
    ∃ (g : F.obj (iteratedSmulCone l) ⟶ F.obj (iteratedSmulCone (a :: l)))
      (k : F.obj (iteratedSmulCone (a :: l)) ⟶ (F.obj (iteratedSmulCone l))⟦(1 : ℤ)⟧),
      Triangle.mk (a • 𝟙 (F.obj (iteratedSmulCone l))) g k ∈ distTriang _ := by
  intro F
  obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
  refine ⟨F.map g, F.map k ≫ (F.commShiftIso (1 : ℤ)).hom.app _,
    isomorphic_distinguished _ (F.map_distinguished _ hT) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans
      ((DCAG.DerivedTensor.map_smul_id_right R M _ a).symm.trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine Eq.trans ?_ (Category.id_comp _).symm
    exact (congrArg (fun z ↦ _ ≫ z) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)

end Koszul

end DCAG.PseudoCoherence

end
