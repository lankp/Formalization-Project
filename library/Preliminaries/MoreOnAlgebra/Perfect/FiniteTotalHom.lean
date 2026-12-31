/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.Linear
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Triangulated.FiniteTotalHom
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteComplexEulerCharacteristic
public import Preliminaries.MoreOnAlgebra.Perfect.ProjectiveDimension

/-!
# The total Ext module over a regular ring

Let `R` be a Noetherian ring and let `M` and `N` be isomorphic to bounded complexes `P` and `Q` of
finite projective `R`-modules.  Every morphism `M ⟶ N⟦n⟧` of the derived category is given by a
morphism of complexes `P ⟶ Q⟦n⟧`, that is by finitely many morphisms `Pⁱ ⟶ Qⁱ⁺ⁿ` of finite modules.
Hence $\operatorname{Ext}^n_R(M, N)$ is a finite `R`-module, and it is zero for all but finitely
many `n`.  Over a regular ring of finite Krull dimension this applies to all complexes with bounded
and finite cohomology.

## Main results

* `CochainComplex.finite_hom_of_isStrictlyGE_of_isStrictlyLE`: the module of morphisms of complexes
  is finite.
* `DCAG.Perfect.finiteTotalHom_of_isPerfect`: the statement for `M` and `N` perfect.
* `DCAG.Perfect.finite_directSum_hom_of_isRegularRing`: over a regular ring of finite
  Krull dimension, the module $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is finite.
-/

@[expose] public section

open CategoryTheory DerivedCategory

universe u

variable {R : Type u} [CommRing R]

/-- Over a Noetherian ring, the morphisms between complexes of finite modules form a finite module
if the source is bounded: a morphism is a family of finitely many linear maps. -/
lemma CochainComplex.finite_hom_of_isStrictlyGE_of_isStrictlyLE [IsNoetherianRing R]
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Finite R (L.X i)] : Module.Finite R (P ⟶ L) := by
  let φ : (P ⟶ L) →ₗ[R] ∀ i : Finset.Icc a b, (P.X i →ₗ[R] L.X i) :=
    { toFun f i := (f.f i).hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine Module.Finite.of_injective φ fun f g h ↦ HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : i ∈ Finset.Icc a b
  · exact ModuleCat.hom_ext (congrFun h ⟨i, hi⟩)
  · rw [← Finset.mem_coe, Finset.coe_Icc] at hi
    exact (CochainComplex.isZero_X_of_notMem_Icc P a b hi).eq_of_src _ _

namespace DCAG.Perfect

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Morphisms of complexes `P ⟶ L⟦n⟧` as morphisms `P ⟶ L⟦n⟧` of the derived category. -/
noncomputable def homShiftLinearMap (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (P ⟶ L⟦n⟧) →ₗ[R] (Q.obj P ⟶ (Q.obj L)⟦n⟧) :=
  Linear.rightComp R _ ((Q.commShiftIso n).hom.app L) ∘ₗ Q.mapLinearMap R

/-- If `P` is a bounded complex of projective modules, every morphism `P ⟶ L⟦n⟧` of the derived
category is given by a morphism of complexes. -/
lemma homShiftLinearMap_surjective (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    [P.IsKProjective] : Function.Surjective (homShiftLinearMap P L n) := fun f ↦ by
  obtain ⟨g, hg⟩ := CochainComplex.IsKProjective.Q_map_surjective P (L⟦n⟧)
    (f ≫ (Q.commShiftIso n).inv.app L)
  exact ⟨g, (congrArg (· ≫ (Q.commShiftIso n).hom.app L) hg).trans (by simp)⟩

variable {M N : DerivedCategory (ModuleCat.{u} R)}

/-- For perfect complexes `M` and `N` over a Noetherian ring, the modules `M ⟶ N⟦n⟧` are finite, and
zero for all but finitely many `n`. -/
theorem finiteTotalHom_of_isPerfect [IsNoetherianRing R] (hM : IsPerfect M) (hN : IsPerfect N) :
    ObjectProperty.finiteTotalHom R N M := by
  obtain ⟨P, a, b, _, _, _, _, ⟨e⟩⟩ := hM
  obtain ⟨L, a', b', _, _, _, _, ⟨e'⟩⟩ := hN
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  have φ (n : ℤ) : ∃ φ : (P ⟶ L⟦n⟧) →ₗ[R] (M ⟶ N⟦n⟧), Function.Surjective φ :=
    let c := Linear.homCongr R e.symm ((shiftFunctor _ n).mapIso e'.symm)
    ⟨c.toLinearMap ∘ₗ homShiftLinearMap P L n,
      c.surjective.comp (homShiftLinearMap_surjective P L n)⟩
  refine ⟨fun n ↦ ?_, (Set.finite_Icc (a' - b) (b' - a)).subset fun n hn ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := φ n
    have (i : ℤ) : Module.Finite R ((L⟦n⟧).X i) := inferInstanceAs (Module.Finite R (L.X (i + n)))
    have := CochainComplex.finite_hom_of_isStrictlyGE_of_isStrictlyLE P (L⟦n⟧) a b
    exact Module.Finite.of_surjective φ hφ
  · obtain ⟨φ, hφ⟩ := φ n
    by_contra h
    have : Subsingleton (P ⟶ L⟦n⟧) := ⟨fun f g ↦ HomologicalComplex.hom_ext _ _ fun i ↦ ?_⟩
    · exact hn hφ.subsingleton
    by_cases hi : i ∈ Set.Icc a b
    · refine
        (CochainComplex.isZero_X_of_notMem_Icc L a' b' (i := i + n) fun h' ↦ h ?_).eq_of_tgt _ _
      rw [Set.mem_Icc] at hi h' ⊢
      lia
    · exact (CochainComplex.isZero_X_of_notMem_Icc P a b hi).eq_of_src _ _

/-- For complexes `M` and `N` with bounded and finite cohomology over a regular ring of finite Krull
dimension, the module $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is finite: such complexes are
isomorphic to bounded complexes of finite projective modules. -/
theorem finite_directSum_hom_of_isRegularRing [IsRegularRing R] (hR : ringKrullDim R ≠ ⊤)
    (hM : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M)
    (hN : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N) :
    Module.Finite R (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) :=
  ObjectProperty.finite_directSum_of_finiteTotalHom (finiteTotalHom_of_isPerfect
    (isPerfect_of_isRegularRing hR hM) (isPerfect_of_isRegularRing hR hN))

end DCAG.Perfect
