/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherentLocalVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalProperties.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorInvertibleScalar
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Homology
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents

/-!
# Local vanishing of a pseudo-coherent complex killed by a Koszul object

Let `R` be a commutative ring, `𝔭 ⊆ R` a prime ideal and `M` a pseudo-coherent object of `D(R)`.
Let `N(a₁, …, aᵣ)` be the object of `D(R)` built from `R[0]` by taking, for each `aᵢ`, a cone of
multiplication by `aᵢ` (a Koszul object). If every `aᵢ` lies in `𝔭` and
`M ⊗ᴸ_R N(a₁, …, aᵣ) = 0`, then every cohomology module of `M` vanishes at `𝔭`: each element of
`Hⁱ(M)` is killed by an element outside `𝔭`.

The proof descends the list. For a pseudo-coherent `C` and `a ∈ 𝔭`, a distinguished triangle
`C --a--> C ⟶ C' ⟶ C[1]` with `C'` vanishing at `𝔭` makes multiplication by `a` surjective on
`Hⁱ(C)_𝔭`, and then `Hⁱ(C)_𝔭 = 0` by Nakayama's lemma on the highest nonzero cohomology of the
pseudo-coherent complex `C ⊗_R R_𝔭` over the local ring `R_𝔭`.

## Main definitions

* `DCAG.PseudoCoherence.iteratedSmulCone`: the Koszul object `N(a₁, …, aᵣ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] DerivedCategory.homologyFunctor_linear

universe u

namespace DCAG.PseudoCoherence

/-! ### Koszul objects -/

section Koszul

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- **The Koszul object of a list of elements of `R`**: `R[0]` for the empty list, and a cone of
multiplication by `a` on the Koszul object of `l` for `a :: l`. -/
def iteratedSmulCone : List R → DerivedCategory (ModuleCat.{u} R)
  | [] => (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)
  | a :: l => (distinguished_cocone_triangle (a • 𝟙 (iteratedSmulCone l))).choose

/-- The distinguished triangle `N(l) ⟶ N(l) ⟶ N(a :: l) ⟶ N(l)[1]` defining a Koszul object. -/
theorem exists_distTriang_iteratedSmulCone_cons (a : R) (l : List R) :
    ∃ (g : iteratedSmulCone l ⟶ iteratedSmulCone (a :: l))
      (k : iteratedSmulCone (a :: l) ⟶ (iteratedSmulCone l)⟦(1 : ℤ)⟧),
      Triangle.mk (a • 𝟙 (iteratedSmulCone l)) g k ∈ distTriang _ :=
  (distinguished_cocone_triangle (a • 𝟙 (iteratedSmulCone l))).choose_spec

/-- **`R[0]` is perfect**: it is a complex of finite free modules in degree zero. -/
theorem isPerfect_singleFunctor_obj_self :
    DCAG.Perfect.IsPerfect
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) := by
  classical
  let P := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of R R)
  have hX : ∀ i : ℤ, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).symm
      exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Projective.of_equiv e.toLinearEquiv⟩
    · have : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨P, 0, 0, inferInstance, inferInstance, fun i => (hX i).1, fun i => (hX i).2,
    ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app _⟩⟩

/-- **Koszul objects are perfect.** -/
theorem isPerfect_iteratedSmulCone :
    ∀ l : List R, DCAG.Perfect.IsPerfect (iteratedSmulCone l)
  | [] => isPerfect_singleFunctor_obj_self
  | a :: l => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
    exact (DCAG.Perfect.isPerfect_of_distinguished _ hT).1 (isPerfect_iteratedSmulCone l)
      (isPerfect_iteratedSmulCone l)

/-- If `c` kills the composites `C ⟶ Z ⟶ Z` and `Z ⟶ C[1] ⟶ C[1]` through `c • 𝟙` in a
distinguished triangle `C ⟶ C' ⟶ Z ⟶ C[1]`, then `c * c` kills `Z`. -/
theorem mul_self_smul_id_eq_zero_of_distTriang_moduleCat (c : R)
    (T : Triangle (DerivedCategory (ModuleCat.{u} R))) (hT : T ∈ distTriang _)
    (h₂ : T.mor₂ ≫ (c • 𝟙 T.obj₃) = 0) (h₃ : T.mor₃ ≫ (c • 𝟙 (T.obj₁⟦(1 : ℤ)⟧)) = 0) :
    (c * c) • 𝟙 T.obj₃ = 0 := by
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ hT (c • 𝟙 T.obj₃) h₂
  rw [mul_smul]
  calc c • c • 𝟙 T.obj₃ = (c • 𝟙 T.obj₃) ≫ (c • 𝟙 T.obj₃) := by
        rw [Linear.smul_comp, Category.id_comp]
    _ = (T.mor₃ ≫ ψ) ≫ (c • 𝟙 T.obj₃) := by
        nth_rewrite 1 [hψ]
        rfl
    _ = 0 := by
        rw [Category.assoc, Linear.comp_smul, Category.comp_id, ← Category.id_comp ψ,
          ← Linear.smul_comp, ← Category.assoc, h₃, zero_comp]

/-- **Every member of the list kills a power of the Koszul object.** -/
theorem exists_pow_smul_id_iteratedSmulCone_eq_zero :
    ∀ (l : List R) (b : R), b ∈ l → ∃ N : ℕ, b ^ N • 𝟙 (iteratedSmulCone l) = 0
  | [], _, hb => absurd hb List.not_mem_nil
  | a :: l, b, hb => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
    have hcone : ∀ c : R, c • 𝟙 (iteratedSmulCone l) = 0 →
        (c * c) • 𝟙 (iteratedSmulCone (a :: l)) = 0 :=
      fun c hc => by
        refine mul_self_smul_id_eq_zero_of_distTriang_moduleCat c _ hT ?_ ?_
        · dsimp only [Triangle.mk_mor₂, Triangle.mk_obj₃]
          rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp g, ← Linear.smul_comp, hc,
            zero_comp]
        · dsimp only [Triangle.mk_mor₃, Triangle.mk_obj₁]
          have : c • 𝟙 ((iteratedSmulCone l)⟦(1 : ℤ)⟧) =
              (shiftFunctor _ (1 : ℤ)).map (c • 𝟙 (iteratedSmulCone l)) := by
            rw [Functor.map_smul, CategoryTheory.Functor.map_id]
          rw [this, hc, Functor.map_zero, comp_zero]
    rcases List.mem_cons.1 hb with rfl | hb
    · refine ⟨2, ?_⟩
      rw [pow_two]
      refine mul_self_smul_id_eq_zero_of_distTriang_moduleCat b _ hT ?_ ?_
      · dsimp only [Triangle.mk_mor₂, Triangle.mk_obj₃]
        rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp g, ← Linear.smul_comp]
        exact comp_distTriang_mor_zero₁₂ _ hT
      · dsimp only [Triangle.mk_mor₃, Triangle.mk_obj₁]
        have : b • 𝟙 ((iteratedSmulCone l)⟦(1 : ℤ)⟧) =
            (shiftFunctor _ (1 : ℤ)).map (b • 𝟙 (iteratedSmulCone l)) := by
          rw [Functor.map_smul, CategoryTheory.Functor.map_id]
        rw [this]
        exact comp_distTriang_mor_zero₃₁ _ hT
    · obtain ⟨N, hN⟩ := exists_pow_smul_id_iteratedSmulCone_eq_zero l b hb
      exact ⟨2 * N, by rw [two_mul, pow_add]; exact hcone _ hN⟩

/-- Every member of the list kills a power of every cohomology module of the Koszul object. -/
theorem exists_pow_smul_homology_iteratedSmulCone_eq_zero (l : List R) (b : R) (hb : b ∈ l) :
    ∃ N : ℕ, ∀ (i : ℤ)
      (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (iteratedSmulCone l)),
      b ^ N • z = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_smul_id_iteratedSmulCone_eq_zero l b hb
  refine ⟨N, fun i z => ?_⟩
  have h0 : (b ^ N) • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (iteratedSmulCone l)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, hN, Functor.map_zero]
  exact congrArg (fun f => f.hom z) h0

/-- Tensoring the defining triangle of `N(a :: l)` with `M` on the left gives a triangle of
multiplication by `a` on `M ⊗ᴸ N(l)`. -/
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
    exact (congrArg (fun z => _ ≫ z) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      (Category.comp_id _)

end Koszul

end DCAG.PseudoCoherence

end
