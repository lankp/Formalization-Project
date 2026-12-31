/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.ShiftedRegularHom
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence

/-!
# Homomorphisms out of a finite sum of shifted regular graded modules

For a right graded module `N` over a sheaf of graded algebras `A` and global sections `s_j` of
`N` of degrees `e_j`, the homomorphism `⨁_j A(-e_j) ⟶ N` attached to them is an epimorphism if
and only if every homogeneous section of `N` is locally a combination `∑ s_j · c_j`.

## Main definitions

* `SheafOfModules.GradedModule.shiftedRegularSumHom`: the homomorphism `⨁_j A(-e_j) ⟶ N`.

## Main results

* `SheafOfModules.GradedModule.epi_iff_forall_epi_app`: epimorphisms of graded modules are the
  homomorphisms that are epimorphisms in each degree.
* `SheafOfModules.GradedModule.epi_shiftedRegularSumHom_iff`: the criterion.

## Implementation notes

The finite biproducts of graded modules are those of AxiomMath's abelian category of graded
modules, and "epimorphism if and only if locally surjective" for sheaves of modules is
`DCAG.SheafOfModules.EpiMono.epi_iff_isLocallySurjective`.

## Tags

graded module, epimorphism, sheaf of modules
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace SheafOfModules.GradedModule

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {A : GradedAlgebra.{u, u} R} (N : GradedModule.{u, u, u} A)
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A homomorphism of graded modules with epimorphic homogeneous components is an
epimorphism. -/
theorem epi_of_epi_app {N N' : GradedModule.{u, u, u} A} (f : N ⟶ N')
    (h : ∀ n, Epi (f.app n)) : Epi f :=
  ⟨fun _ _ hgg' ↦ Hom.ext fun n ↦
    (cancel_epi (f.app n)).1 (congrArg (fun φ : N ⟶ _ ↦ φ.app n) hgg')⟩

/-- A homomorphism of graded modules is an epimorphism if and only if its homogeneous
components are. -/
theorem epi_iff_forall_epi_app {N N' : GradedModule.{u, u, u} A} (f : N ⟶ N') :
    Epi f ↔ ∀ n, Epi (f.app n) := by
  refine ⟨fun _ n ↦ ?_, epi_of_epi_app f⟩
  exact (pieceFunctor A n).map_epi f

variable {n : ℕ} {e : Fin n → ℤ} (s : ∀ j, (N.piece (e j)).sections)

/-- The homomorphism `⨁_j A(-e_j) ⟶ N` attached to global sections `s_j` of `N` of degrees
`e_j`. -/
noncomputable def shiftedRegularSumHom :
    (⨁ fun j ↦ (regularModule A).shift (-e j)) ⟶ N :=
  biproduct.desc fun j ↦ shiftedRegularHom N (s j)

/-- On sections, `shiftedRegularSumHom` sends `y` to `∑ s_j · y_j`, where `y_j` is the `j`-th
coordinate of `y`. -/
theorem shiftedRegularSumHom_app_apply (k : ℤ) (U : Cᵒᵖ)
    (y : ((⨁ fun j ↦ (regularModule A).shift (-e j)).piece k).val.obj U) :
    ((shiftedRegularSumHom N s).app k).val.app U y =
      ∑ j, shiftedRegularHomApp N (s j) k U
        (((biproduct.π (fun j ↦ (regularModule A).shift (-e j)) j).app k).val.app U y) := by
  have h : (shiftedRegularSumHom N s).app k =
      ∑ j, (biproduct.π (fun j ↦ (regularModule A).shift (-e j)) j).app k ≫
        (shiftedRegularHom N (s j)).app k := by
    rw [shiftedRegularSumHom, biproduct.desc_eq]
    exact ((pieceFunctor A k).map_sum _ _).trans (Finset.sum_congr rfl fun j _ ↦ rfl)
  rw [h]
  exact SheafOfModules.sum_val_app_apply ..

/-- On the `j`-th summand, `shiftedRegularSumHom` is `a ↦ s_j · a`. -/
theorem shiftedRegularSumHom_app_ι_apply (k : ℤ) (U : Cᵒᵖ) (j : Fin n)
    (c : (A.piece (k + -e j)).val.obj U) :
    ((shiftedRegularSumHom N s).app k).val.app U
        (((biproduct.ι (fun j ↦ (regularModule A).shift (-e j)) j).app k).val.app U c) =
      shiftedRegularHomApp N (s j) k U c := by
  have h : biproduct.ι (fun j ↦ (regularModule A).shift (-e j)) j ≫ shiftedRegularSumHom N s =
      shiftedRegularHom N (s j) := biproduct.ι_desc _ _
  exact (congrArg (fun φ : (regularModule A).shift (-e j) ⟶ N ↦ (φ.app k).val.app U c) h).trans
    (shiftedRegularHom_app_apply N (s j) k U c)

/-- The sections in the image of `shiftedRegularSumHom` are the combinations `∑ s_j · c_j`. -/
theorem exists_shiftedRegularSumHom_app_eq_iff (k : ℤ) (U : Cᵒᵖ) (z : (N.piece k).val.obj U) :
    (∃ y, ((shiftedRegularSumHom N s).app k).val.app U y = z) ↔
      ∃ c : ∀ j, (A.piece (k + -e j)).val.obj U,
        ∑ j, shiftedRegularHomApp N (s j) k U (c j) = z := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (shiftedRegularSumHom_app_apply N s k U y).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ j, ((biproduct.ι (fun j ↦ (regularModule A).shift (-e j)) j).app k).val.app U
      (c j), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ shiftedRegularSumHom_app_ι_apply N s k U j (c j)

/-- `shiftedRegularSumHom` is an epimorphism if and only if every homogeneous section of `N` is
locally a combination `∑ s_j · c_j`. -/
theorem epi_shiftedRegularSumHom_iff :
    Epi (shiftedRegularSumHom N s) ↔
      ∀ (k : ℤ) (V : C) (z : (N.piece k).val.obj (op V)), ∃ S ∈ J V,
        ∀ ⦃W : C⦄ (g : W ⟶ V), S g → ∃ c : ∀ j, (A.piece (k + -e j)).val.obj (op W),
          ∑ j, shiftedRegularHomApp N (s j) k (op W) (c j) = (N.piece k).val.map g.op z := by
  rw [epi_iff_forall_epi_app]
  refine forall_congr' fun k ↦ ?_
  rw [DCAG.SheafOfModules.EpiMono.epi_iff_isLocallySurjective]
  constructor
  · intro h V z
    refine ⟨_, h.imageSieve_mem z, fun W g hg ↦ ?_⟩
    exact (exists_shiftedRegularSumHom_app_eq_iff N s k (op W) _).mp hg
  · intro h
    refine ⟨fun {V} z ↦ ?_⟩
    obtain ⟨S, hS, hSc⟩ := h V z
    exact J.superset_covering (fun W g hg ↦
      (exists_shiftedRegularSumHom_app_eq_iff N s k (op W) _).mpr (hSc g hg)) hS

end SheafOfModules.GradedModule
