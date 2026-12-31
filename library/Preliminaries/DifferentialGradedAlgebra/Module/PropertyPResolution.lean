/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPResolution.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.ConnectingHom
public import Preliminaries.DifferentialGradedAlgebra.Module.Telescope

/-!
# Resolutions with property (P)

Every differential graded module `M` receives a quasi-isomorphism from a differential graded module
with property (P). The resolution is the union of a sequence `F₀ → F₁ → ⋯` over `M`: `F₀` has a
shift of the algebra for each homogeneous cocycle of `M`, and `Fᵢ₊₁` is the cone of a homomorphism
from a direct sum of shifts of the algebra to `Fᵢ` that kills the cocycles of `Fᵢ` with zero class
in the cohomology of `M`.

## Main results

* `DifferentialGradedModule.exists_propertyP_resolution`: every differential graded module has a
  resolution with property (P)

## References

* [Stacks Project, Tag 09KP](https://stacks.math.columbia.edu/tag/09KP)
-/

public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- For every homomorphism `f : X ⟶ M` there is a homomorphism from a direct sum of shifts of `A` to
`X` whose cone maps to `M` and in which the cocycles of `X` that `f` sends to coboundaries become
coboundaries. -/
private theorem exists_cone {X M : DifferentialGradedModule.{u, v, max v w} A} (f : X ⟶ M) :
    ∃ (ι : Type (max v w)) (k : ι → ℤ) (φ : directSumShifts A k ⟶ X) (g : coneModule φ ⟶ M),
      coneInclusion φ ≫ g = f ∧
      ∀ n, ∀ z ∈ X.grading n, X.d z = 0 → (∃ m ∈ M.grading (n - 1), M.d m = f.toFun z) →
        ∃ y ∈ (coneModule φ).grading (n - 1), (coneModule φ).d y = (coneInclusion φ).toFun z := by
  classical
  let ι := {c : ℤ × X.M // c.2 ∈ X.grading c.1 ∧ X.d c.2 = 0 ∧
    ∃ m ∈ M.grading (c.1 - 1), M.d m = f.toFun c.2}
  let k (c : ι) : ℤ := -c.1.1
  let φ : directSumShifts A k ⟶ X :=
    directSumShiftsDesc (fun c ↦ c.1.2) (fun c ↦ by rw [neg_neg]; exact c.2.1) (fun c ↦ c.2.2.1)
  have hφ (c : ι) : φ.toFun (DirectSum.of (fun _ : ι ↦ A.A) c 1) = c.1.2 :=
    directSumShiftsDesc_toFun_of_one _ _ _ c
  obtain ⟨H⟩ : Homotopic (φ ≫ f) 0 := homotopic_zero_of_directSumShifts _ fun c ↦ by
    obtain ⟨m, hm, hdm⟩ := c.2.2.2
    refine ⟨m, by rwa [neg_neg], hdm.trans ?_⟩
    exact (congrArg f.toFun (hφ c)).symm
  refine ⟨ι, k, φ, coneDesc φ f H, coneInclusion_coneDesc φ f H, fun n z hz hdz hm ↦ ?_⟩
  let c : ι := ⟨(n, z), hz, hdz, hm⟩
  refine ⟨((0 : X.M), DirectSum.of (fun _ : ι ↦ A.A) c 1), (mem_coneGrading _ _).mpr
    ⟨zero_mem _, ?_⟩, ?_⟩
  · have h := of_one_mem_directSumShifts_grading (A := A) (k := k) c
    rwa [show -k c = n - 1 + 1 by simp [k, c]] at h
  · refine (coneD_apply φ _).trans (Prod.ext ?_ ?_)
    · change X.d 0 + φ.toFun (DirectSum.of (fun _ : ι ↦ A.A) c 1) = z
      rw [map_zero, zero_add, hφ]
    · exact (congrArg Neg.neg (directSumShifts_d_of_one c)).trans neg_zero

/-- Every differential graded module `M` has a homomorphism from a direct sum of shifts of `A` whose
values include all homogeneous cocycles of `M`. -/
private theorem exists_directSumShifts (M : DifferentialGradedModule.{u, v, max v w} A) :
    ∃ (ι : Type (max v w)) (k : ι → ℤ) (f : directSumShifts A k ⟶ M), ∀ n, ∀ y ∈ M.grading n,
      M.d y = 0 →
      ∃ x ∈ (directSumShifts A k).grading n, (directSumShifts A k).d x = 0 ∧ f.toFun x = y := by
  classical
  let ι := {c : ℤ × M.M // c.2 ∈ M.grading c.1 ∧ M.d c.2 = 0}
  refine ⟨ι, fun c ↦ -c.1.1, directSumShiftsDesc (fun c ↦ c.1.2) (fun c ↦ by
    rw [neg_neg]; exact c.2.1) (fun c ↦ c.2.2),
    fun n y hy hdy ↦ ?_⟩
  let c : ι := ⟨(n, y), hy, hdy⟩
  refine ⟨DirectSum.of (fun _ : ι ↦ A.A) c 1, ?_, directSumShifts_d_of_one c,
    directSumShiftsDesc_toFun_of_one _ _ _ c⟩
  simpa only [neg_neg] using of_one_mem_directSumShifts_grading (A := A) (k := fun c : ι ↦ -c.1.1) c

/-- Let `M` receive a homomorphism from an exhaustive union of differential graded modules `Xᵢ`. It
is a quasi-isomorphism if every cocycle of `M` is the image of one of `X₀`, and every cocycle of
`Xᵢ` whose image is a boundary is a boundary in `Xᵢ₊₁`. -/
private theorem isQuasiIsomorphism_of_exhaustive {X : ℕ → DifferentialGradedModule.{u, v, w} A}
    {P M : DifferentialGradedModule.{u, v, w} A} {incl : ∀ i, X i ⟶ X (i + 1)} {ι : ∀ i, X i ⟶ P}
    (hι : ∀ i, Function.Injective (ι i).toFun)
    (hincl : ∀ i x, (ι (i + 1)).toFun ((incl i).toFun x) = (ι i).toFun x)
    (hexh : ∀ x : P.M, ∃ i y, (ι i).toFun y = x) (f : P ⟶ M)
    (h₀ : ∀ n, ∀ y ∈ M.grading n, M.d y = 0 → ∃ x ∈ (X 0).grading n, (X 0).d x = 0 ∧
      f.toFun ((ι 0).toFun x) = y)
    (h : ∀ i n, ∀ z ∈ (X i).grading n, (X i).d z = 0 →
      (∃ m ∈ M.grading (n - 1), M.d m = f.toFun ((ι i).toFun z)) →
        ∃ y ∈ (X (i + 1)).grading (n - 1), (X (i + 1)).d y = (incl i).toFun z) :
    IsQuasiIsomorphism f := by
  refine fun n ↦ ⟨fun y hy hdy ↦ ?_, fun x hx hdx hb ↦ ?_⟩
  · obtain ⟨x, hx, hdx, rfl⟩ := h₀ n y hy hdy
    exact ⟨_, (ι 0).map_grading n x hx,
      by rw [← (ι 0).toFun_d_apply, hdx, map_zero], 0, zero_mem _, by rw [map_zero, sub_self]⟩
  · obtain ⟨i, z, rfl⟩ := hexh x
    obtain ⟨y, hy, hdy⟩ := h i n z (Hom.mem_grading_of_injective (hι i) hx)
      (hι i (by rw [(ι i).toFun_d_apply, hdx, map_zero])) hb
    exact ⟨_, (ι (i + 1)).map_grading _ y hy, by rw [← (ι (i + 1)).toFun_d_apply, hdy, hincl]⟩

/-- Compatible homomorphisms from the terms of a telescope induce one from its colimit. -/
private theorem exists_telescopeDesc {X : ℕ → DifferentialGradedModule.{u, v, w} A}
    {M : DifferentialGradedModule.{u, v, w} A} (incl : ∀ i, X i ⟶ X (i + 1)) (g : ∀ i, X i ⟶ M)
    (h : ∀ i, incl i ≫ g (i + 1) = g i) :
    ∃ f : (telescopeMap incl).cokernelObj ⟶ M,
      ∀ i x, f.toFun ((toTelescopeCokernel incl i).toFun x) = (g i).toFun x := by
  have hα : telescopeMap incl ≫ directSumDesc g = 0 := directSum_hom_ext fun i ↦ by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (directSumInj_comp_directSumDesc _ i)).trans ?_)
    rw [Preadditive.sub_comp, Category.assoc, directSumInj_comp_directSumDesc]
    exact (congrArg _ ((congrArg _ (directSumInj_comp_directSumDesc _ (i + 1))).trans
      (h i))).trans ((sub_self _).trans Limits.comp_zero.symm)
  exact ⟨(telescopeMap incl).cokernelDesc _ hα, directSumDesc_toFun_of g⟩

/-- Every differential graded module receives a quasi-isomorphism from a differential graded module
with property (P). -/
@[stacks 09KP]
theorem exists_propertyP_resolution (M : DifferentialGradedModule.{u, v, max v w} A) :
    ∃ (P : DifferentialGradedModule.{u, v, max v w} A) (f : P ⟶ M),
      IsQuasiIsomorphism f ∧ Nonempty (PropertyPFiltration P) := by
  obtain ⟨ι₀, k₀, f₀, h₀⟩ := exists_directSumShifts M
  choose ι k φ g hg hd using fun X : DifferentialGradedModule.{u, v, max v w} A ↦
    exists_cone (X := X) (M := M)
  let s (i : ℕ) : Σ X : DifferentialGradedModule.{u, v, max v w} A, X ⟶ M :=
    Nat.rec ⟨directSumShifts A k₀, f₀⟩ (fun _ p ↦ ⟨coneModule (φ p.1 p.2), g p.1 p.2⟩) i
  let incl (i : ℕ) : (s i).1 ⟶ (s (i + 1)).1 := coneInclusion (φ (s i).1 (s i).2)
  have hadm (i : ℕ) : IsAdmissibleMono (incl i) :=
    (coneSplittings _).isAdmissibleShortExact.admissibleMono
  have hinj := toTelescopeCokernel_injective fun i ↦ (hadm i).injective
  obtain ⟨f, hf⟩ := exists_telescopeDesc incl (fun i ↦ (s i).2) fun _ ↦ hg _ _
  refine ⟨_, f, isQuasiIsomorphism_of_exhaustive hinj (toTelescopeCokernel_toFun_incl incl)
    (exists_toTelescopeCokernel_eq incl) f (by simp only [hf]; exact h₀) (fun i ↦
      by simpa only [hf] using hd _ (s i).2), ⟨{
      F := fun i ↦ (s i).1
      ι := toTelescopeCokernel incl
      injective := hinj
      incl := incl
      incl_comp := toTelescopeCokernel_toFun_incl incl
      admissible := hadm
      exhaustive := exists_toTelescopeCokernel_eq incl
      bottomIndex := ι₀
      bottomShift := k₀
      bottomMap := Hom.id (directSumShifts A k₀)
      bottom_bijective := Function.bijective_id
      quotientIndex := fun i ↦ ι _ (s i).2
      quotientShift := fun i j ↦ k _ (s i).2 j + 1
      quotientMap := fun i ↦ (directSumShiftsShift _ 1).comp (coneProjection (φ _ (s i).2))
      quotient_surjective := fun i y ↦ ⟨(0, y), rfl⟩
      quotient_ker := fun i ↦ Submodule.ext fun ⟨x, y⟩ ↦
        ⟨fun h ↦ ⟨x, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩ }⟩⟩

end DifferentialGradedModule
