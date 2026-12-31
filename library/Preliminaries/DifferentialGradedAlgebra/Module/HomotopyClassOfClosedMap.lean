/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyClassOfClosedMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryClosedMaps
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyCategory
public import Preliminaries.Tags.StacksAttribute

/-!
# Homotopy classes of homomorphisms to a shift

A homomorphism `M ⟶ N[k]` of right differential graded `A`-modules is a closed homogeneous map
`M → N` of degree `k`. Two of them are homotopic if and only if their difference is a boundary.

## Main definitions

* `DifferentialGradedModule.homogeneousMapOfHomShift`: the homogeneous map of a homomorphism
  `M ⟶ N[k]`

## Main results

* `DifferentialGradedModule.exists_hom_shift_toHomotopyCategory_map_eq`: a morphism from `M` to
  `N[k]` in `K(A, d)` is the class of a homomorphism
* `DifferentialGradedModule.toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential`: two
  homomorphisms have the same class if and only if their difference is a boundary

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)
  {M N : DifferentialGradedModule A}

/-- A homomorphism of differential graded modules `M ⟶ N[k]`, read as a degree-`k` homogeneous
right `A`-linear map `M → N`. -/
def homogeneousMapOfHomShift {k : ℤ} (F : M ⟶ N.shift k) : HomogeneousMap A M N k :=
  ⟨F.toFun, ⟨fun i x hx ↦ F.map_grading i x hx, fun a x ↦ F.map_smul x a⟩⟩

/-- The homogeneous map read off a homomorphism into a shift has that homomorphism's underlying
linear map. -/
@[simp] theorem homogeneousMapOfHomShift_val {k : ℤ} (F : M ⟶ N.shift k) :
    (homogeneousMapOfHomShift A F).1 = F.toFun :=
  rfl

/-- The homogeneous map underlying a homomorphism into a shift is closed for the Hom
differential. -/
theorem homogeneousMapDifferential_homogeneousMapOfHomShift {k : ℤ} (F : M ⟶ N.shift k) :
    homogeneousMapDifferential A (homogeneousMapOfHomShift A F) = 0 :=
  (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A M N k _).mpr ⟨F, rfl⟩

/-- Every morphism of the homotopy category from `M` to the image of `N[k]` is the homotopy class
of a homomorphism `M ⟶ N[k]`. -/
theorem exists_hom_shift_toHomotopyCategory_map_eq {k : ℤ}
    (ψ : (toHomotopyCategory A).obj M ⟶ (toHomotopyCategory A).obj (N.shift k)) :
    ∃ F : M ⟶ N.shift k, (toHomotopyCategory A).map F = ψ :=
  (toHomotopyCategory A).map_surjective ψ

/-- Two homomorphisms are homotopic if and only if their difference is homotopic to zero. -/
theorem homotopic_iff_homotopic_sub_zero (f g : M ⟶ N) :
    Homotopic f g ↔ Homotopic (f - g) 0 := by
  have key (h : M.M →ₗ[MulOpposite A.A] N.M) (x : M.M) :
      (f.toFun x - g.toFun x = N.d (h x) + h (M.d x)) ↔
        ((f - g).toFun x - (0 : M ⟶ N).toFun x = N.d (h x) + h (M.d x)) := by
    rw [Hom.hom_sub_toFun, Hom.hom_zero_toFun, LinearMap.sub_apply, LinearMap.zero_apply,
      sub_zero]
  constructor
  · rintro ⟨H⟩
    refine ⟨{ toLinearMap := H.toLinearMap, map_grading := H.map_grading, homotopy_eq := ?_ }⟩
    exact fun x ↦ (key H.toLinearMap x).mp (H.homotopy_eq x)
  · rintro ⟨H⟩
    refine ⟨{ toLinearMap := H.toLinearMap, map_grading := H.map_grading, homotopy_eq := ?_ }⟩
    exact fun x ↦ (key H.toLinearMap x).mpr (H.homotopy_eq x)

/-- Two homomorphisms to a shift have the same class in the homotopy category if and only if the
difference of their homogeneous maps is a boundary. -/
theorem toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential {k : ℤ}
    {f g : HomogeneousMap A M N k} {F G : M ⟶ N.shift k}
    (hF : F.toFun = f.1) (hG : G.toFun = g.1) :
    (toHomotopyCategory A).map F = (toHomotopyCategory A).map G ↔
      ∃ c : HomogeneousMap A M N (k - 1),
        (homogeneousMapDifferential A c).1 = (f.1 : M.M →ₗ[R] N.M) - g.1 := by
  refine (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel A) F G).trans ?_
  refine (homotopic_iff_homotopic_sub_zero A F G).trans ?_
  refine (homotopic_zero_iff_exists_homogeneousMapDifferential A (f - g) (F - G)
    (by rw [Hom.hom_sub_toFun, hF, hG]; rfl)).trans ?_
  exact exists_congr fun c ↦ by rw [Submodule.coe_sub]

end DifferentialGradedModule

end
