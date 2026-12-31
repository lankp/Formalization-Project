/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomSourceTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Preliminaries.Categories.Shift.OppositeShift

/-!
# Distinguished triangles and degreewise split short complexes

Let `A` be an abelian category. The distinguished triangles of `D(A)` are, up to isomorphism, the
triangles of the short complexes of complexes that split in every degree.

## Main definitions

* `DCAG.Homology.DegreewiseSplitTriangle.shiftHomOfDegreewiseSplit`: the third morphism of the
  opposite of the triangle of a degreewise split short complex.

## Main results

* `DCAG.Homology.DegreewiseSplitTriangle.Q_mapTriangle_triangleOfDegreewiseSplit_distinguished`: the
  triangle of a degreewise split short complex is distinguished.
* `DCAG.Homology.DegreewiseSplitTriangle.exists_iso_Q_mapTriangle_triangleOfDegreewiseSplit`: every
  distinguished triangle has this form.

## References

* [Stacks Project, Tag 014L](https://stacks.math.columbia.edu/tag/014L)
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

universe w v u

namespace DCAG.Homology.DegreewiseSplitTriangle

section Opposite

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The morphism `K[-1] ⟶ L` of a morphism `K ⟶ L[1]`, in degree `p`. -/
private lemma shift_comp_shiftFunctorCompIsoId_f {K L : CochainComplex A ℤ} (φ : K ⟶ L⟦(1 : ℤ)⟧)
    (p : ℤ) :
    (φ⟦(-1 : ℤ)⟧' ≫ (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app L).f p =
      φ.f (p + -1) ≫ (L.XIsoOfEq (by lia)).hom := by
  simp [shiftFunctorCompIsoId, shiftFunctorAdd'_inv_app_f', shiftFunctorZero_hom_app_f,
    shiftFunctor_map_f']

variable (S : ShortComplex (CochainComplex A ℤ))
  (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting)

/-- The morphism `S.X₃[-1] ⟶ S.X₁` of a degreewise split short complex `S`: the shift by `-1` of
the third morphism of its triangle. -/
@[expose]
noncomputable def shiftHomOfDegreewiseSplit : S.X₃⟦(-1 : ℤ)⟧ ⟶ S.X₁ :=
  (homOfDegreewiseSplit S σ)⟦(-1 : ℤ)⟧' ≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app S.X₁

/-- `shiftHomOfDegreewiseSplit` is the third morphism of the opposite of the triangle of `S`. -/
lemma opTriangle_triangleOfDegreewiseSplit_mor₃_unop :
    ((triangleOpEquivalence _).functor.obj (op (triangleOfDegreewiseSplit S σ))).mor₃.unop =
      shiftHomOfDegreewiseSplit S σ :=
  DCAG.CategoryTheory.OppositeShift.opTriangle_mor₃_unop (triangleOfDegreewiseSplit S σ)

/-- `shiftHomOfDegreewiseSplit` in degree `p`. -/
lemma shiftHomOfDegreewiseSplit_f (p : ℤ) :
    (shiftHomOfDegreewiseSplit S σ).f p =
      (σ (p + -1)).s ≫ S.X₂.d (p + -1) p ≫ (σ p).r := by
  have hv (q : ℤ) (h : p + -1 + 1 = q) (hq : q = p) :
      (cocycleOfDegreewiseSplit S σ).1.v (p + -1) q h ≫ (S.X₁.XIsoOfEq hq).hom =
        (σ (p + -1)).s ≫ S.X₂.d (p + -1) p ≫ (σ p).r := by
    subst hq
    exact Category.comp_id _
  refine (shift_comp_shiftFunctorCompIsoId_f (homOfDegreewiseSplit S σ) p).trans ?_
  exact (congrArg (· ≫ _) (homOfDegreewiseSplit_f S σ (p + -1))).trans (hv _ rfl (by lia))

end Opposite

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The triangle of a degreewise split short complex is distinguished in the derived category. -/
theorem Q_mapTriangle_triangleOfDegreewiseSplit_distinguished
    (S : ShortComplex (CochainComplex A ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting) :
    Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ) ∈ distTriang (DerivedCategory A) := by
  rw [Pretriangulated.rotate_distinguished_triangle,
    Pretriangulated.rotate_distinguished_triangle]
  exact (mem_distTriang_iff _).2 ⟨_, _, _, ⟨(rotate _).mapIso (Q.mapTriangleRotateIso.app _) ≪≫
    Q.mapTriangleRotateIso.app _ ≪≫
      Q.mapTriangle.mapIso (triangleOfDegreewiseSplitRotateRotateIso S σ)⟩⟩

/-- Every distinguished triangle of the derived category is isomorphic to the triangle of a
degreewise split short complex. -/
theorem exists_iso_Q_mapTriangle_triangleOfDegreewiseSplit (T : Triangle (DerivedCategory A))
    (hT : T ∈ distTriang (DerivedCategory A)) :
    ∃ (S : ShortComplex (CochainComplex A ℤ))
      (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting),
      Nonempty (T ≅ Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ)) := by
  obtain ⟨K, L, f, ⟨e⟩⟩ := (mem_distTriang_iff T.invRotate).mp (inv_rot_of_distTriang _ hT)
  exact ⟨_, mappingCone.triangleRotateShortComplexSplitting f,
    ⟨(invRotCompRot.app T).symm ≪≫ (rotate _).mapIso e ≪≫
      Q.mapTriangleRotateIso.app (mappingCone.triangle f) ≪≫
      Q.mapTriangle.mapIso (mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit f)⟩⟩

end DCAG.Homology.DegreewiseSplitTriangle

end
