/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Pretriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the axioms are deduced from the
cone triangles; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.DistinguishedTriangle
public import Preliminaries.Tags.StacksAttribute

/-!
# The pretriangulated structure on the homotopy category of differential graded modules

The homotopy category of right differential graded modules is pretriangulated. Its distinguished
triangles are those isomorphic to the triangle of an admissible short exact sequence.

## Main results

* `DifferentialGradedModule.instPretriangulatedHomotopyCategory`: the pretriangulated structure.

## References

* [Stacks Project, Tag 09KH](https://stacks.math.columbia.edu/tag/09KH)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- The triangle `X → X → 0 → X[1]` is distinguished. -/
theorem isDistinguishedTriangle_contractibleTriangle (X : HomotopyCategory.{u, v, w} A) :
    IsDistinguishedTriangle (contractibleTriangle X) := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := DifferentialGradedModule.{u, v, w} A)
  have hz (z : Z.M) : z = 0 := congrArg (fun φ : Z ⟶ Z ↦ φ.toFun z) (hZ.eq_of_src (𝟙 Z) 0)
  let c : CompatibleSplittings (𝟙 X.as) (0 : X.as ⟶ Z) :=
    { s := Hom.toGradedHom (0 : Z ⟶ X.as)
      π := Hom.toGradedHom (𝟙 X.as)
      g_s := fun z ↦ (hz _).trans (hz z).symm
      π_f := fun _ ↦ rfl
      decomposition := fun x ↦ add_zero x }
  refine (isDistinguishedTriangle_iff _).mpr ⟨_, _, _, _, _, c, ⟨?_⟩⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ((isZero_zero _).iso ((toHomotopyCategory.{u, v, w} A).map_isZero hZ)) ?_
    (((toHomotopyCategory.{u, v, w} A).map_isZero hZ).eq_of_tgt _ _) ((isZero_zero _).eq_of_src _ _)
  exact (Category.comp_id _).trans
    ((CategoryTheory.Functor.map_id (toHomotopyCategory.{u, v, w} A) X.as).symm.trans
      (Category.id_comp _).symm)

/-- Every morphism of the homotopy category is the first arrow of a distinguished triangle. -/
theorem exists_isDistinguishedTriangle {X Y : HomotopyCategory.{u, v, w} A} (f : X ⟶ Y) :
    ∃ (Z : HomotopyCategory.{u, v, w} A) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      IsDistinguishedTriangle (Triangle.mk f g h) := by
  obtain ⟨f, rfl⟩ := (toHomotopyCategory.{u, v, w} A).map_surjective (X := X.as) (Y := Y.as) f
  exact ⟨_, _, _, isDistinguishedTriangle_coneTriangle f⟩

/-- A commutative square between the first arrows of two cone triangles extends to a morphism of
triangles. -/
@[stacks 09KD "in the homotopy category"]
theorem exists_hom_coneTriangle {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{u, v, w} A} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂)
    (a : (coneTriangle f₁).obj₁ ⟶ (coneTriangle f₂).obj₁)
    (b : (coneTriangle f₁).obj₂ ⟶ (coneTriangle f₂).obj₂)
    (h : (coneTriangle f₁).mor₁ ≫ b = a ≫ (coneTriangle f₂).mor₁) :
    ∃ φ : coneTriangle f₁ ⟶ coneTriangle f₂, φ.hom₁ = a ∧ φ.hom₂ = b := by
  obtain ⟨a, rfl⟩ := (toHomotopyCategory.{u, v, w} A).map_surjective (X := K₁) (Y := K₂) a
  obtain ⟨b, rfl⟩ := (toHomotopyCategory.{u, v, w} A).map_surjective (X := L₁) (Y := L₂) b
  obtain ⟨H⟩ : Homotopic (f₁ ≫ b) (a ≫ f₂) := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp
    (((toHomotopyCategory.{u, v, w} A).map_comp _ _).trans
      (h.trans ((toHomotopyCategory.{u, v, w} A).map_comp _ _).symm))
  refine ⟨Triangle.homMk _ _ ((toHomotopyCategory.{u, v, w} A).map a)
    ((toHomotopyCategory.{u, v, w} A).map b)
    ((toHomotopyCategory.{u, v, w} A).map (coneMap H)) h ?_ ?_, rfl, rfl⟩
  · exact ((toHomotopyCategory.{u, v, w} A).map_comp _ _).symm.trans
      ((congrArg _ (coneInclusion_coneMap H)).trans ((toHomotopyCategory.{u, v, w} A).map_comp _ _))
  · have hπ : (-coneProjection f₁) ≫ shiftMap a 1 = coneMap H ≫ (-coneProjection f₂) := by
      rw [Preadditive.neg_comp, Preadditive.comp_neg, coneMap_coneProjection]
    have h' := congrArg (toHomotopyCategory.{u, v, w} A).map hπ
    rw [Functor.map_comp, Functor.map_comp] at h'
    change ((toHomotopyCategory.{u, v, w} A).map (-coneProjection f₁) ≫
      (quotientShiftIso K₁ 1).hom) ≫
        ((toHomotopyCategory.{u, v, w} A).map a)⟦(1 : ℤ)⟧' =
      (toHomotopyCategory.{u, v, w} A).map (coneMap H) ≫
        (toHomotopyCategory.{u, v, w} A).map (-coneProjection f₂) ≫ (quotientShiftIso K₂ 1).hom
    rw [Category.assoc, ← quotient_map_shiftMap_comp_quotientShiftIso, reassoc_of% h']

/-- The homotopy category of differential graded modules is pretriangulated: the distinguished
triangles are those isomorphic to the triangle of an admissible short exact sequence. -/
@[stacks 09KH]
instance instPretriangulatedHomotopyCategory : Pretriangulated (HomotopyCategory.{u, v, w} A) where
  distinguishedTriangles := {T | IsDistinguishedTriangle T}
  isomorphic_distinguished _ h _ e := isDistinguishedTriangle_of_iso e.symm h
  contractible_distinguished := isDistinguishedTriangle_contractibleTriangle
  distinguished_cocone_triangle := exists_isDistinguishedTriangle
  rotate_distinguished_triangle T := (isDistinguishedTriangle_rotate_iff T).symm
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b h := by
    obtain ⟨K₁, L₁, f₁, ⟨e₁⟩⟩ := (isDistinguishedTriangle_iff_coneTriangle T₁).mp h₁
    obtain ⟨K₂, L₂, f₂, ⟨e₂⟩⟩ := (isDistinguishedTriangle_iff_coneTriangle T₂).mp h₂
    obtain ⟨φ, ha, hb⟩ := exists_hom_coneTriangle f₁ f₂ (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁)
      (e₁.inv.hom₂ ≫ b ≫ e₂.hom.hom₂) (by
        rw [e₁.inv.comm₁_assoc, reassoc_of% h, e₂.hom.comm₁, Category.assoc, Category.assoc])
    have h₁' : (e₁.hom ≫ φ ≫ e₂.inv).hom₁ = a := by simp [ha]
    have h₂' : (e₁.hom ≫ φ ≫ e₂.inv).hom₂ = b := by simp [hb]
    exact ⟨(e₁.hom ≫ φ ≫ e₂.inv).hom₃, by rw [TriangleMorphism.comm₂ (e₁.hom ≫ φ ≫ e₂.inv), h₂'],
      by rw [← h₁', TriangleMorphism.comm₃ (e₁.hom ≫ φ ≫ e₂.inv)]⟩

end DifferentialGradedModule
