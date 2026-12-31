/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the octahedron is the one of the
cones; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.Pretriangulated
public import Preliminaries.Tags.StacksAttribute

/-!
# The homotopy category of differential graded modules is triangulated

For homomorphisms `f : K ⟶ L` and `g : L ⟶ M` of right differential graded modules, the cones of
`f`, of the composite and of `g` form the triangle `C(f) → C(f ≫ g) → C(g) → C(f)[1]`. It is
isomorphic to the cone triangle of its first arrow.

## Main results

* `DifferentialGradedModule.isDistinguishedTriangle_cones`: the triangle of the three cones is
  distinguished.
* `DifferentialGradedModule.instIsTriangulatedHomotopyCategory`: the octahedron axiom.

## References

* [Stacks Project, Tag 09KI](https://stacks.math.columbia.edu/tag/09KI)
* [Stacks Project, Tag 09KJ](https://stacks.math.columbia.edu/tag/09KJ)
-/

@[expose] public section

open CategoryTheory Pretriangulated

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {K L M : DifferentialGradedModule.{u, v, w} A} (f : K ⟶ L) (g : L ⟶ M)

/-- The homomorphism `(l, k) ↦ (g l, k)` from the cone of `f` to the cone of `f ≫ g`. -/
noncomputable def coneOfFirst : coneModule f ⟶ coneModule (f ≫ g) :=
  coneMap (a := 𝟙 K) (b := g) (Homotopy.refl (f ≫ g))

/-- The homomorphism `(m, k) ↦ (m, f k)` from the cone of `f ≫ g` to the cone of `g`. -/
noncomputable def coneToSecond : coneModule (f ≫ g) ⟶ coneModule g :=
  coneMap (a := f) (b := 𝟙 M) (Homotopy.refl (f ≫ g))

/-- The homomorphism `((m, k), (l, k')) ↦ (m, l + f k)` from the cone of `C(f) ⟶ C(f ≫ g)` to the
cone of `g`. -/
private noncomputable def octahedronHom : coneModule (coneOfFirst f g) ⟶ coneModule g where
  toFun := LinearMap.prod (LinearMap.fst R M.M K.M ∘ₗ LinearMap.fst R _ _)
    (LinearMap.fst R L.M K.M ∘ₗ LinearMap.snd R _ _ + f.toFun ∘ₗ LinearMap.snd R M.M K.M ∘ₗ
      LinearMap.fst R _ _)
  map_smul x a :=
    Prod.ext rfl ((congrArg (HAdd.hAdd _) (f.map_smul x.1.2 a)).trans (smul_add _ _ _).symm)
  map_grading n x hx := by
    obtain ⟨h₁, h₂⟩ := (mem_coneGrading n x).mp hx
    exact (mem_coneGrading n _).mpr ⟨((mem_coneGrading n _).mp h₁).1,
      add_mem ((mem_coneGrading (n + 1) _).mp h₂).1
      (f.map_grading (n + 1) _ ((mem_coneGrading n _).mp h₁).2)⟩
  map_d := LinearMap.ext fun x ↦ by
    have hf := LinearMap.congr_fun f.map_d x.1.2
    simp only [LinearMap.comp_apply] at hf
    refine Prod.ext ?_ ?_
    · change M.d x.1.1 + g.toFun (f.toFun x.1.2) + (g.toFun x.2.1 + 0) = M.d x.1.1 +
        g.toFun (x.2.1 + f.toFun x.1.2)
      rw [map_add]
      abel
    · change -(L.d x.2.1 + f.toFun x.2.2) + f.toFun (-K.d x.1.2 + x.2.2) =
        -L.d (x.2.1 + f.toFun x.1.2)
      rw [map_add, map_add, map_neg, hf]
      abel

/-- The homomorphism `(m, l) ↦ ((m, 0), (l, 0))` from the cone of `g` to the cone of
`C(f) ⟶ C(f ≫ g)`. -/
private noncomputable def octahedronInv : coneModule g ⟶ coneModule (coneOfFirst f g) :=
  coneMap (a := coneInclusion f) (b := coneInclusion (f ≫ g))
    { toLinearMap := 0
      map_grading := fun _ _ _ ↦ zero_mem _
      homotopy_eq := fun x ↦ by
        refine Eq.trans ?_ (by simp : (0 : (coneModule (f ≫ g)).M) = _)
        exact sub_eq_zero.mpr (Prod.ext (add_zero _).symm rfl) }

/-- The cone of `C(f) ⟶ C(f ≫ g)` is isomorphic to the cone of `g` in the homotopy category. -/
private noncomputable def octahedronIso : (toHomotopyCategory.{u, v, w} A).obj
    (coneModule (coneOfFirst f g)) ≅
    (toHomotopyCategory.{u, v, w} A).obj (coneModule g) :=
  isoOfSection (octahedronHom f g) (octahedronInv f g)
    (Hom.ext (LinearMap.ext fun x ↦ Prod.ext (add_zero x.1)
      ((congrArg (x.2 + ·) ((congrArg f.toFun (add_zero (0 : K.M))).trans (map_zero f.toFun))).trans
        (add_zero x.2))))
    { toLinearMap :=
        { toFun := fun x ↦ ((0 : M.M × K.M), ((0 : L.M), x.1.2))
          map_add' := fun _ _ ↦ Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
          map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl) }
      map_grading := fun n x hx ↦
        (mem_coneGrading _ _).mpr ⟨zero_mem _, (mem_coneGrading _ _).mpr ⟨zero_mem _, by
        rw [sub_add_cancel]
        exact ((mem_coneGrading n _).mp ((mem_coneGrading n x).mp hx).1).2⟩⟩
      homotopy_eq := fun x ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · change x.1.1 - (x.1.1 + 0) = M.d 0 + g.toFun (f.toFun 0) + (g.toFun 0 + 0) + 0
          simp
        · change x.1.2 - (0 + 0) = -K.d 0 + x.1.2 + 0
          simp
        · change x.2.1 - (x.2.1 + f.toFun x.1.2) = -(L.d 0 + f.toFun x.1.2) + 0
          simp
        · change x.2.2 - 0 = - -K.d x.1.2 + (-K.d x.1.2 + x.2.2)
          simp }

/-- The triangle `C(f) → C(f ≫ g) → C(g) → C(f)[1]` is distinguished. -/
theorem isDistinguishedTriangle_cones :
    IsDistinguishedTriangle ((toHomotopyCategory.{u, v, w} A).mapTriangle.obj
      (.mk (coneOfFirst f g) (coneToSecond f g)
        ((-coneProjection g) ≫ shiftMap (coneInclusion f) 1))) := by
  let Q := toHomotopyCategory.{u, v, w} A
  refine isDistinguishedTriangle_of_iso (Triangle.isoMk (coneTriangle (coneOfFirst f g))
    _ (Iso.refl _) (Iso.refl _) (octahedronIso f g) ?_ ?_ ?_)
    (isDistinguishedTriangle_coneTriangle (coneOfFirst f g))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : coneInclusion (coneOfFirst f g) ≫ octahedronHom f g = coneToSecond f g :=
      Hom.ext (LinearMap.ext fun x ↦ Prod.ext (add_zero _).symm (zero_add _))
    exact (Q.map_comp _ _).symm.trans ((congrArg Q.map h).trans (Category.id_comp _).symm)
  · have h : octahedronInv f g ≫ (-coneProjection (coneOfFirst f g)) =
        (-coneProjection g) ≫ shiftMap (coneInclusion f) 1 :=
      Hom.ext (LinearMap.ext fun x ↦ Prod.ext rfl neg_zero)
    refine ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).trans
      ?_
    change Q.map (-coneProjection _) ≫ (quotientShiftIso (coneModule f) 1).hom =
      (octahedronIso f g).hom ≫ Q.map ((-coneProjection g) ≫ shiftMap (coneInclusion f) 1) ≫
        (quotientShiftIso (coneModule f) 1).hom
    rw [← h, Q.map_comp, Category.assoc]
    exact ((octahedronIso f g).hom_inv_id_assoc _).symm

/-- The octahedron of the cones of `f`, `g` and `f ≫ g`. -/
@[stacks 09KI]
noncomputable def octahedronCones :
    let Q := toHomotopyCategory.{u, v, w} A
    Triangulated.Octahedron (u₁₂ := Q.map f) (u₂₃ := Q.map g) rfl
      (v₁₂ := Q.map (coneInclusion f)) (w₁₂ := Q.map (-coneProjection f) ≫
        (quotientShiftIso K 1).hom)
      (isDistinguishedTriangle_coneTriangle f)
      (v₂₃ := Q.map (coneInclusion g)) (w₂₃ := Q.map (-coneProjection g) ≫
        (quotientShiftIso L 1).hom)
      (isDistinguishedTriangle_coneTriangle g)
      (v₁₃ := Q.map (coneInclusion (f ≫ g))) (w₁₃ := Q.map (-coneProjection (f ≫ g)) ≫
        (quotientShiftIso K 1).hom)
      (isDistinguishedTriangle_coneTriangle (f ≫ g)) where
  m₁ := (toHomotopyCategory.{u, v, w} A).map (coneOfFirst f g)
  m₃ := (toHomotopyCategory.{u, v, w} A).map (coneToSecond f g)
  comm₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (coneInclusion_coneMap _)
  comm₂ := by
    rw [← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun φ ↦ (toHomotopyCategory.{u, v, w} A).map φ ≫ _)
      (Hom.ext (LinearMap.ext fun _ ↦ rfl))
  comm₃ := by
    rw [← Functor.map_comp]
    exact congrArg _ ((coneInclusion_coneMap _).trans (Category.id_comp _))
  comm₄ := by
    rw [Category.assoc, ← quotient_map_shiftMap_comp_quotientShiftIso, ← Category.assoc,
      ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun φ ↦ (toHomotopyCategory.{u, v, w} A).map φ ≫ _)
      (Hom.ext (LinearMap.ext fun x ↦ map_neg f.toFun x.2))
  mem := by
    have h := isDistinguishedTriangle_cones f g
    rw [Category.assoc, ← quotient_map_shiftMap_comp_quotientShiftIso, ← Category.assoc,
      ← Functor.map_comp]
    exact h

/-- The homotopy category of differential graded modules is triangulated. -/
@[stacks 09KJ, sga "4½ Etat_0 1.2.2" "special case"]
instance instIsTriangulatedHomotopyCategory : IsTriangulated (HomotopyCategory.{u, v, w} A) := by
  refine IsTriangulated.mk' fun X₁ X₂ X₃ f g ↦ ?_
  obtain ⟨f, rfl⟩ := (toHomotopyCategory.{u, v, w} A).map_surjective (X := X₁.as) (Y := X₂.as) f
  obtain ⟨g, rfl⟩ := (toHomotopyCategory.{u, v, w} A).map_surjective (X := X₂.as) (Y := X₃.as) g
  exact ⟨_, _, _, _, _, _, _, _, Iso.refl _, Iso.refl _, Iso.refl _,
    (Category.comp_id _).trans (Category.id_comp _).symm, (Category.comp_id _).trans
      (Category.id_comp _).symm,
    _, _, _, _, _, _, _, _, _, ⟨octahedronCones f g⟩⟩

end DifferentialGradedModule
