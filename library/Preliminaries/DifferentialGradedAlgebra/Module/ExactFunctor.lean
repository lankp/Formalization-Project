/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/Algebra/DifferentialGraded/Module/ExactFunctor.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Shift.Quotient
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryComp
public import Preliminaries.DifferentialGradedAlgebra.Module.Pretriangulated
public import Preliminaries.Tags.StacksAttribute

/-!
# Exactness of the functors that differential graded functors induce

A differential graded functor from the differential graded `A`-modules to the differential graded
`B`-modules acts on graded homomorphisms.  It therefore preserves admissible short exact sequences
and their connecting homomorphisms, and the functor of homotopy categories that it induces is exact
as soon as it commutes with the shift.

## Main definitions

* `DifferentialGradedModule.CompatibleSplittings.map`: the image of compatible splittings.
* `DifferentialGradedModule.commShiftOfQuotientIso`: the induced functor of homotopy categories
  commutes with the shift.

## Main results

* `DifferentialGradedModule.connectingHom_map_toFun`: the connecting homomorphism of the image.
* `DifferentialGradedModule.isTriangulated_of_quotientIso`: a criterion for exactness on homotopy
  categories.

## References

* [Stacks Project, Tag 0FQF](https://stacks.math.columbia.edu/tag/0FQF)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGradedModule

universe u v w v' w'

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {B : DifferentialGradedAlgebra.{u, v'} R} {K L M : DifferentialGradedModule.{u, v, w} A}

/-- A graded homomorphism as a homogeneous map of degree `0`. -/
def GradedHom.toHomogeneousMap (p : GradedHom K L) : HomogeneousMap A K L 0 :=
  ⟨p.toFun, fun i x hx ↦ by simpa using p.map_grading i x hx, fun a x ↦ p.map_smul x a⟩

/-- A homogeneous map of degree `0` as a graded homomorphism. -/
def GradedHom.ofHomogeneousMap (p : HomogeneousMap A K L 0) : GradedHom K L where
  toFun := p.1
  map_smul x a := p.2.2 a x
  map_grading i x hx := by simpa using p.2.1 i x hx

/-- A homomorphism from `K` to `L[n]` as a homogeneous map of degree `n` from `K` to `L`. -/
def Hom.toHomogeneousMap {n : ℤ} (f : K ⟶ shift L n) : HomogeneousMap A K L n :=
  ⟨f.toFun, f.map_grading, fun a x ↦ f.map_smul x a⟩

variable (F : DGCategory.DGFunctor (dgCategory.{u, v, w} A) (dgCategory.{u, v', w'} B))
  {f : K ⟶ L} {g : L ⟶ M}

private theorem map_comp_apply (p : HomogeneousMap A L M 0) (q : HomogeneousMap A K L 0)
    (x : (F.obj K).M) :
    (F.map p).1 ((F.map q).1 x) = (F.map ((dgCategory A).comp (add_zero 0) p q)).1 x :=
  LinearMap.congr_fun (congrArg Subtype.val (F.map_comp (add_zero 0) p q)).symm x

private theorem map_eq_id (p : HomogeneousMap A K K 0) (h : ∀ x, p.1 x = x) (x : (F.obj K).M) :
    (F.map p).1 x = x := by
  have h : p = (dgCategory A).id K := Subtype.ext (LinearMap.ext h)
  exact h ▸ LinearMap.congr_fun (congrArg Subtype.val (F.map_id K)) x

/-- The image under a differential graded functor of a homomorphism. -/
noncomputable def mapHom (f : K ⟶ L) :
    Hom (A := B) (F.obj K) (F.obj L) :=
  homOfCocycle B (F.mapCocycle (cocycleOfHom A f))

/-- The image under a differential graded functor of compatible splittings. -/
@[stacks 0FQF "admissible short exact sequences are preserved"]
noncomputable def CompatibleSplittings.map (c : CompatibleSplittings f g) :
    CompatibleSplittings (mapHom F f) (mapHom F g) where
  s := .ofHomogeneousMap (F.map c.s.toHomogeneousMap)
  π := .ofHomogeneousMap (F.map c.π.toHomogeneousMap)
  g_s x := by exact (map_comp_apply F _ _ x).trans (map_eq_id F _ c.g_s x)
  π_f x := by exact (map_comp_apply F _ _ x).trans (map_eq_id F _ c.π_f x)
  decomposition x := by
    refine (congrArg₂ (· + ·) (map_comp_apply F (cocycleOfHom A f).1 _ x)
      (map_comp_apply F _ (cocycleOfHom A g).1 x)).trans ?_
    refine Eq.trans ?_ (map_eq_id F ((dgCategory A).comp (add_zero 0) (cocycleOfHom A f).1
      c.π.toHomogeneousMap + (dgCategory A).comp (add_zero 0) c.s.toHomogeneousMap
        (cocycleOfHom A g).1) c.decomposition x)
    exact (LinearMap.congr_fun (congrArg Subtype.val (F.map_add _ _)) x).symm

/-- The connecting homomorphism of the image of compatible splittings is the image of the
connecting homomorphism. -/
theorem connectingHom_map_toFun (c : CompatibleSplittings f g) :
    (connectingHom (c.map F)).toFun = (F.map (connectingHom c).toHomogeneousMap).1 := by
  have h : (connectingHom c).toHomogeneousMap = (dgCategory A).comp (zero_add 1)
      c.π.toHomogeneousMap ((dgCategory A).d c.s.toHomogeneousMap) := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    simp only [dgCategory_comp_val, dgCategory_d_val, DifferentialGraded.gradedSign_zero, one_smul,
      LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    exact ((congrArg (_ - ·) (c.π_s _)).trans (sub_zero _)).symm
  rw [h, F.map_comp, F.map_d]
  refine LinearMap.ext fun x ↦ ?_
  simp only [dgCategory_comp_val, dgCategory_d_val, DifferentialGraded.gradedSign_zero, one_smul,
    LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  exact ((congrArg (_ - ·) ((c.map F).π_s _)).trans (sub_zero _)).symm

section Descent

variable (G : DifferentialGradedModule.{u, v, w} A ⥤ DifferentialGradedModule.{u, v', w'} B)
  [G.CommShift ℤ] {H : HomotopyCategory.{u, v, w} A ⥤ HomotopyCategory.{u, v', w'} B}
  (e : G ⋙ toHomotopyCategory B ≅ toHomotopyCategory A ⋙ H)

omit [G.CommShift ℤ] in
include e in
/-- A functor of differential graded modules that induces a functor of homotopy categories sends
homotopic homomorphisms to homotopic ones. -/
theorem toHomotopyCategory_map_map_eq (X Y : DifferentialGradedModule.{u, v, w} A) (p q : X ⟶ Y)
    (h : homotopyRel A p q) :
    (G ⋙ toHomotopyCategory B).map p = (G ⋙ toHomotopyCategory B).map q := by
  rw [← cancel_mono (e.hom.app Y), e.hom.naturality, e.hom.naturality]
  exact congrArg (e.hom.app X ≫ H.map ·) (CategoryTheory.Quotient.sound _ h)

/-- A functor `H` of homotopy categories induced by `G` is the functor that `G` defines on the
quotient by homotopy. -/
noncomputable def quotientLiftIso :
    CategoryTheory.Quotient.lift (homotopyRel A) (G ⋙ toHomotopyCategory B)
      (toHomotopyCategory_map_map_eq G e) ≅ H :=
  CategoryTheory.Quotient.natIsoLift _ (CategoryTheory.Quotient.lift.isLift _ _ _ ≪≫ e)

/-- A functor of homotopy categories induced by a functor that commutes with the shift commutes
with the shift. -/
@[instance_reducible]
noncomputable def commShiftOfQuotientIso : H.CommShift ℤ :=
  .ofIso (quotientLiftIso G e) ℤ

/-- For `commShiftOfQuotientIso` the given isomorphism is compatible with the shift. -/
theorem commShift_hom_of_quotientIso :
    letI := commShiftOfQuotientIso G e
    NatTrans.CommShift e.hom ℤ := by
  let := commShiftOfQuotientIso G e
  let i := CategoryTheory.Quotient.lift.isLift (homotopyRel A) (G ⋙ toHomotopyCategory B)
    (toHomotopyCategory_map_map_eq G e)
  have : NatTrans.CommShift (quotientLiftIso G e).hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  have : NatTrans.CommShift i.hom ℤ := CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _
  have h : e.hom = i.inv ≫ Functor.whiskerLeft (toHomotopyCategory A) (quotientLiftIso G e).hom :=
    i.eq_inv_comp.mpr (NatTrans.ext rfl)
  rw [h]
  infer_instance

/-- Let `G` be a functor of differential graded modules that commutes with the shift and induces a
functor `H` of homotopy categories. If `G` preserves compatible splittings and connecting
homomorphisms, then `H` is exact. -/
@[stacks 0FQF "exactness on homotopy categories"]
theorem isTriangulated_of_quotientIso
    (h : ∀ {K L M : DifferentialGradedModule.{u, v, w} A} {f : K ⟶ L} {g : L ⟶ M}
      (c : CompatibleSplittings f g), ∃ c' : CompatibleSplittings (G.map f) (G.map g),
        connectingHom c' = G.map (connectingHom c) ≫ (G.commShiftIso (1 : ℤ)).hom.app K) :
    letI := commShiftOfQuotientIso G e
    H.IsTriangulated := by
  let := commShiftOfQuotientIso G e
  have := commShift_hom_of_quotientIso G e
  refine ⟨fun T hT ↦ ?_⟩
  obtain ⟨K, L, M, f, g, c, ⟨i⟩⟩ := (isDistinguishedTriangle_iff T).mp hT
  obtain ⟨c', hc'⟩ := h c
  let T₀ := Pretriangulated.Triangle.mk f g (connectingHom c)
  have h₀ : G.mapTriangle.obj T₀ = .mk (G.map f) (G.map g) (connectingHom c') :=
    congrArg (Pretriangulated.Triangle.mk _ _) hc'.symm
  refine isDistinguishedTriangle_of_iso ?_
    (isDistinguishedTriangle_associatedTriangleOfSplittings c')
  exact (H.mapTriangle.mapIso i ≪≫
    ((Functor.mapTriangleCompIso (toHomotopyCategory A) H).symm ≪≫
      (Functor.mapTriangleIso e).symm ≪≫
      Functor.mapTriangleCompIso G (toHomotopyCategory B)).app T₀ ≪≫
    (toHomotopyCategory B).mapTriangle.mapIso (eqToIso h₀)).symm

end Descent

end DifferentialGradedModule
