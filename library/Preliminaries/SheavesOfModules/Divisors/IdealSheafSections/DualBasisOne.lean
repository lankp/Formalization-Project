/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafSections/DualBasisOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom

/-!
# Rank-one dual bases from a single generating section

## Main definitions

* `DCAG.SheafOfModules.resAlong`: the restriction of a section of `L` along a morphism `φ : B ⟶ A`
  of the site, with its result type pinned to `L.val.obj (op B)`.
* `DCAG.SheafOfModules.resRingAlong`: the restriction of a section of the structure sheaf along a
  morphism `φ : B ⟶ A` of the site, with its result type pinned down.
* `DCAG.SheafOfModules.smulSectionMap`: multiplication by a section `x` of `L` over `A`, as a linear
  map from the sections of the structure sheaf over `A` to the sections of `L` over `A`.
* `DCAG.SheafOfModules.coordOfSmulBijective`: the coordinate of a section with respect to a section
  `x` of `L` by which multiplication is bijective: the inverse of
  `DCAG.SheafOfModules.smulSectionMap`.
* `DCAG.SheafOfModules.dualCoordOfSmulBijective`: the dual coordinate of a generating section, as a
  section of the dual `L^∨` over `U`.
* `DCAG.SheafOfModules.DualBasisOne.ofSmulBijective`: a section by which multiplication is bijective
  over the whole slice site is a rank-one basis.

## Main results

* `DCAG.SheafOfModules.resAlong_smul`: restriction is semilinear: it carries `c • x` to the
  restriction of `c` acting on the restriction of `x`.
* `DCAG.SheafOfModules.resAlong_comp`: Restricting twice is restricting along the composite.
* `DCAG.SheafOfModules.resSection_eq_resAlong`: `resSection` is restriction along the structure
  morphism of the slice object.
* `DCAG.SheafOfModules.resAlong_resSection`: Restricting a section of `L` from `U` to a slice object
  `V` and then along a morphism `V ⟶ W` of the slice site is restricting it to `W`.
* `DCAG.SheafOfModules.coordOfSmulBijective_smul`: the defining property of the coordinate: it is
  the factor expressing a section as a multiple of `x`.
* `DCAG.SheafOfModules.coordOfSmulBijective_naturality`: the coordinate commutes with the
  restriction maps.
* `DCAG.SheafOfModules.dualApp_dualCoordOfSmulBijective`: the components of
  `dualCoordOfSmulBijective` are the coordinate maps it is built from.
* `DCAG.SheafOfModules.DualBasisOne.ofSmulBijective_e`: the basis section of
  `DualBasisOne.ofSmulBijective` is the section it was built from.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}
  {h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪)}
  {L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}

/-- The restriction of a section of `L` along a morphism `φ : B ⟶ A` of the site, with its result
type pinned to `L.val.obj (op B)`. -/
def resAlong {A B : C} (φ : B ⟶ A) (x : L.val.obj (op A)) : L.val.obj (op B) :=
  (L.val.map φ.op).hom x

/-- The restriction of a section of the structure sheaf along a morphism `φ : B ⟶ A` of the site,
with its result type pinned down. -/
def resRingAlong {A B : C} (φ : B ⟶ A)
    (c : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op A)) :
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op B) :=
  ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.map φ.op).hom c

/-- Restriction is semilinear: it carries `c • x` to the restriction of `c` acting on the
restriction of `x`. -/
lemma resAlong_smul {A B : C} (φ : B ⟶ A)
    (c : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op A)) (x :
      L.val.obj (op A)) :
    resAlong (L := L) φ (c • x) = resRingAlong (𝒪 := 𝒪) (h𝒪 := h𝒪) φ c • resAlong φ x :=
  PresheafOfModules.map_smul L.val φ.op c x

/-- Restricting twice is restricting along the composite. -/
lemma resAlong_comp {A B D : C} (φ : B ⟶ A) (ψ : A ⟶ D) (x : L.val.obj (op D)) :
    resAlong (L := L) φ (resAlong ψ x) = resAlong (φ ≫ ψ) x :=
  (PresheafOfModules.map_comp_apply L.val ψ.op φ.op x).symm

/-- `resSection` is restriction along the structure morphism of the slice object. -/
lemma resSection_eq_resAlong {U : C} (V : (Over U)ᵒᵖ) (x : L.val.obj (op U)) :
    resSection (L := L) V x = resAlong V.unop.hom x := rfl

/-- Restricting a section of `L` from `U` to a slice object `V` and then along a morphism `V ⟶ W` of
the slice site is restricting it to `W`. -/
lemma resAlong_resSection {U : C} {V W : (Over U)ᵒᵖ} (f : V ⟶ W) (x : L.val.obj (op U)) :
    resAlong (L := L) f.unop.left (resSection V x) = resSection W x := by
  rw [resSection_eq_resAlong, resSection_eq_resAlong, resAlong_comp, Over.w f.unop]

/-- Multiplication by a section `x` of `L` over `A`, as a linear map from the sections of the
structure sheaf over `A` to the sections of `L` over `A`. -/
def smulSectionMap {A : C} (x : L.val.obj (op A)) :
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op A) →ₗ[
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op A)] L.val.obj (op
        A) :=
  LinearMap.toSpanSingleton _ _ x

/-- `smulSectionMap x` is multiplication by `x`, on the nose. -/
lemma smulSectionMap_apply {A : C} (x : L.val.obj (op A))
    (c : (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op A)) :
    smulSectionMap x c = c • x := rfl

/-- The coordinate of a section with respect to a section `x` of `L` by which multiplication is
bijective: the inverse of `DCAG.SheafOfModules.smulSectionMap`. -/
def coordOfSmulBijective {A : C} (x : L.val.obj (op A))
    (h : Function.Bijective (smulSectionMap x)) :
    L.val.obj (op A) ≃ₗ[(DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op
      A)]
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj.obj (op A) :=
  (LinearEquiv.ofBijective _ h).symm

/-- The defining property of the coordinate: it is the factor expressing a section as a multiple of
`x`. -/
lemma coordOfSmulBijective_smul {A : C} (x : L.val.obj (op A))
    (h : Function.Bijective (smulSectionMap x)) (y : L.val.obj (op A)) :
    coordOfSmulBijective x h y • x = y :=
  (LinearEquiv.ofBijective (smulSectionMap x) h).apply_symm_apply y

/-- The coordinate commutes with the restriction maps. -/
lemma coordOfSmulBijective_naturality {U : C} {V W : (Over U)ᵒᵖ} (f : V ⟶ W)
    (e : L.val.obj (op U))
    (hV : Function.Bijective (smulSectionMap (resSection (L := L) V e)))
    (hW : Function.Bijective (smulSectionMap (resSection (L := L) W e)))
    (g : L.val.obj (op V.unop.left)) :
    coordOfSmulBijective (resSection W e) hW (resAlong f.unop.left g) =
      resRingAlong (𝒪 := 𝒪) (h𝒪 := h𝒪) f.unop.left
        (coordOfSmulBijective (resSection V e) hV g) := by
  refine hW.injective ?_
  rw [smulSectionMap_apply, smulSectionMap_apply, coordOfSmulBijective_smul,
    ← resAlong_resSection f e, ← resAlong_smul, coordOfSmulBijective_smul]

/-- The dual coordinate of a generating section, as a section of the dual `L^∨` over `U`. -/
def dualCoordOfSmulBijective (U : C) (e : L.val.obj (op U))
    (h : ∀ V : (Over U)ᵒᵖ, Function.Bijective (smulSectionMap (resSection (L := L) V e))) :
    (dualSheaf 𝒪 h𝒪 L).val.obj (op U) := by
  refine PresheafOfModules.Hom.mk (fun V ↦ ?_) ?_
  · change L.val.obj (op V.unop.left) ⟶
      (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).val.obj
        (op V.unop.left)
    exact ModuleCat.ofHom (coordOfSmulBijective _ (h V)).toLinearMap
  · intro V W f
    exact ModuleCat.hom_ext
      (LinearMap.ext fun g ↦ coordOfSmulBijective_naturality f e (h V) (h W) g)

/-- The components of `dualCoordOfSmulBijective` are the coordinate maps it is built from. -/
@[simp]
lemma dualApp_dualCoordOfSmulBijective {U : C} (e : L.val.obj (op U))
    (h : ∀ V : (Over U)ᵒᵖ, Function.Bijective (smulSectionMap (resSection (L := L) V e)))
    (V : (Over U)ᵒᵖ) (g : L.val.obj (op V.unop.left)) :
    dualApp (dualCoordOfSmulBijective U e h) V g =
      coordOfSmulBijective (resSection V e) (h V) g := rfl

namespace DualBasisOne

/-- A section by which multiplication is bijective over the whole slice site is a rank-one basis. -/
def ofSmulBijective (U : C) (e : L.val.obj (op U))
    (h : ∀ V : (Over U)ᵒᵖ, Function.Bijective (smulSectionMap (resSection (L := L) V e))) :
    DualBasisOne 𝒪 h𝒪 L U where
  e := e
  lam := dualCoordOfSmulBijective U e h
  span V g := by
    rw [dualApp_dualCoordOfSmulBijective]
    exact coordOfSmulBijective_smul _ (h V) g
  eval_self := by
    rw [← dualApp_self, dualApp_dualCoordOfSmulBijective]
    refine (h _).injective ?_
    rw [smulSectionMap_apply, smulSectionMap_apply, one_smul, coordOfSmulBijective_smul,
      resSection_self]

/-- The basis section of `DualBasisOne.ofSmulBijective` is the section it was built from. -/
@[simp]
lemma ofSmulBijective_e (U : C) (e : L.val.obj (op U))
    (h : ∀ V : (Over U)ᵒᵖ, Function.Bijective (smulSectionMap (resSection (L := L) V e))) :
    (ofSmulBijective U e h).e = e := rfl

end DualBasisOne

end DCAG.SheafOfModules

end
