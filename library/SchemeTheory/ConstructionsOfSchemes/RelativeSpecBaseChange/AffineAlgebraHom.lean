/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/AffineAlgebraHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic

/-!
# Morphisms out of a quasi-coherent algebra on an affine scheme

Let `A` be a quasi-coherent sheaf of commutative algebras on an affine scheme `X` and `B`
any sheaf of commutative `𝒪_X`-algebras.  A morphism `A ⟶ B` is the same as a map `A(X) → B(X)` of
`Γ(X, 𝒪_X)`-algebras.

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.algebraHom`: the morphism `A ⟶ B` attached to a map `A(X) → B(X)`.

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.hom_ext_app_top`: a morphism out of `A` is determined by its value
  on global sections.
* `DCAG.RelativeSpec.AlgebraSheaf.algebraHom_right_app_top`: the value of `algebraHom` on global
  sections.

## References

* [Stacks Project, Tag 01LR](https://stacks.math.columbia.edu/tag/01LR)
* [Stacks Project, Tag 01LT](https://stacks.math.columbia.edu/tag/01LT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.RelativeSpec

namespace AlgebraSheaf

variable {X : Scheme.{u}}

/-- The map `Γ(X, 𝒪_X) → B(X)` followed by restriction to `U` is restriction followed by
`𝒪_X(U) → B(U)`. -/
theorem unitTop_comp_res (B : AlgebraSheaf.{u} X) (U : X.Opens) :
    B.unitTop ≫ B.res U =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ B.hom.hom.app (op U) :=
  (B.presheaf_map_comp_app (le_top : U ≤ ⊤)).symm

/-- A global function `a` is a unit in `B(X_a)`. -/
private theorem isUnit_res_unitTop (B : AlgebraSheaf.{u} X) (a : Γ(X, ⊤)) :
    IsUnit ((B.res (X.basicOpen a)).hom (B.unitTop.hom a)) := by
  have h : (B.res (X.basicOpen a)).hom (B.unitTop.hom a) =
      (B.hom.hom.app (op (X.basicOpen a))).hom
        (X.presheaf.map (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op a) :=
    congrArg (fun k : Γ(X, ⊤) ⟶ B.sections (X.basicOpen a) ↦ k.hom a)
      (unitTop_comp_res B (X.basicOpen a))
  rw [h]
  exact IsUnit.map (ConcreteCategory.hom (B.hom.hom.app (op (X.basicOpen a))))
    (isUnit_res_of_le_basicOpen X a le_rfl)

/-- If `χ : A(X) → B(X)` is a map of algebras, a global function `a` is a unit in `B(X_a)` through
`A(X)`. -/
theorem isUnit_comp_res_unitTop (A B : AlgebraSheaf.{u} X)
    {χ : A.sections ⊤ ⟶ B.sections ⊤} (hχ : A.unitTop ≫ χ = B.unitTop) (a : Γ(X, ⊤)) :
    IsUnit ((χ ≫ B.res (X.basicOpen a)).hom (A.unitTop.hom a)) := by
  have h : (χ ≫ B.res (X.basicOpen a)).hom (A.unitTop.hom a) =
      (B.res (X.basicOpen a)).hom (B.unitTop.hom a) := by
    rw [← hχ]; rfl
  rw [h]
  exact isUnit_res_unitTop B a

/-- The restriction map from `X` to the basic open of `1` is an isomorphism. -/
private theorem isIso_res_basicOpen_one (C : AlgebraSheaf.{u} X) :
    IsIso (C.res (X.basicOpen (1 : Γ(X, ⊤)))) :=
  ⟨⟨C.right.obj.map (homOfLE (le_of_eq (X.basicOpen_one).symm)).op,
    map_homOfLE_comp_self C.right.obj _ _, map_homOfLE_comp_self C.right.obj _ _⟩⟩

section

variable (A B : AlgebraSheaf.{u} X) [A.IsQuasicoherent] [IsAffine X]
  {χ : A.sections ⊤ ⟶ B.sections ⊤} (hχ : A.unitTop ≫ χ = B.unitTop)

/-- The map `A(X_a) → B(X_a)` attached to a map of algebras `χ : A(X) → B(X)`. -/
noncomputable def algebraBasisComp (a : Γ(X, ⊤)) :
    A.sections (X.basicOpen a) ⟶ B.sections (X.basicOpen a) :=
  A.sectionsLift a (χ ≫ B.res (X.basicOpen a)) (isUnit_comp_res_unitTop A B hχ a)

/-- Restriction to `X_a` followed by `algebraBasisComp A B hχ a` is `χ` followed by restriction. -/
@[simp]
theorem res_comp_algebraBasisComp (a : Γ(X, ⊤)) :
    A.res (X.basicOpen a) ≫ algebraBasisComp A B hχ a = χ ≫ B.res (X.basicOpen a) :=
  A.res_comp_sectionsLift a _ (isUnit_comp_res_unitTop A B hχ a)

/-- The maps `A(X_a) → B(X_a)` are compatible with restriction, for an inclusion `X_b ≤ X_a`. -/
theorem algebraBasisComp_naturality_of_le {a b : Γ(X, ⊤)} (h : X.basicOpen b ≤ X.basicOpen a) :
    A.right.obj.map (homOfLE h).op ≫ algebraBasisComp A B hχ b =
      algebraBasisComp A B hχ a ≫ B.right.obj.map (homOfLE h).op := by
  refine A.sections_basicOpen_hom_ext a ?_
  simp only [← Category.assoc]
  rw [map_homOfLE_comp, res_comp_algebraBasisComp A B hχ b, res_comp_algebraBasisComp A B hχ a,
    Category.assoc, map_homOfLE_comp]

/-- The maps `A(X_a) → B(X_a)` are compatible with restriction, for a morphism `X_b ⟶ X_a` of opens.
-/
theorem algebraBasisComp_naturality {a b : Γ(X, ⊤)} (u : X.basicOpen b ⟶ X.basicOpen a) :
    A.right.obj.map u.op ≫ algebraBasisComp A B hχ b =
      algebraBasisComp A B hχ a ≫ B.right.obj.map u.op :=
  algebraBasisComp_naturality_of_le A B hχ (leOfHom u)

/-- The morphism of presheaves of rings `A ⟶ B` attached to a map of algebras `χ : A(X) → B(X)`. -/
noncomputable def algebraHomOfRingHom : A.right.obj ⟶ B.right.obj :=
  TopCat.Sheaf.restrictHomEquivHom A.right.obj B.right (isBasis_basicOpen X)
    { app := fun a ↦ algebraBasisComp A B hχ a.unop
      naturality := fun _ _ φ ↦ algebraBasisComp_naturality A B hχ φ.unop.hom }

/-- The morphism attached to `χ` is `algebraBasisComp A B hχ a` on `X_a`. -/
theorem algebraHomOfRingHom_app_basicOpen (a : Γ(X, ⊤)) :
    (algebraHomOfRingHom A B hχ).app (op (X.basicOpen a)) = algebraBasisComp A B hχ a :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ a

/-- The morphism attached to `χ` is `χ` on global sections. -/
@[simp]
theorem algebraHomOfRingHom_app_top : (algebraHomOfRingHom A B hχ).app (op ⊤) = χ := by
  have := isIso_res_basicOpen_one B
  have hnat : A.res (X.basicOpen (1 : Γ(X, ⊤))) ≫
      (algebraHomOfRingHom A B hχ).app (op (X.basicOpen (1 : Γ(X, ⊤)))) =
        (algebraHomOfRingHom A B hχ).app (op ⊤) ≫ B.res (X.basicOpen (1 : Γ(X, ⊤))) :=
    (algebraHomOfRingHom A B hχ).naturality
      (homOfLE (le_top : X.basicOpen (1 : Γ(X, ⊤)) ≤ ⊤)).op
  have hnat2 : χ ≫ B.res (X.basicOpen (1 : Γ(X, ⊤))) =
      (algebraHomOfRingHom A B hχ).app (op ⊤) ≫ B.res (X.basicOpen (1 : Γ(X, ⊤))) :=
    Eq.trans (Eq.trans (res_comp_algebraBasisComp A B hχ 1).symm
      (congrArg (fun k ↦ A.res (X.basicOpen (1 : Γ(X, ⊤))) ≫ k)
        (algebraHomOfRingHom_app_basicOpen A B hχ 1).symm)) hnat
  exact ((cancel_mono _).mp hnat2).symm

/-- The morphism attached to `χ` is compatible with the maps from `𝒪_X`. -/
theorem hom_comp_algebraHomOfRingHom : A.hom.hom ≫ algebraHomOfRingHom A B hχ = B.hom.hom := by
  refine TopCat.Sheaf.hom_ext X.presheaf B.right (isBasis_basicOpen X) fun a ↦ ?_
  refine presheaf_basicOpen_hom_ext a ?_
  rw [NatTrans.comp_app, algebraHomOfRingHom_app_basicOpen]
  calc X.presheaf.map _ ≫ A.hom.hom.app (op (X.basicOpen a)) ≫ algebraBasisComp A B hχ a
      = (A.unitTop ≫ A.res (X.basicOpen a)) ≫ algebraBasisComp A B hχ a :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ algebraBasisComp A B hχ a) (unitTop_comp_res A _).symm)
    _ = (A.unitTop ≫ χ) ≫ B.res (X.basicOpen a) := by
        rw [Category.assoc, res_comp_algebraBasisComp, Category.assoc]
    _ = X.presheaf.map _ ≫ B.hom.hom.app (op (X.basicOpen a)) := by
        rw [hχ]
        exact unitTop_comp_res B _

end

section

variable (A B : AlgebraSheaf.{u} X) [A.IsQuasicoherent] [IsAffine X]

/-- Two morphisms of presheaves of rings from a quasi-coherent algebra on an affine scheme to a
sheaf are equal if they agree on global sections. -/
theorem hom_ext_app_top {G : TopCat.Sheaf CommRingCat.{u} X} {ψ₁ ψ₂ : A.right.obj ⟶ G.obj}
    (h : ψ₁.app (op ⊤) = ψ₂.app (op ⊤)) : ψ₁ = ψ₂ := by
  refine TopCat.Sheaf.hom_ext A.right.obj G (isBasis_basicOpen X) fun a ↦ ?_
  refine A.sections_basicOpen_hom_ext a ?_
  refine Eq.trans (ψ₁.naturality (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op) (Eq.trans ?_
    (ψ₂.naturality (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op).symm)
  exact congrArg (fun k ↦ k ≫ G.obj.map (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op) h

/-- The morphism of algebras `A ⟶ B` attached to a map of algebras `χ : A(X) → B(X)`. -/
noncomputable def algebraHom {χ : A.sections ⊤ ⟶ B.sections ⊤}
    (hχ : A.unitTop ≫ χ = B.unitTop) : A ⟶ B :=
  Under.homMk (⟨algebraHomOfRingHom A B hχ⟩ : A.right ⟶ B.right)
    (Sheaf.hom_ext (hom_comp_algebraHomOfRingHom A B hχ))

/-- The morphism `algebraHom A B hχ` is `χ` on global sections. -/
@[simp]
theorem algebraHom_right_app_top {χ : A.sections ⊤ ⟶ B.sections ⊤}
    (hχ : A.unitTop ≫ χ = B.unitTop) :
    (algebraHom A B hχ).right.hom.app (op ⊤) = χ :=
  algebraHomOfRingHom_app_top A B hχ

end

end AlgebraSheaf

end DCAG.RelativeSpec
