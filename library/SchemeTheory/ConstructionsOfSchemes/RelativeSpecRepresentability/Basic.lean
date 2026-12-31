/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecRepresentability/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare

/-!
# The relative spectrum over an affine base

Let `X` be an affine scheme and let `A` be a quasi-coherent sheaf of commutative `𝒪_X`-algebras. The
functor that sends a scheme `T` to the set of pairs of a morphism `f : T ⟶ X` and a morphism of
`𝒪_X`-algebras `A ⟶ f_* 𝒪_T` is represented by the spectrum of `A(X)`.

## Main definitions

* `DCAG.RelativeSpec.affineHomEquiv`: Morphisms of schemes `T ⟶ X` into an affine scheme `X` are the
  same thing as ring maps `Γ(X, ⊤) ⟶ Γ(T, ⊤)` on global sections.

## References

* [Stacks Project, Tag 01LR](https://stacks.math.columbia.edu/tag/01LR)
* [Stacks Project, Tag 01LT](https://stacks.math.columbia.edu/tag/01LT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.RelativeSpec

variable {X T : Scheme.{u}}

/-! ### Restriction maps in a presheaf on a preorder -/

section Restriction

variable {P : Type*} [Preorder P] {C : Type*} [Category C] (F : Pᵒᵖ ⥤ C)

/-- A presheaf on a preorder sends the restriction from an element to itself to the identity. -/
theorem map_homOfLE_self {U : P} (h : U ≤ U) : F.map (homOfLE h).op = 𝟙 _ := by
  rw [show (homOfLE h : U ⟶ U) = 𝟙 U from rfl, op_id, F.map_id]

/-- In a presheaf on a preorder, the composite of two restriction maps is the restriction map
along the composite inequality. -/
@[reassoc]
theorem map_homOfLE_comp {U V W : P} (h₁ : W ≤ V) (h₂ : V ≤ U) :
    F.map (homOfLE h₂).op ≫ F.map (homOfLE h₁).op = F.map (homOfLE (h₁.trans h₂)).op := by
  rw [← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- In a presheaf on a preorder, restricting from `U` to `V` and back along `V ≤ U` and `U ≤ V`
is the identity. -/
theorem map_homOfLE_comp_self {U V : P} (h₁ : U ≤ V) (h₂ : V ≤ U) :
    F.map (homOfLE h₂).op ≫ F.map (homOfLE h₁).op = 𝟙 (F.obj (op U)) := by
  rw [map_homOfLE_comp, map_homOfLE_self]

end Restriction

/-- The restriction of a global section to an open contained in its basic open is a unit. -/
theorem isUnit_res_of_le_basicOpen (T : Scheme.{u}) (r : Γ(T, ⊤)) {V : T.Opens}
    (hV : V ≤ T.basicOpen r) :
    IsUnit ((T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) r) := by
  rw [← map_homOfLE_comp T.presheaf hV (T.basicOpen_le r), ConcreteCategory.comp_apply]
  exact IsUnit.map (ConcreteCategory.hom (T.presheaf.map (homOfLE hV).op))
    (T.toRingedSpace.isUnit_res_basicOpen r)

/-- Two ring maps out of the sections of the structure sheaf over a basic open of an affine
scheme which agree after restriction from the global sections are equal. -/
theorem presheaf_basicOpen_hom_ext [IsAffine X] (a : Γ(X, ⊤)) {P : CommRingCat.{u}}
    {ψ₁ ψ₂ : Γ(X, X.basicOpen a) ⟶ P}
    (h : X.presheaf.map (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op ≫ ψ₁
      = X.presheaf.map (homOfLE (le_top : X.basicOpen a ≤ ⊤)).op ≫ ψ₂) : ψ₁ = ψ₂ := by
  let _i := (isAffineOpen_top X).isLocalization_basicOpen a
  exact CommRingCat.hom_ext
    (IsLocalization.ringHom_ext (Submonoid.powers a) (congrArg CommRingCat.Hom.hom h))

/-! ### Morphisms into an affine scheme -/

/-- The component on global sections of the inverse of the canonical isomorphism
`X ≅ Spec Γ(X, ⊤)` of an affine scheme. -/
theorem isoSpec_inv_appTop (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom, Iso.hom_inv_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
  rfl

/-- For a ring map `ρ : Γ(X, ⊤) ⟶ Γ(T, ⊤)` into the global sections of `T`, with `X` affine, the
morphism `T ⟶ Spec Γ(T, ⊤) ⟶ Spec Γ(X, ⊤) ≅ X` induced by `ρ` has component `ρ` on global
sections. -/
theorem appTop_toSpecΓ_comp_specMap (T : Scheme.{u}) {X : Scheme.{u}} [IsAffine X]
    (ρ : Γ(X, ⊤) ⟶ Γ(T, ⊤)) :
    (T.toSpecΓ ≫ Spec.map ρ ≫ X.isoSpec.inv).appTop = ρ := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, isoSpec_inv_appTop, Iso.inv_hom_id_assoc]

/-- Morphisms of schemes `T ⟶ X` into an affine scheme `X` are the same thing as ring maps
`Γ(X, ⊤) ⟶ Γ(T, ⊤)` on global sections. -/
noncomputable def affineHomEquiv (X T : Scheme.{u}) [IsAffine X] :
    (T ⟶ X) ≃ (Γ(X, ⊤) ⟶ Γ(T, ⊤)) where
  toFun f := f.appTop
  invFun ρ := T.toSpecΓ ≫ Spec.map ρ ≫ X.isoSpec.inv
  left_inv f := ext_of_isAffine (appTop_toSpecΓ_comp_specMap T f.appTop)
  right_inv ρ := appTop_toSpecΓ_comp_specMap T ρ

/-- The equivalence `affineHomEquiv` sends a morphism to its component on global sections. -/
@[simp]
theorem affineHomEquiv_apply [IsAffine X] (f : T ⟶ X) : affineHomEquiv X T f = f.appTop := rfl

/-- The morphism associated by `affineHomEquiv` to a ring map `ρ` has component `ρ` on global
sections. -/
@[simp]
theorem affineHomEquiv_symm_appTop [IsAffine X] (ρ : Γ(X, ⊤) ⟶ Γ(T, ⊤)) :
    ((affineHomEquiv X T).symm ρ).appTop = ρ :=
  (affineHomEquiv X T).apply_symm_apply ρ

/-! ### Sections of a quasi-coherent algebra over a basic open -/

namespace AlgebraSheaf

variable (A : AlgebraSheaf.{u} X)

/-- The restriction map from the global sections of an algebra sheaf to its sections over an
open. -/
noncomputable abbrev res (U : X.Opens) : A.sections ⊤ ⟶ A.sections U :=
  A.right.obj.map (homOfLE (le_top : U ≤ ⊤)).op

/-- The structure map of an algebra sheaf on global sections. -/
noncomputable abbrev unitTop : Γ(X, ⊤) ⟶ A.sections ⊤ := A.hom.hom.app (op ⊤)

/-- For a quasi-coherent algebra sheaf over an affine scheme, the sections over the basic open
of `a` are the localization of the global sections away from the image of `a`. See also
[EGA, I 9.6.2]. -/
theorem isLocalization_sections_basicOpen [A.IsQuasicoherent] [IsAffine X] (a : Γ(X, ⊤)) :
    letI := A.algebraSections ⊤
    letI := A.algebraRestrict (le_top : X.basicOpen a ≤ ⊤)
    letI := A.algebraSectionsOfLE (le_top : X.basicOpen a ≤ ⊤)
    letI := A.isScalarTower_restrict (le_top : X.basicOpen a ≤ ⊤)
    IsLocalization.Away (A.unitTop.hom a) (A.sections (X.basicOpen a)) := by
  let _i1 := A.algebraSections ⊤
  let _i2 := A.algebraRestrict (le_top : X.basicOpen a ≤ ⊤)
  let _i3 := A.algebraSectionsOfLE (le_top : X.basicOpen a ≤ ⊤)
  let _i4 := A.isScalarTower_restrict (le_top : X.basicOpen a ≤ ⊤)
  have key : IsLocalizedModule.Away a
      (IsScalarTower.toAlgHom Γ(X, ⊤) (A.sections ⊤) (A.sections (X.basicOpen a))).toLinearMap :=
    isLocalizedModule_restrictₗ (AlgebraSheaf.underlyingModule A) (isAffineOpen_top X) a
      (rfl : X.basicOpen a = X.basicOpen a) le_top
  have e : Submonoid.powers (A.unitTop.hom a)
      = Algebra.algebraMapSubmonoid (A.sections ⊤) (Submonoid.powers a) := by
    exact (Submonoid.map_powers _ a).symm
  change IsLocalization (Submonoid.powers (A.unitTop.hom a)) _
  rw [e]
  exact isLocalizedModule_iff_isLocalization.mp key

/-- Two ring maps out of the sections of a quasi-coherent algebra over a basic open which agree
after restriction from the global sections are equal. -/
theorem sections_basicOpen_hom_ext [A.IsQuasicoherent] [IsAffine X] (a : Γ(X, ⊤))
    {P : CommRingCat.{u}} {ψ₁ ψ₂ : A.sections (X.basicOpen a) ⟶ P}
    (h : A.res (X.basicOpen a) ≫ ψ₁ = A.res (X.basicOpen a) ≫ ψ₂) : ψ₁ = ψ₂ := by
  let _i1 := A.algebraSections ⊤
  let _i2 := A.algebraRestrict (le_top : X.basicOpen a ≤ ⊤)
  let _i3 := A.algebraSectionsOfLE (le_top : X.basicOpen a ≤ ⊤)
  let _i4 := A.isScalarTower_restrict (le_top : X.basicOpen a ≤ ⊤)
  let _i5 := A.isLocalization_sections_basicOpen a
  refine CommRingCat.hom_ext (IsLocalization.ringHom_ext
    (Submonoid.powers (A.unitTop.hom a)) ?_)
  exact congrArg CommRingCat.Hom.hom h

/-- The map out of the sections over a basic open induced by a ring map on global sections which
sends the image of `a` to a unit. -/
noncomputable def sectionsLift [A.IsQuasicoherent] [IsAffine X] (a : Γ(X, ⊤))
    {P : CommRingCat.{u}} (g : A.sections ⊤ ⟶ P) (hg : IsUnit (g.hom (A.unitTop.hom a))) :
    A.sections (X.basicOpen a) ⟶ P :=
  letI := A.algebraSections ⊤
  letI := A.algebraRestrict (le_top : X.basicOpen a ≤ ⊤)
  letI := A.algebraSectionsOfLE (le_top : X.basicOpen a ≤ ⊤)
  letI := A.isScalarTower_restrict (le_top : X.basicOpen a ≤ ⊤)
  letI := A.isLocalization_sections_basicOpen a
  CommRingCat.ofHom (IsLocalization.Away.lift (A.unitTop.hom a) hg)

/-- The map `sectionsLift a g hg` composed after restriction from the global sections is `g`. -/
@[simp]
theorem res_comp_sectionsLift [A.IsQuasicoherent] [IsAffine X] (a : Γ(X, ⊤))
    {P : CommRingCat.{u}} (g : A.sections ⊤ ⟶ P) (hg : IsUnit (g.hom (A.unitTop.hom a))) :
    A.res (X.basicOpen a) ≫ A.sectionsLift a g hg = g := by
  let _i1 := A.algebraSections ⊤
  let _i2 := A.algebraRestrict (le_top : X.basicOpen a ≤ ⊤)
  let _i3 := A.algebraSectionsOfLE (le_top : X.basicOpen a ≤ ⊤)
  let _i4 := A.isScalarTower_restrict (le_top : X.basicOpen a ≤ ⊤)
  let _i5 := A.isLocalization_sections_basicOpen a
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  exact IsLocalization.Away.lift_eq (A.unitTop.hom a) hg x

end AlgebraSheaf

end DCAG.RelativeSpec
