/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentSquareZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Preliminaries.MoreOnAlgebra.Smooth.SqZeroAlgebra
public import Preliminaries.SheavesOfModules.SquareZeroExtension
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafAffine

/-!
# The square-zero extension of the structure sheaf by a module

For a sheaf of modules `M` on a scheme `X`, the rings `Γ(X, U) ⋉ Γ(M, U)` form a sheaf. With it, a
derivation of `𝒪_X` with values in `M` that vanishes on the images of the sections of `𝒪_S` under `f
: X ⟶ S` vanishes on the image of `f⁻¹ 𝒪_S`.

## Main definitions

* `DCAG.Smooth.sqZeroSheaf`: the sheaf of rings `𝒪_X ⋉ M`.
* `DCAG.Smooth.sqZeroInverseImageHom`: the morphism `f⁻¹ 𝒪_S ⟶ 𝒪_X ⋉ M` given by a derivation.

## Main results

* `DCAG.Smooth.sqZeroPresheaf_isSheaf`: the presheaf `𝒪_X ⋉ M` is a sheaf.
* `DCAG.Smooth.apply_inverseImageStructureApp_eq_zero`: the statement on derivations.

## References

* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 04BL](https://stacks.math.columbia.edu/tag/04BL)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
attribute [local instance] DCAG.Smooth.isCentralScalarMulOpposite
open DCAG.Sheaves.RingedSpaceDifferentials

attribute [local instance] DCAG.Smooth.moduleMulOpposite

universe u

namespace DCAG.Smooth

/-! ### The square-zero extension of the structure sheaf -/

section Sheaf

variable {X : Scheme.{u}} (M : X.Modules)

/-- The presheaf of rings `U ↦ Γ(X, U) ⋉ Γ(M, U)`. -/
noncomputable def sqZeroPresheaf : (X.Opens)ᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (TrivSqZeroExt Γ(X, U.unop) Γ(M, U.unop))
  map {_ _} h := CommRingCat.ofHom (sqZeroMap (X.presheaf.map h).hom
    (M.presheaf.map h).hom fun r m ↦ Scheme.Modules.map_smul M h.unop r m)
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp)

/-- The first component of a restriction in `𝒪_X ⋉ M`. -/
@[simp]
theorem sqZeroPresheaf_map_fst {U U' : (X.Opens)ᵒᵖ} (h : U ⟶ U')
    (x : (sqZeroPresheaf M).obj U) :
    (((sqZeroPresheaf M).map h).hom x).fst = (X.presheaf.map h).hom x.fst :=
  sqZeroMap_fst _ _ (fun r m ↦ Scheme.Modules.map_smul M h.unop r m) x

/-- The second component of a restriction in `𝒪_X ⋉ M`. -/
@[simp]
theorem sqZeroPresheaf_map_snd {U U' : (X.Opens)ᵒᵖ} (h : U ⟶ U')
    (x : (sqZeroPresheaf M).obj U) :
    (((sqZeroPresheaf M).map h).hom x).snd = (M.presheaf.map h).hom x.snd :=
  sqZeroMap_snd _ _ (fun r m ↦ Scheme.Modules.map_smul M h.unop r m) x

/-- The presheaf `𝒪_X ⋉ M` is a sheaf. -/
theorem sqZeroPresheaf_isSheaf : TopCat.Presheaf.IsSheaf (sqZeroPresheaf M) :=
  AlgebraicGeometry.SheafOfModules.sqZeroPresheaf_isSheaf X.sheaf M

/-- The sheaf of rings `𝒪_X ⋉ M`. -/
noncomputable def sqZeroSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  ⟨sqZeroPresheaf M, sqZeroPresheaf_isSheaf M⟩

end Sheaf

/-! ### From vanishing on the base to vanishing on the inverse image sheaf -/

section Bridge

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
  (d : (V₀ : X.Opens) → Γ(X, V₀) →+ Γ(M, V₀))
  (hmul : ∀ (V₀ : X.Opens) (x y : Γ(X, V₀)), d V₀ (x * y) = x • d V₀ y + y • d V₀ x)
  (hmap : ∀ {V₀ V₁ : (X.Opens)ᵒᵖ} (h : V₀ ⟶ V₁) (x : Γ(X, V₀.unop)),
    (M.presheaf.map h).hom (d V₀.unop x) = d V₁.unop ((X.presheaf.map h).hom x))

/-- The structure map `f⁻¹ 𝒪_S ⟶ 𝒪_X` on the sections over an open of `X`. -/
noncomputable def inverseImageStructureApp (V₀ : (X.Opens)ᵒᵖ) :
    (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀ ⟶ Γ(X, V₀.unop) :=
  (inverseImageStructureMap (ringedSpaceHom f)).hom.app V₀

/-- The structure map `f⁻¹ 𝒪_S ⟶ 𝒪_X` commutes with restriction of sections. -/
theorem inverseImageStructureApp_naturality {V₀ V₁ : (X.Opens)ᵒᵖ} (h : V₀ ⟶ V₁)
    (t : (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀) :
    (X.presheaf.map h).hom ((inverseImageStructureApp f V₀).hom t)
      = (inverseImageStructureApp f V₁).hom
        (((inverseImageSheaf (ringedSpaceHom f)).obj.map h).hom t) :=
  (congr($((inverseImageStructureMap (ringedSpaceHom f)).hom.naturality h).hom t)).symm

/-- The composite of the structure map `f⁻¹ 𝒪_S ⟶ 𝒪_X` and the maps `d`, on the sections over an
open of `X`. -/
noncomputable def inverseImageD (V₀ : (X.Opens)ᵒᵖ) :
    (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀ →+ Γ(M, V₀.unop) :=
  (d V₀.unop).comp (inverseImageStructureApp f V₀).hom.toAddMonoidHom

include hmul in
/-- The Leibniz rule for `inverseImageD`. -/
theorem inverseImageD_mul (V₀ : (X.Opens)ᵒᵖ)
    (t t' : (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀) :
    inverseImageD f M d V₀ (t * t')
      = (inverseImageStructureApp f V₀).hom t • inverseImageD f M d V₀ t'
        + (inverseImageStructureApp f V₀).hom t' • inverseImageD f M d V₀ t := by
  change d V₀.unop ((inverseImageStructureApp f V₀).hom (t * t'))
      = _ • d V₀.unop ((inverseImageStructureApp f V₀).hom t')
        + _ • d V₀.unop ((inverseImageStructureApp f V₀).hom t)
  rw [map_mul]
  exact hmul _ _ _

/-- On the sections over an open of `X`, the ring homomorphism `t ↦ (σ t, d (σ t))` for the
structure map `σ : f⁻¹ 𝒪_S ⟶ 𝒪_X`. -/
noncomputable def sqZeroInverseImageApp (V₀ : (X.Opens)ᵒᵖ) :
    (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀ ⟶ (sqZeroPresheaf M).obj V₀ :=
  CommRingCat.ofHom (sqZeroRingHom (inverseImageStructureApp f V₀).hom
    (inverseImageD f M d V₀) (inverseImageD_mul f M d hmul V₀))

/-- The first component of `sqZeroInverseImageApp` is the structure map. -/
theorem sqZeroInverseImageApp_fst (V₀ : (X.Opens)ᵒᵖ)
    (t : (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀) :
    ((sqZeroInverseImageApp f M d hmul V₀).hom t).fst
      = (inverseImageStructureApp f V₀).hom t :=
  sqZeroRingHom_fst _ _ (inverseImageD_mul f M d hmul V₀) t

/-- The second component of `sqZeroInverseImageApp` is `d` on the image of the structure map. -/
theorem sqZeroInverseImageApp_snd (V₀ : (X.Opens)ᵒᵖ)
    (t : (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀) :
    ((sqZeroInverseImageApp f M d hmul V₀).hom t).snd
      = d V₀.unop ((inverseImageStructureApp f V₀).hom t) :=
  sqZeroRingHom_snd _ _ (inverseImageD_mul f M d hmul V₀) t

/-- Additive maps `d : Γ(X, V) → Γ(M, V)` that commute with restriction and satisfy the Leibniz rule
give a morphism of sheaves of rings `f⁻¹ 𝒪_S ⟶ 𝒪_X ⋉ M`. -/
noncomputable def sqZeroInverseImageHom :
    inverseImageSheaf (ringedSpaceHom f) ⟶ sqZeroSheaf M :=
  ⟨{ app := sqZeroInverseImageApp f M d hmul
     naturality := fun V₀ V₁ h ↦ CommRingCat.hom_ext (RingHom.ext fun t ↦ by
      change (sqZeroInverseImageApp f M d hmul V₁).hom
            (((inverseImageSheaf (ringedSpaceHom f)).obj.map h).hom t)
          = ((sqZeroPresheaf M).map h).hom ((sqZeroInverseImageApp f M d hmul V₀).hom t)
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [sqZeroPresheaf_map_fst, sqZeroInverseImageApp_fst, sqZeroInverseImageApp_fst,
          inverseImageStructureApp_naturality]
      · rw [sqZeroPresheaf_map_snd, sqZeroInverseImageApp_snd, sqZeroInverseImageApp_snd,
          hmap h]
        exact congrArg (d V₁.unop) (inverseImageStructureApp_naturality f h t).symm) }⟩

/-- The structure map `f⁻¹ 𝒪_S ⟶ 𝒪_X` sends the image of a section `r` of `𝒪_S` to the pullback of
`r`. -/
theorem inverseImageStructureApp_unit (V' : S.Opens) (r : Γ(S, V')) :
    (inverseImageStructureApp f (op (f ⁻¹ᵁ V'))).hom
        (((inverseImageUnit f).hom.app (op V')).hom r)
      = (f.app V').hom r := by
  have h0 : inverseImageSection f (f ⁻¹ᵁ V') le_rfl r
      = ((inverseImageUnit f).hom.app (op V')).hom r := by
    change ((inverseImageSheaf (ringedSpaceHom f)).obj.map
      (homOfLE (le_refl (f ⁻¹ᵁ V'))).op).hom _ = _
    rw [show homOfLE (le_refl (f ⁻¹ᵁ V')) = 𝟙 _ from rfl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [← h0]
  exact (inverseImageStructureMap_inverseImageSection f (f ⁻¹ᵁ V') le_rfl r).trans
    (congr($(Scheme.Hom.app_eq_appLE f (U := V')) r)).symm

/-- Two families `d` and `d'` that agree on the pullbacks of all sections of `𝒪_S` define the same
morphism `f⁻¹ 𝒪_S ⟶ 𝒪_X ⋉ M`. -/
private theorem sqZeroInverseImageHom_congr {d' : (V₀ : X.Opens) → Γ(X, V₀) →+ Γ(M, V₀)}
    (hmul' : ∀ (V₀ : X.Opens) (x y : Γ(X, V₀)), d' V₀ (x * y) = x • d' V₀ y + y • d' V₀ x)
    (hmap' : ∀ {V₀ V₁ : (X.Opens)ᵒᵖ} (h : V₀ ⟶ V₁) (x : Γ(X, V₀.unop)),
      (M.presheaf.map h).hom (d' V₀.unop x) = d' V₁.unop ((X.presheaf.map h).hom x))
    (h : ∀ (V' : S.Opens) (r : Γ(S, V')),
      d (f ⁻¹ᵁ V') ((f.app V').hom r) = d' (f ⁻¹ᵁ V') ((f.app V').hom r)) :
    sqZeroInverseImageHom f M d hmul hmap = sqZeroInverseImageHom f M d' hmul' hmap' := by
  refine ((sheafAdjunction (ringedSpaceHom f)).homEquiv S.sheaf (sqZeroSheaf M)).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine Sheaf.hom_ext_iff.mpr (NatTrans.ext (funext fun V' ↦ CommRingCat.hom_ext
    (RingHom.ext fun r ↦ ?_)))
  have hchange : ∀ α : inverseImageSheaf (ringedSpaceHom f) ⟶ sqZeroSheaf M,
      (((sheafAdjunction (ringedSpaceHom f)).unit.app S.sheaf ≫
          (TopCat.Sheaf.pushforward CommRingCat.{u} (ringedSpaceHom f).hom.base).map α).hom.app
            V').hom r
        = (α.hom.app (op (f ⁻¹ᵁ V'.unop))).hom (((inverseImageUnit f).hom.app V').hom r) :=
    fun _ ↦ rfl
  rw [hchange, hchange]
  refine TrivSqZeroExt.ext ((sqZeroInverseImageApp_fst f M d hmul _ _).trans
    (sqZeroInverseImageApp_fst f M d' hmul' _ _).symm) ?_
  refine (sqZeroInverseImageApp_snd f M d hmul _ _).trans
    (Eq.trans ?_ (sqZeroInverseImageApp_snd f M d' hmul' _ _).symm)
  have hr := inverseImageStructureApp_unit f V'.unop r
  exact (congrArg (d _) hr).trans ((h V'.unop r).trans (congrArg (d' _) hr).symm)
include hmul hmap in
/-- Let `d : Γ(X, V) → Γ(M, V)` be additive maps that commute with restriction and satisfy the
Leibniz rule. If `d` vanishes on the pullbacks of all sections of `𝒪_S`, it vanishes on the image of
`f⁻¹ 𝒪_S`. -/
theorem apply_inverseImageStructureApp_eq_zero
    (hbase : ∀ (V' : S.Opens) (r : Γ(S, V')), d (f ⁻¹ᵁ V') ((f.app V').hom r) = 0)
    (V₀ : (X.Opens)ᵒᵖ) (t : (inverseImageSheaf (ringedSpaceHom f)).obj.obj V₀) :
    d V₀.unop ((inverseImageStructureApp f V₀).hom t) = 0 := by
  have hzmul : ∀ (V₁ : X.Opens) (x y : Γ(X, V₁)),
      (0 : Γ(X, V₁) →+ Γ(M, V₁)) (x * y)
        = x • (0 : Γ(X, V₁) →+ Γ(M, V₁)) y + y • (0 : Γ(X, V₁) →+ Γ(M, V₁)) x := by
    intro V₁ x y
    simp
  have hzmap : ∀ {V₁ V₂ : (X.Opens)ᵒᵖ} (h : V₁ ⟶ V₂) (x : Γ(X, V₁.unop)),
      (M.presheaf.map h).hom ((0 : Γ(X, V₁.unop) →+ Γ(M, V₁.unop)) x)
        = (0 : Γ(X, V₂.unop) →+ Γ(M, V₂.unop)) ((X.presheaf.map h).hom x) := by
    intro V₁ V₂ h x
    simp
  have hαβ : sqZeroInverseImageHom f M d hmul hmap
      = sqZeroInverseImageHom f M (fun _ ↦ 0) hzmul hzmap :=
    sqZeroInverseImageHom_congr f M d hmul hmap hzmul hzmap hbase
  have e1 := sqZeroInverseImageApp_snd f M d hmul V₀ t
  have e2 := sqZeroInverseImageApp_snd f M (fun _ ↦ (0 : Γ(X, _) →+ Γ(M, _))) hzmul V₀ t
  rw [← e1, show sqZeroInverseImageApp f M d hmul V₀
      = (sqZeroInverseImageHom f M d hmul hmap).hom.app V₀ from rfl, hαβ]
  exact e2.trans (AddMonoidHom.zero_apply _)

end Bridge

end DCAG.Smooth

end
