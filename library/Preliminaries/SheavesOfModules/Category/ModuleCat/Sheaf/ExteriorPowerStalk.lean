/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# Stalks of exterior powers of presheaves of modules

## Main definitions

* `PresheafOfModules.extAlg`: the presheaf of rings `U ↦ ⋀(F(U))`.
* `PresheafOfModules.extAlgStalkDesc`: the homomorphism from the stalk of `extAlg F` to `⋀(F_x)`.
* `PresheafOfModules.extAlgStalkLift`: the homomorphism from `⋀(F_x)` to the stalk of `extAlg F`.
* `PresheafOfModules.extPowStalkEquiv`: the isomorphism `(⋀^n F)_x ≅ ⋀^n(F_x)` for a presheaf of
  modules.
* `PresheafOfModules.extPowStalkEquivOfStalkIso`: the isomorphism `Q_x ≅ ⋀^n(F_x)` for a morphism
  `⋀^n F ⟶ Q` that is an isomorphism on stalks.

## Main results

* `PresheafOfModules.extPowStalkEquivOfStalkIso_germ_ιMulti`: the isomorphism
  `extPowStalkEquivOfStalkIso` sends the germ of the image of a product to the product of the germs.

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace PresheafOfModules

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) (x : X)

/-! ### The presheaf of sectionwise exterior algebras -/

/-- The presheaf of rings `U ↦ ⋀(F(U))`. -/
noncomputable def extAlg : X.Presheaf RingCat.{u} where
  obj U := RingCat.of
    (ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U) (F.obj U))
  map {U _} f := RingCat.ofHom
    (ExteriorAlgebra.mapₛₗ ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map f).hom
      (F.restrictₛₗ f))
  map_id U := by
    refine RingCat.hom_ext (RingHom.ext fun y ↦ ?_)
    exact ExteriorAlgebra.mapₛₗ_eq_self (F.restrictₛₗ (𝟙 U))
      (fun r ↦ congrArg (fun φ : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U ⟶
          (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U => (ConcreteCategory.hom φ) r)
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map_id U))
      (fun m ↦ F.map_id_apply U m) y
  map_comp {U _ W} f g := by
    refine RingCat.hom_ext (RingHom.ext fun y ↦ ?_)
    exact ExteriorAlgebra.mapₛₗ_eq_comp (F.restrictₛₗ f) (F.restrictₛₗ g) (F.restrictₛₗ (f ≫ g))
      (fun r ↦ congrArg (fun φ : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U ⟶
          (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj W => (ConcreteCategory.hom φ) r)
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map_comp f g))
      (fun m ↦ F.map_comp_apply f g m) y

/-- The restriction maps of `extAlg F`. -/
@[simp]
theorem extAlg_map_apply {U V : (Opens X)ᵒᵖ} (f : U ⟶ V)
    (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U) (F.obj U)) :
    (extAlg F).map f y =
      ExteriorAlgebra.mapₛₗ ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map f).hom
        (F.restrictₛₗ f) y := rfl

/-- The homomorphism of the germ from `⋀(F(U))` to the stalk of `extAlg F`. -/
noncomputable def extAlgGerm (U : Opens X) (hx : x ∈ U) :
    ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (F.obj (op U)) →+*
      ↑((extAlg F).stalk x) :=
  ((extAlg F).germ U x hx).hom

/-- The homomorphism `extAlgGerm` is the germ. -/
theorem extAlgGerm_eq (U : Opens X) (hx : x ∈ U)
    (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
      (F.obj (op U))) :
    extAlgGerm F x U hx y = (extAlg F).germ U x hx y := rfl

/-- The homomorphisms `⋀(F(U)) → ⋀(F_x)`, as a cocone. -/
noncomputable def extAlgStalkCocone :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ extAlg F) where
  pt := RingCat.of
    (ExteriorAlgebra ↑(R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x))
  ι :=
    { app := fun U ↦ RingCat.ofHom
        (ExteriorAlgebra.mapₛₗ (R.germ U.unop.1 x U.unop.2).hom
          (germₛₗ F x U.unop.1 U.unop.2))
      naturality := fun U V f ↦ by
        refine RingCat.hom_ext (RingHom.ext fun y ↦ ?_)
        exact (ExteriorAlgebra.mapₛₗ_eq_comp
          (F.restrictₛₗ ((OpenNhds.inclusion x).op.map f))
          (germₛₗ F x V.unop.1 V.unop.2) (germₛₗ F x U.unop.1 U.unop.2)
          (fun r ↦ (TopCat.Presheaf.germ_res_apply' R
            ((OpenNhds.inclusion x).op.map f) x V.unop.2 r).symm)
          (fun m ↦ (TopCat.Presheaf.germ_res_apply' F.presheaf
            ((OpenNhds.inclusion x).op.map f) x V.unop.2 m).symm) y).symm }

/-- The homomorphism from the stalk of `extAlg F` to `⋀(F_x)`. -/
noncomputable def extAlgStalkDesc :
    (extAlg F).stalk x ⟶
      RingCat.of (ExteriorAlgebra ↑(R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x)) :=
  Limits.colimit.desc _ (extAlgStalkCocone F x)

/-- The homomorphism `extAlgStalkDesc` on a germ. -/
@[simp]
theorem extAlgStalkDesc_germ (U : Opens X) (hx : x ∈ U)
    (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
      (F.obj (op U))) :
    extAlgStalkDesc F x (extAlgGerm F x U hx y) =
      ExteriorAlgebra.mapₛₗ (R.germ U x hx).hom (germₛₗ F x U hx) y := by
  have h := Limits.colimit.ι_desc (extAlgStalkCocone F x) (op ⟨U, hx⟩)
  exact congrArg (fun g : (extAlg F).obj (op U) ⟶ (extAlgStalkCocone F x).pt ↦
    ConcreteCategory.hom g y) h

/-! ### The structure map and the degree-one generator on stalks -/

/-- The homomorphism `𝒪 ⟶ ⋀(F)` of presheaves of rings. -/
noncomputable def extAlgUnit : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) ⟶ extAlg F where
  app U := RingCat.ofHom
    (algebraMap ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U)
      (ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U) (F.obj U)))
  naturality _ _ f := by
    refine RingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    exact (ExteriorAlgebra.mapₛₗ_algebraMap
      ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map f).hom (F.restrictₛₗ f) r).symm

/-- The homomorphism from `𝒪_x` to the stalk of `extAlg F`. -/
noncomputable def extAlgStalkRingHom : ↑(R.stalk x) →+* ↑((extAlg F).stalk x) :=
  (((TopCat.Presheaf.stalkFunctor RingCat.{u} x).map (extAlgUnit F)).hom).comp
    (SemilinearStalk.commStalkRingEquiv R x).symm.toRingHom

/-- The homomorphism `extAlgStalkRingHom` on a germ. -/
@[simp]
theorem extAlgStalkRingHom_germ (U : Opens X) (hx : x ∈ U) (r : ↑(R.obj (op U))) :
    extAlgStalkRingHom F x (R.germ U x hx r) =
      extAlgGerm F x U hx (algebraMap
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
        (ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
          (F.obj (op U))) r) := by
  have hcomm : (SemilinearStalk.commStalkRingEquiv R x).symm (R.germ U x hx r) =
      TopCat.Presheaf.germ (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})
        U x hx r :=
    (SemilinearStalk.commStalkRingEquiv R x).symm_apply_eq.2
      (SemilinearStalk.commStalkRingEquiv_germ R x U hx r).symm
  refine Eq.trans (congrArg
    (fun z ↦ ((TopCat.Presheaf.stalkFunctor RingCat.{u} x).map (extAlgUnit F)).hom z) hcomm) ?_
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (extAlgUnit F) r

/-- Two elements of stalks at `x` are germs of sections over one open set. -/
private theorem exists_germ_eq_germ_eq {C : Type (u + 1)} [Category.{u} C] [Limits.HasColimits C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] [Limits.PreservesFilteredColimits (forget C)]
    {D : Type (u + 1)} [Category.{u} D] [Limits.HasColimits D]
    {FD : D → D → Type*} {CD : D → Type u} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
    [ConcreteCategory.{u} D FD] [Limits.PreservesFilteredColimits (forget D)]
    {X : TopCat.{u}} (P : X.Presheaf C) (Q : X.Presheaf D) {x : X}
    (a : ToType (P.stalk x)) (b : ToType (Q.stalk x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (a' : ToType (P.obj (op U))) (b' : ToType (Q.obj (op U))),
      P.germ U x hx a' = a ∧ Q.germ U x hx b' = b := by
  obtain ⟨U₁, h₁, a₀, rfl⟩ := P.exists_germ_eq a
  obtain ⟨U₂, hle, h₂, b₀, rfl⟩ := Q.exists_le_germ_eq b h₁
  exact ⟨U₂, h₂, P.map (homOfLE hle).op a₀, b₀, TopCat.Presheaf.germ_res_apply .., rfl⟩

/-- The image of `extAlgStalkRingHom` commutes with germs. -/
private theorem extAlgStalkRingHom_germ_central (U : Opens X) (hx : x ∈ U)
    (r : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
    (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
      (F.obj (op U))) :
    extAlgStalkRingHom F x (R.germ U x hx r) * extAlgGerm F x U hx y =
      extAlgGerm F x U hx y * extAlgStalkRingHom F x (R.germ U x hx r) := by
  rw [extAlgStalkRingHom_germ, ← map_mul (extAlgGerm F x U hx),
    ← map_mul (extAlgGerm F x U hx)]
  exact congrArg (extAlgGerm F x U hx) (Algebra.commutes r y)

/-- The image of `extAlgStalkRingHom` is central. -/
theorem extAlgStalkRingHom_central (c : ↑(R.stalk x)) (z : ↑((extAlg F).stalk x)) :
    extAlgStalkRingHom F x c * z = z * extAlgStalkRingHom F x c := by
  obtain ⟨U, hU, r₀, y₀, rfl, rfl⟩ := exists_germ_eq_germ_eq R (extAlg F) c z
  exact extAlgStalkRingHom_germ_central F x U hU r₀ y₀

/-- The structure of `𝒪_x`-algebra on the stalk of `extAlg F`. -/
noncomputable instance extStalkAlgebra : Algebra ↑(R.stalk x) ↑((extAlg F).stalk x) :=
  (extAlgStalkRingHom F x).toAlgebra' (extAlgStalkRingHom_central F x)

/-- The structure map of `extStalkAlgebra` on a germ. -/
@[simp]
theorem algebraMap_extStalkAlgebra_germ (U : Opens X) (hx : x ∈ U) (r : ↑(R.obj (op U))) :
    algebraMap ↑(R.stalk x) ↑((extAlg F).stalk x) (R.germ U x hx r) =
      extAlgGerm F x U hx (algebraMap
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
        (ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
          (F.obj (op U))) r) :=
  extAlgStalkRingHom_germ F x U hx r

/-- The maps from `F(U)` to the stalk of `extAlg F`, as a cocone. -/
noncomputable def ιExtStalkCocone :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ F.presheaf) where
  pt := AddCommGrpCat.of ↑((extAlg F).stalk x)
  ι :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        (((extAlg F).germ U.unop.1 x U.unop.2).hom.toAddMonoidHom.comp
          (ExteriorAlgebra.ι
            ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U.unop.1))
            (M := F.obj (op U.unop.1))).toAddMonoidHom)
      naturality := fun U V f ↦ by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
        exact Eq.trans
          (congrArg (fun z : ExteriorAlgebra
              ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op V.unop.1))
              (F.obj (op V.unop.1)) => (extAlg F).germ V.unop.1 x V.unop.2 z)
            (ExteriorAlgebra.mapₛₗ_ι
              ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map
                ((OpenNhds.inclusion x).op.map f)).hom
              (F.restrictₛₗ ((OpenNhds.inclusion x).op.map f)) m).symm)
          (TopCat.Presheaf.germ_res_apply' (extAlg F)
            ((OpenNhds.inclusion x).op.map f) x V.unop.2
            (ExteriorAlgebra.ι ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U.unop.1))
              (M := F.obj (op U.unop.1)) m)) }

/-- The homomorphism of groups from `F_x` to the stalk of `extAlg F`. -/
noncomputable def ιExtStalkAdd :
    TopCat.Presheaf.stalk F.presheaf x ⟶ AddCommGrpCat.of ↑((extAlg F).stalk x) :=
  Limits.colimit.desc _ (ιExtStalkCocone F x)

/-- The homomorphism `ιExtStalkAdd` on a germ. -/
theorem ιExtStalkAdd_germ (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) :
    ιExtStalkAdd F x (TopCat.Presheaf.germ F.presheaf U x hx m) =
      extAlgGerm F x U hx (ExteriorAlgebra.ι
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m) := by
  have h := Limits.colimit.ι_desc (ιExtStalkCocone F x) (op ⟨U, hx⟩)
  exact congrArg (fun g : F.presheaf.obj (op U) ⟶ (ιExtStalkCocone F x).pt ↦
    ConcreteCategory.hom g m) h

/-- The map `ιExtStalkAdd` with values in the stalk as a ring. -/
noncomputable def ιExtStalkFun (m : ↑(TopCat.Presheaf.stalk F.presheaf x)) :
    ↑((extAlg F).stalk x) :=
  ιExtStalkAdd F x m

/-- The map `ιExtStalkFun` on a germ. -/
theorem ιExtStalkFun_germ (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) :
    ιExtStalkFun F x (TopCat.Presheaf.germ F.presheaf U x hx m) =
      extAlgGerm F x U hx (ExteriorAlgebra.ι
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m) :=
  ιExtStalkAdd_germ F x U hx m

/-- The map `ιExtStalkFun` is linear on germs. -/
private theorem ιExtStalkFun_germ_smul (U : Opens X) (hx : x ∈ U)
    (a : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (b : F.obj (op U)) :
    ιExtStalkFun F x (R.germ U x hx a • TopCat.Presheaf.germ F.presheaf U x hx b) =
      R.germ U x hx a • ιExtStalkFun F x (TopCat.Presheaf.germ F.presheaf U x hx b) := by
  have h₁ : ιExtStalkFun F x (R.germ U x hx a • TopCat.Presheaf.germ F.presheaf U x hx b) =
      extAlgGerm F x U hx (ExteriorAlgebra.ι
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (a • b)) := by
    rw [← F.germ_smul x U hx a b]
    exact ιExtStalkFun_germ F x U hx (a • b)
  have h₂ : ExteriorAlgebra.ι ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
        (M := F.obj (op U)) (a • b) =
      algebraMap ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
          (ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
            (F.obj (op U))) a *
        ExteriorAlgebra.ι ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) b := by
    rw [map_smul, Algebra.smul_def]
  rw [h₁, h₂, map_mul (extAlgGerm F x U hx), ιExtStalkFun_germ, Algebra.smul_def,
    algebraMap_extStalkAlgebra_germ]

/-- The map `ιExtStalkFun` is linear. -/
theorem ιExtStalkFun_smul (r : ↑(R.stalk x)) (m : ↑(TopCat.Presheaf.stalk F.presheaf x)) :
    ιExtStalkFun F x (r • m) = r • ιExtStalkFun F x m := by
  obtain ⟨U, hU, r₀, m₀, rfl, rfl⟩ := exists_germ_eq_germ_eq R F.presheaf r m
  exact ιExtStalkFun_germ_smul F x U hU _ _

/-- The linear map from `F_x` to the stalk of `extAlg F`. -/
noncomputable def ιExtStalkL :
    ↑(TopCat.Presheaf.stalk F.presheaf x) →ₗ[↑(R.stalk x)] ↑((extAlg F).stalk x) where
  toFun := ιExtStalkFun F x
  map_add' m m' := map_add _ m m'
  map_smul' r m := ιExtStalkFun_smul F x r m

/-- The linear map `ιExtStalkL` on a germ. -/
theorem ιExtStalkL_germ (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) :
    ιExtStalkL F x (TopCat.Presheaf.germ F.presheaf U x hx m) =
      extAlgGerm F x U hx (ExteriorAlgebra.ι
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m) :=
  ιExtStalkFun_germ F x U hx m

/-- The square of `ιExtStalkL` of a germ is zero. -/
private theorem ιExtStalkL_germ_sq_zero (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) :
    ιExtStalkL F x (TopCat.Presheaf.germ F.presheaf U x hx m) *
      ιExtStalkL F x (TopCat.Presheaf.germ F.presheaf U x hx m) = 0 := by
  rw [ιExtStalkL_germ, ← map_mul (extAlgGerm F x U hx), ExteriorAlgebra.ι_sq_zero, map_zero]

/-- The squares of the values of `ιExtStalkL` are zero. -/
theorem ιExtStalkL_sq_zero (m : ↑(TopCat.Presheaf.stalk F.presheaf x)) :
    ιExtStalkL F x m * ιExtStalkL F x m = 0 := by
  obtain ⟨U, hU, m₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  exact ιExtStalkL_germ_sq_zero F x U hU m₀

/-- The homomorphism from `⋀(F_x)` to the stalk of `extAlg F`. -/
noncomputable def extAlgStalkLift :
    ExteriorAlgebra ↑(R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x) →ₐ[↑(R.stalk x)]
      ↑((extAlg F).stalk x) :=
  ExteriorAlgebra.lift ↑(R.stalk x) ⟨ιExtStalkL F x, ιExtStalkL_sq_zero F x⟩

/-- The homomorphism `extAlgStalkLift` in degree one. -/
@[simp]
theorem extAlgStalkLift_ι (m : ↑(TopCat.Presheaf.stalk F.presheaf x)) :
    extAlgStalkLift F x (ExteriorAlgebra.ι _ m) = ιExtStalkL F x m :=
  ExteriorAlgebra.lift_ι_apply _ (ιExtStalkL F x) (ιExtStalkL_sq_zero F x) m

/-! ### The two base-change maps are mutually inverse -/

/-- The homomorphism `extAlgStalkDesc` on the germ of a scalar. -/
theorem extAlgStalkDesc_extAlgGerm_algebraMap (U : Opens X) (hU : x ∈ U)
    (r : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) :
    extAlgStalkDesc F x (extAlgGerm F x U hU
        (algebraMap ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
          (ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
            (F.obj (op U))) r)) =
      algebraMap ↑(R.stalk x)
        (ExteriorAlgebra ↑(R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x))
        (R.germ U x hU r) := by
  rw [extAlgStalkDesc_germ]
  exact ExteriorAlgebra.mapₛₗ_algebraMap _ _ r

/-- The homomorphism `extAlgStalkDesc` on the germ of a section of `F`. -/
@[simp]
theorem extAlgStalkDesc_extAlgGerm_ι (U : Opens X) (hU : x ∈ U) (m : F.obj (op U)) :
    extAlgStalkDesc F x (extAlgGerm F x U hU
        (ExteriorAlgebra.ι ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) m)) =
      ExteriorAlgebra.ι ↑(R.stalk x) (TopCat.Presheaf.germ F.presheaf U x hU m) := by
  rw [extAlgStalkDesc_germ]
  exact ExteriorAlgebra.mapₛₗ_ι _ _ m

/-- The homomorphism `extAlgStalkLift` is a left inverse of `extAlgStalkDesc` on germs. -/
private theorem extAlgStalkLift_extAlgStalkDesc_germ (U : Opens X) (hU : x ∈ U)
    (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
      (F.obj (op U))) :
    extAlgStalkLift F x (extAlgStalkDesc F x (extAlgGerm F x U hU y)) =
      extAlgGerm F x U hU y := by
  have key : (extAlgStalkLift F x).toRingHom.comp
      (((extAlgStalkDesc F x).hom).comp (extAlgGerm F x U hU)) = extAlgGerm F x U hU := by
    refine ExteriorAlgebra.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
    · exact ((congrArg (fun z ↦ extAlgStalkLift F x z)
          (extAlgStalkDesc_extAlgGerm_algebraMap F x U hU r)).trans
        ((extAlgStalkLift F x).commutes (R.germ U x hU r))).trans
        (algebraMap_extStalkAlgebra_germ F x U hU r)
    · exact ((congrArg (fun z ↦ extAlgStalkLift F x z)
          (extAlgStalkDesc_extAlgGerm_ι F x U hU m)).trans
        (extAlgStalkLift_ι F x (TopCat.Presheaf.germ F.presheaf U x hU m))).trans
        (ιExtStalkL_germ F x U hU m)
  exact DFunLike.congr_fun key y

/-- The homomorphism `extAlgStalkLift` is a left inverse of `extAlgStalkDesc`. -/
theorem extAlgStalkLift_extAlgStalkDesc (z : ↑((extAlg F).stalk x)) :
    extAlgStalkLift F x (extAlgStalkDesc F x z) = z := by
  obtain ⟨U, hU, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq (extAlg F) z
  exact extAlgStalkLift_extAlgStalkDesc_germ F x U hU y

/-- The homomorphism `extAlgStalkDesc` is injective. -/
theorem extAlgStalkDesc_injective : Function.Injective (extAlgStalkDesc F x) :=
  Function.LeftInverse.injective (extAlgStalkLift_extAlgStalkDesc F x)

/-! ### The stalk of the presheaf of sectionwise exterior powers -/

/-- The homomorphisms `⋀^n(F(U)) → ⋀^n(F_x)`, as a cocone. -/
noncomputable def extPowStalkCocone (n : ℕ) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ (extPow n F).presheaf) where
  pt := AddCommGrpCat.of
    (⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x))
  ι :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        (ExteriorAlgebra.powMapₛₗ n (R.germ U.unop.1 x U.unop.2).hom
          (germₛₗ F x U.unop.1 U.unop.2)).toAddMonoidHom
      naturality := fun U V f ↦ by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y ↦ Subtype.ext ?_)
        exact (ExteriorAlgebra.mapₛₗ_eq_comp
          (F.restrictₛₗ ((OpenNhds.inclusion x).op.map f))
          (germₛₗ F x V.unop.1 V.unop.2) (germₛₗ F x U.unop.1 U.unop.2)
          (fun r ↦ (TopCat.Presheaf.germ_res_apply' R
            ((OpenNhds.inclusion x).op.map f) x V.unop.2 r).symm)
          (fun m ↦ (TopCat.Presheaf.germ_res_apply' F.presheaf
            ((OpenNhds.inclusion x).op.map f) x V.unop.2 m).symm) _).symm }

/-- The homomorphism of groups from the stalk of `⋀^n F` to `⋀^n(F_x)`. -/
noncomputable def extPowStalkDesc (n : ℕ) :
    TopCat.Presheaf.stalk (extPow n F).presheaf x ⟶ AddCommGrpCat.of
      (⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x)) :=
  Limits.colimit.desc _ (extPowStalkCocone F x n)

/-- The map `extPowStalkDesc` with values in `⋀^n(F_x)`. -/
noncomputable def extPowStalkFun (n : ℕ)
    (t : ↑(TopCat.Presheaf.stalk (extPow n F).presheaf x)) :
    ⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x) :=
  extPowStalkDesc F x n t

/-- The map `extPowStalkFun` on a germ. -/
theorem extPowStalkFun_germ (n : ℕ) (U : Opens X) (hx : x ∈ U) (y : (extPow n F).obj (op U)) :
    extPowStalkFun F x n (TopCat.Presheaf.germ (extPow n F).presheaf U x hx y) =
      ExteriorAlgebra.powMapₛₗ n (R.germ U x hx).hom (germₛₗ F x U hx) y := by
  have h := Limits.colimit.ι_desc (extPowStalkCocone F x n) (op ⟨U, hx⟩)
  exact congrArg (fun g : (extPow n F).presheaf.obj (op U) ⟶ (extPowStalkCocone F x n).pt ↦
    ConcreteCategory.hom g y) h

/-- The map `extPowStalkFun` is linear on germs. -/
private theorem extPowStalkFun_germ_smul (n : ℕ) (U : Opens X) (hx : x ∈ U)
    (a : (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) (y : (extPow n F).obj (op U)) :
    extPowStalkFun F x n (R.germ U x hx a •
        TopCat.Presheaf.germ (extPow n F).presheaf U x hx y) =
      R.germ U x hx a •
        extPowStalkFun F x n (TopCat.Presheaf.germ (extPow n F).presheaf U x hx y) := by
  rw [← (extPow n F).germ_smul x U hx a y, extPowStalkFun_germ, extPowStalkFun_germ]
  exact map_smulₛₗ (ExteriorAlgebra.powMapₛₗ n (R.germ U x hx).hom (germₛₗ F x U hx)) a y

/-- The map `extPowStalkFun` is linear. -/
theorem extPowStalkFun_smul (n : ℕ) (r : ↑(R.stalk x))
    (t : ↑(TopCat.Presheaf.stalk (extPow n F).presheaf x)) :
    extPowStalkFun F x n (r • t) = r • extPowStalkFun F x n t := by
  obtain ⟨U, hU, r₀, y₀, rfl, rfl⟩ := exists_germ_eq_germ_eq R (extPow n F).presheaf r t
  exact extPowStalkFun_germ_smul F x n U hU _ _

/-- The linear map from the stalk of `⋀^n F` to `⋀^n(F_x)`. -/
noncomputable def extPowStalkL (n : ℕ) :
    ↑(TopCat.Presheaf.stalk (extPow n F).presheaf x) →ₗ[↑(R.stalk x)]
      ⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x) where
  toFun := extPowStalkFun F x n
  map_add' t t' := map_add _ t t'
  map_smul' r t := extPowStalkFun_smul F x n r t

/-- The linear map `extPowStalkL` on a germ. -/
theorem extPowStalkL_germ (n : ℕ) (U : Opens X) (hx : x ∈ U) (y : (extPow n F).obj (op U)) :
    extPowStalkL F x n (TopCat.Presheaf.germ (extPow n F).presheaf U x hx y) =
      ExteriorAlgebra.powMapₛₗ n (R.germ U x hx).hom (germₛₗ F x U hx) y :=
  extPowStalkFun_germ F x n U hx y

/-! ### The comparison map is bijective -/

/-- A section of `⋀^n F` with image zero in `⋀(F_x)` has germ zero. -/
theorem germ_eq_zero_of_extMapₛₗ_eq_zero (n : ℕ) (U : Opens X) (hU : x ∈ U)
    (y : ⋀[(R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)]^n (F.obj (op U)))
    (h : ExteriorAlgebra.mapₛₗ (R.germ U x hU).hom (germₛₗ F x U hU)
      (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
        (F.obj (op U))) = 0) :
    TopCat.Presheaf.germ (extPow n F).presheaf U x hU y = 0 := by
  have h0 : extAlgGerm F x U hU
      (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
        (F.obj (op U))) = extAlgGerm F x U hU 0 := by
    refine extAlgStalkDesc_injective F x ?_
    rw [extAlgStalkDesc_germ, extAlgStalkDesc_germ, h, map_zero]
  obtain ⟨W, hW, iU, iV, heq⟩ := TopCat.Presheaf.germ_eq (extAlg F) x hU hU
    (y : ExteriorAlgebra ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U))
      (F.obj (op U))) 0
    ((extAlgGerm_eq F x U hU _).symm.trans (h0.trans (extAlgGerm_eq F x U hU 0)))
  have hy : (extPow n F).presheaf.map iU.op y = 0 :=
    Subtype.ext (heq.trans (map_zero _))
  refine (TopCat.Presheaf.germ_res_apply (extPow n F).presheaf iU x hW y).symm.trans ?_
  rw [hy, map_zero]

/-- The linear map `extPowStalkL` is injective. -/
theorem extPowStalkL_injective (n : ℕ) : Function.Injective (extPowStalkL F x n) := by
  refine (injective_iff_map_eq_zero (extPowStalkL F x n)).2 fun t ht ↦ ?_
  obtain ⟨U, hU, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq (extPow n F).presheaf t
  refine germ_eq_zero_of_extMapₛₗ_eq_zero F x n U hU y ?_
  exact (ExteriorAlgebra.powMapₛₗ_coe n (R.germ U x hU).hom (germₛₗ F x U hU) y).symm.trans
    (congrArg Subtype.val ((extPowStalkL_germ F x n U hU y).symm.trans ht))

/-- The linear map `extPowStalkL` sends the germ of a product to the product of the germs. -/
theorem extPowStalkL_germ_ιMulti (n : ℕ) (U : Opens X) (hx : x ∈ U)
    (s : Fin n → F.obj (op U)) :
    extPowStalkL F x n (TopCat.Presheaf.germ (extPow n F).presheaf U x hx
        (exteriorPower.ιMulti
          ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) n s)) =
      exteriorPower.ιMulti ↑(R.stalk x) n
        fun i ↦ TopCat.Presheaf.germ F.presheaf U x hx (s i) := by
  refine Subtype.ext ?_
  refine (congrArg Subtype.val (extPowStalkL_germ F x n U hx _)).trans ?_
  refine (ExteriorAlgebra.powMapₛₗ_coe n (R.germ U x hx).hom (germₛₗ F x U hx) _).trans ?_
  refine Eq.trans (congrArg (ExteriorAlgebra.mapₛₗ (R.germ U x hx).hom (germₛₗ F x U hx))
    (exteriorPower.ιMulti_apply_coe _ n s)) ?_
  refine (ExteriorAlgebra.mapₛₗ_ιMulti (R.germ U x hx).hom (germₛₗ F x U hx) n s).trans ?_
  exact (exteriorPower.ιMulti_apply_coe ↑(R.stalk x) n _).symm

/-- The products of elements of the stalk are values of `extPowStalkL`. -/
private theorem ιMulti_mem_map_range_extPowStalkL (n : ℕ) :
    ∀ s : Fin n → ↑(TopCat.Presheaf.stalk F.presheaf x),
      ExteriorAlgebra.ιMulti ↑(R.stalk x) n s ∈
        Submodule.map
          (⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x)).subtype
          (LinearMap.range (extPowStalkL F x n)) := by
  intro s
  choose U hU t ht using fun i : Fin n ↦ TopCat.Presheaf.exists_germ_eq F.presheaf (s i)
  have hW : x ∈ (⨅ i, U i : Opens X) := by
    have h : x ∈ (↑(⨅ i, U i) : Set X) := by
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.2 hU
    exact h
  refine Submodule.mem_map.2 ⟨extPowStalkL F x n
    (TopCat.Presheaf.germ (extPow n F).presheaf (⨅ i, U i : Opens X) x hW
      (exteriorPower.ιMulti
        ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op (⨅ i, U i : Opens X))) n
        fun i ↦ F.map (homOfLE (iInf_le U i)).op (t i))), ⟨_, rfl⟩, ?_⟩
  refine Eq.trans (congrArg Subtype.val (extPowStalkL_germ_ιMulti F x n
    (⨅ i, U i : Opens X) hW (fun i ↦ F.map (homOfLE (iInf_le U i)).op (t i)))) ?_
  refine (exteriorPower.ιMulti_apply_coe ↑(R.stalk x) n _).trans ?_
  exact congrArg (ExteriorAlgebra.ιMulti ↑(R.stalk x) n) (funext fun i ↦
    (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (iInf_le U i)) x hW (t i)).trans (ht i))

/-- The linear map `extPowStalkL` is surjective. -/
theorem extPowStalkL_surjective (n : ℕ) : Function.Surjective (extPowStalkL F x n) := by
  have hwedge := ιMulti_mem_map_range_extPowStalkL F x n
  have hspan : ∀ q ∈ Submodule.span ↑(R.stalk x)
        (Set.range (ExteriorAlgebra.ιMulti ↑(R.stalk x) n
          (M := ↑(TopCat.Presheaf.stalk F.presheaf x)))),
      q ∈ Submodule.map
        (⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x)).subtype
        (LinearMap.range (extPowStalkL F x n)) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem w hw => obtain ⟨s, rfl⟩ := hw; exact hwedge s
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
  intro z
  obtain ⟨w, hw, hwz⟩ := hspan (z : ExteriorAlgebra ↑(R.stalk x)
    ↑(TopCat.Presheaf.stalk F.presheaf x))
    (by rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact z.2)
  obtain ⟨v, hv⟩ := hw
  exact ⟨v, Subtype.ext ((congrArg Subtype.val hv).trans hwz)⟩

/-- The isomorphism `(⋀^n F)_x ≅ ⋀^n(F_x)` for a presheaf of modules. -/
noncomputable def extPowStalkEquiv (n : ℕ) :
    ↑(TopCat.Presheaf.stalk (extPow n F).presheaf x) ≃ₗ[↑(R.stalk x)]
      ⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x) :=
  LinearEquiv.ofBijective (extPowStalkL F x n)
    ⟨extPowStalkL_injective F x n, extPowStalkL_surjective F x n⟩

/-- The isomorphism `extPowStalkEquiv` is `extPowStalkL`. -/
@[simp]
theorem extPowStalkEquiv_apply (n : ℕ) (t : ↑(TopCat.Presheaf.stalk (extPow n F).presheaf x)) :
    extPowStalkEquiv F x n t = extPowStalkL F x n t := rfl

/-! ### Transport along a morphism which is a stalk isomorphism -/

/-- The isomorphism `Q_x ≅ ⋀^n(F_x)` for a morphism `⋀^n F ⟶ Q` that is an isomorphism on stalks. -/
@[stacks 01CH "exterior powers", ega "0 4.1.5" "more general"]
noncomputable def extPowStalkEquivOfStalkIso (n : ℕ) {Q : PresheafOfModules.{u} (R ⋙ forget₂
CommRingCat.{u} RingCat.{u})} (φ : extPow n F ⟶ Q) (h : IsIso ((TopCat.Presheaf.stalkFunctor
AddCommGrpCat.{u} x).map ((toPresheaf _).map φ))) : ↑(TopCat.Presheaf.stalk Q.presheaf x)
≃ₗ[↑(R.stalk x)] ⋀[↑(R.stalk x)]^n ↑(TopCat.Presheaf.stalk F.presheaf x) := (stalkLinearEquiv x φ
h).symm.trans (extPowStalkEquiv F x n)

/-- The isomorphism `extPowStalkEquivOfStalkIso` sends the germ of the image of a product to the
product of the germs. -/
theorem extPowStalkEquivOfStalkIso_germ_ιMulti (n : ℕ)
    {Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    (φ : extPow n F ⟶ Q)
    (h : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toPresheaf _).map φ)))
    (U : Opens X) (hx : x ∈ U) (s : Fin n → F.obj (op U)) :
    extPowStalkEquivOfStalkIso F x n φ h (TopCat.Presheaf.germ Q.presheaf U x hx
        (φ.app (op U) (exteriorPower.ιMulti
          ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U)) n s))) =
      exteriorPower.ιMulti ↑(R.stalk x) n
        fun i ↦ TopCat.Presheaf.germ F.presheaf U x hx (s i) := by
  refine Eq.trans (congrArg (extPowStalkEquiv F x n)
    ((stalkLinearEquiv x φ h).symm_apply_eq.2 (stalkMapL_germ x φ U hx _).symm)) ?_
  exact extPowStalkL_germ_ιMulti F x n U hx s

end PresheafOfModules

end
