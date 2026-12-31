/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkPullbackAtAPointPair
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare

/-!
# Stalks and restriction of scalars
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.RingedToposModules
open DCAG.PresheafOfModules.ChangeOfRings
open scoped TensorProduct ChangeOfRings

universe w v u

noncomputable section

namespace DCAG.Sheaves.StalkPullback

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

omit [LocallySmall.{w} C] in
/-- The stalk of `θ` takes the germ of `r` to that of `θ(r)`. -/
theorem stalkRingHom_ringGerm (U : C) (x : Φ.fiber.obj U) (r : A₁.obj (op U)) :
    SitePointBaseChange.stalkRingHom θ Φ (DCAG.ringGerm Φ A₁ U x r) =
      DCAG.ringGerm Φ A₂ U x ((θ.app (op U)).hom r) :=
  Φ.toPresheafFiber_naturality_apply θ U x r

/-- The germ of `r • s` is the germ of `θ(r)` times that of `s`. -/
theorem germ_restrictScalars_smul (M : PresheafOfModules.{w} (ringPresheaf A₂)) (U : C)
    (x : Φ.fiber.obj U) (r : A₁.obj (op U)) (s : ((restrictScalars θ).obj M).obj (op U)) :
    DCAG.germ Φ A₁ ((restrictScalars θ).obj M) U x (r • s) =
      SitePointBaseChange.stalkRingHom θ Φ (DCAG.ringGerm Φ A₁ U x r) •
        DCAG.germ Φ A₂ M U x s := by
  refine Eq.trans ?_ (congrArg (fun t : DCAG.ringFiber Φ A₂ ↦ t • DCAG.germ Φ A₂ M U x s)
    (stalkRingHom_ringGerm Φ θ U x r).symm)
  exact DCAG.germ_smul U x ((θ.app (op U)).hom r) s

/-- The morphism from the stalk of a restriction of scalars to the restriction of scalars of the
stalk. -/
def restrictScalarsStalkHom (M : PresheafOfModules.{w} (ringPresheaf A₂)) :
    (DCAG.presheafModuleFiberOfCommRing Φ A₁).obj ((restrictScalars θ).obj M) ⟶
      (ModuleCat.restrictScalars.{w} (SitePointBaseChange.stalkRingHom θ Φ)).obj
        ((DCAG.presheafModuleFiberOfCommRing Φ A₂).obj M) :=
  ConcreteCategory.ofHom (C := ModuleCat.{w} (DCAG.ringFiber Φ A₁))
    { toFun := fun m ↦ m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        obtain ⟨U, x, s, hs⟩ := DCAG.germ_jointly_surjective (O := A₁)
          (M := (restrictScalars θ).obj M) m
        obtain ⟨V, y, ρ, hρ⟩ := DCAG.ringGerm_jointly_surjective (O := A₁) r
        obtain ⟨W, z, a, b, ha, hb⟩ := DCAG.exists_common_nbhd (Φ := Φ) x y
        have hs' : DCAG.germ Φ A₁ ((restrictScalars θ).obj M) W z
            (((restrictScalars θ).obj M).restrictₛₗ a.op s) = m := by
          rw [← DCAG.germ_w a z s, ha, hs]
        have hρ' : DCAG.ringGerm Φ A₁ W z (A₁.map b.op ρ) = r := by
          rw [← DCAG.ringGerm_w b z ρ, hb, hρ]
        rw [← hs', ← hρ', ← DCAG.germ_smul W z]
        exact germ_restrictScalars_smul Φ θ M W z (A₁.map b.op ρ) _ }

/-- `restrictScalarsStalkHom` is the identity on the abelian groups. -/
theorem forget₂_map_restrictScalarsStalkHom (M : PresheafOfModules.{w} (ringPresheaf A₂)) :
    (forget₂ (ModuleCat.{w} (DCAG.ringFiber Φ A₁)) AddCommGrpCat.{w}).map
        (restrictScalarsStalkHom Φ θ M) = 𝟙 _ := by
  ext m
  rfl

/-- `restrictScalarsStalkHom` is an isomorphism. -/
instance isIso_restrictScalarsStalkHom (M : PresheafOfModules.{w} (ringPresheaf A₂)) :
    IsIso (restrictScalarsStalkHom Φ θ M) := by
  rw [← isIso_iff_of_reflects_iso _
      (forget₂ (ModuleCat.{w} (DCAG.ringFiber Φ A₁)) AddCommGrpCat.{w}),
    forget₂_map_restrictScalarsStalkHom]
  exact IsIso.id _

/-- `restrictScalarsStalkHom` is natural. -/
theorem restrictScalarsStalkHom_naturality
    {M N : PresheafOfModules.{w} (ringPresheaf A₂)} (f : M ⟶ N) :
    (DCAG.presheafModuleFiberOfCommRing Φ A₁).map ((restrictScalars θ).map f) ≫
        restrictScalarsStalkHom Φ θ N =
      restrictScalarsStalkHom Φ θ M ≫
        (ModuleCat.restrictScalars.{w} (SitePointBaseChange.stalkRingHom θ Φ)).map
          ((DCAG.presheafModuleFiberOfCommRing Φ A₂).map f) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  obtain ⟨U, x, s, rfl⟩ := DCAG.germ_jointly_surjective (O := A₁)
    (M := (restrictScalars θ).obj M) m
  exact (DCAG.germ_naturality Φ A₁ ((restrictScalars θ).obj M)
      ((restrictScalars θ).map f) U x s).trans
    (DCAG.germ_naturality Φ A₂ M f U x s).symm

section Mate

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Stalks of sheaves of modules commute with restriction of scalars. -/
def restrictScalarsSheafStalkNatIso :
    SheafOfModules.restrictScalars.{w} (commRingSheafMap J θ h₁ h₂) ⋙ sheafStalk Φ A₁ h₁ ≅
      sheafStalk Φ A₂ h₂ ⋙
        ModuleCat.restrictScalars.{w} (SitePointBaseChange.stalkRingHom θ Φ) :=
  NatIso.ofComponents (fun M ↦ @asIso _ _ _ _ (restrictScalarsStalkHom Φ θ M.val)
      (isIso_restrictScalarsStalkHom Φ θ M.val))
    fun f ↦ restrictScalarsStalkHom_naturality Φ θ f.val

end Mate

end DCAG.Sheaves.StalkPullback
