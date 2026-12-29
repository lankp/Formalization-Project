/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkPullbackAtAPointPair
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare

/-!
# The base-change interchange on stalks is the mate of the restriction-of-scalars square

Let `(C, J)` be a site, `Φ` a point of it and `θ : A₁ ⟶ A₂` a morphism of presheaves of
commutative rings whose underlying presheaves of rings are sheaves.  There are two adjunctions
in play:

* `DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction` (Stacks 03CZ), extension
  of scalars along `θ` left adjoint to restriction of scalars, between sheaves of modules; and
* `ModuleCat.extendRestrictScalarsAdj`, the same for modules over the stalk of `θ`.

Taking stalks at `Φ` relates them in two ways.  On the left adjoints it gives
`DCAG.Sheaves.StalkPullback.extendScalarsSheafStalkNatIso`, the interchange
`(A₂ ⊗_{A₁} F)_Φ ≅ A₂,Φ ⊗_{A₁,Φ} F_Φ`.  On the right adjoints it gives
`DCAG.Sheaves.StalkPullback.restrictScalarsSheafStalkNatIso`, which is the identity on
carriers: restriction of scalars does not change the underlying sheaf of abelian groups.

The two are mates of each other
(`DCAG.Sheaves.StalkPullback.mateEquiv_symm_restrictScalarsSheafStalkNatIso`). Consequently the
stalk of the counit of Stacks 03CZ is the multiplication map `A₂,Φ ⊗_{A₁,Φ} M_Φ → M_Φ`, read
through the interchange (`DCAG.Sheaves.StalkPullback.sheafStalk_map_counit_eq`).

## Main definitions

* `DCAG.Sheaves.StalkPullback.restrictScalarsStalkHom` and
  `restrictScalarsStalkNatIso`: the stalk of a restriction of scalars of *presheaves* of modules
  is the restriction of scalars of the stalk, naturally in the presheaf.
* `DCAG.Sheaves.StalkPullback.restrictScalarsSheafStalkNatIso`: the same for sheaves of
  modules — the square of right adjoints whose mate is the interchange.

## Implementation notes

The mate is identified through `CategoryTheory.mateEquiv_symm_eq_of_unit`, from the unit square:
the unit of `DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction` is described on
sections (`DCAG.Sheaves.RingedToposModules.forget_map_extendRestrictScalarsAdjunction_unit_app`),
while its counit is characterised only by the universal property of sheafification.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 04EH](https://stacks.math.columbia.edu/tag/04EH)
* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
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

/-! ### The stalk of a restriction of scalars -/

omit [LocallySmall.{w} C] in
/-- The stalk of `θ` carries the germ of a section `r` of `A₁` to the germ of `θ(r)`. -/
theorem stalkRingHom_ringGerm (U : C) (x : Φ.fiber.obj U) (r : A₁.obj (op U)) :
    SitePointBaseChange.stalkRingHom θ Φ (DCAG.ringGerm Φ A₁ U x r) =
      DCAG.ringGerm Φ A₂ U x ((θ.app (op U)).hom r) :=
  Φ.toPresheafFiber_naturality_apply θ U x r

/-- **The two scalar actions on the stalk correspond.**  The germ of `r • s` computed in the
restriction of scalars along `θ` is the stalk of `θ` applied to the germ of `r`, acting on the
germ of `s`. -/
theorem germ_restrictScalars_smul (M : PresheafOfModules.{w} (ringPresheaf A₂)) (U : C)
    (x : Φ.fiber.obj U) (r : A₁.obj (op U)) (s : ((restrictScalars θ).obj M).obj (op U)) :
    DCAG.germ Φ A₁ ((restrictScalars θ).obj M) U x (r • s) =
      SitePointBaseChange.stalkRingHom θ Φ (DCAG.ringGerm Φ A₁ U x r) •
        DCAG.germ Φ A₂ M U x s := by
  refine Eq.trans ?_ (congrArg (fun t : DCAG.ringFiber Φ A₂ => t • DCAG.germ Φ A₂ M U x s)
    (stalkRingHom_ringGerm Φ θ U x r).symm)
  exact DCAG.germ_smul U x ((θ.app (op U)).hom r) s

/-- **The comparison map from the stalk of a restriction of scalars to the restriction of
scalars of the stalk.**  It is the identity on carriers. -/
def restrictScalarsStalkHom (M : PresheafOfModules.{w} (ringPresheaf A₂)) :
    (DCAG.presheafModuleFiberOfCommRing Φ A₁).obj ((restrictScalars θ).obj M) ⟶
      (ModuleCat.restrictScalars.{w} (SitePointBaseChange.stalkRingHom θ Φ)).obj
        ((DCAG.presheafModuleFiberOfCommRing Φ A₂).obj M) :=
  ConcreteCategory.ofHom (C := ModuleCat.{w} (DCAG.ringFiber Φ A₁))
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => by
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

/-- On underlying abelian groups the comparison map is the identity. -/
theorem forget₂_map_restrictScalarsStalkHom (M : PresheafOfModules.{w} (ringPresheaf A₂)) :
    (forget₂ (ModuleCat.{w} (DCAG.ringFiber Φ A₁)) AddCommGrpCat.{w}).map
        (restrictScalarsStalkHom Φ θ M) = 𝟙 _ := by
  ext m
  rfl

/-- The comparison map is an isomorphism. -/
instance isIso_restrictScalarsStalkHom (M : PresheafOfModules.{w} (ringPresheaf A₂)) :
    IsIso (restrictScalarsStalkHom Φ θ M) := by
  rw [← isIso_iff_of_reflects_iso _
      (forget₂ (ModuleCat.{w} (DCAG.ringFiber Φ A₁)) AddCommGrpCat.{w}),
    forget₂_map_restrictScalarsStalkHom]
  exact IsIso.id _

/-- The comparison map is natural in the presheaf of modules. -/
theorem restrictScalarsStalkHom_naturality
    {M N : PresheafOfModules.{w} (ringPresheaf A₂)} (f : M ⟶ N) :
    (DCAG.presheafModuleFiberOfCommRing Φ A₁).map ((restrictScalars θ).map f) ≫
        restrictScalarsStalkHom Φ θ N =
      restrictScalarsStalkHom Φ θ M ≫
        (ModuleCat.restrictScalars.{w} (SitePointBaseChange.stalkRingHom θ Φ)).map
          ((DCAG.presheafModuleFiberOfCommRing Φ A₂).map f) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  obtain ⟨U, x, s, rfl⟩ := DCAG.germ_jointly_surjective (O := A₁)
    (M := (restrictScalars θ).obj M) m
  exact (DCAG.germ_naturality Φ A₁ ((restrictScalars θ).obj M)
      ((restrictScalars θ).map f) U x s).trans
    (DCAG.germ_naturality Φ A₂ M f U x s).symm

/-! ### The interchange as a mate -/

section Mate

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **The stalk of a restriction of scalars of sheaves of modules is the restriction of scalars
of the stalk**, at a point of a site: the square of right adjoints whose mate is the
interchange `DCAG.Sheaves.StalkPullback.extendScalarsSheafStalkNatIso`. -/
def restrictScalarsSheafStalkNatIso :
    SheafOfModules.restrictScalars.{w} (commRingSheafMap J θ h₁ h₂) ⋙ sheafStalk Φ A₁ h₁ ≅
      sheafStalk Φ A₂ h₂ ⋙
        ModuleCat.restrictScalars.{w} (SitePointBaseChange.stalkRingHom θ Φ) :=
  NatIso.ofComponents (fun M => @asIso _ _ _ _ (restrictScalarsStalkHom Φ θ M.val)
      (isIso_restrictScalarsStalkHom Φ θ M.val))
    fun f => restrictScalarsStalkHom_naturality Φ θ f.val

end Mate

end DCAG.Sheaves.StalkPullback

end

end
