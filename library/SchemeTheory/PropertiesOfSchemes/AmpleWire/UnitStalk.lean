/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleWire/UnitStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePowers.QuasiAffine

/-!
# The stalk of the structure sheaf as a module

The stalk at `x` of `𝒪_X`, taken in abelian groups, is the ring `𝒪_{X,x}`, linearly over it.  So the
section `1` of `𝒪_X` vanishes nowhere.

## Main definitions

* `DCAG.Ample.unitModule X`: `𝒪_X` as a module over itself.
* `DCAG.Ample.unitStalkEquiv`: the identification of the stalks.
* `DCAG.Ample.unitBasis X`: the section `1`, which vanishes nowhere and generates `Γ(X, 𝒪_X)`.

## References

* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Limits
open DCAG.ModuleStalk

universe u

namespace DCAG.Ample

/-- The structure sheaf `𝒪_X` as a module over itself. -/
noncomputable abbrev unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The forgetful functor from commutative rings to abelian groups, through rings. -/
noncomputable abbrev forgetCommRingToAb : CommRingCat.{u} ⥤ Ab.{u} :=
  forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} Ab.{u}

variable (X : Scheme.{u}) (x : X)

/-- The stalk of `𝒪_X` in abelian groups is the additive group of its stalk in rings. -/
noncomputable def unitStalkIso :
    TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x ≅
      forgetCommRingToAb.obj (X.presheaf.stalk x) :=
  (preservesColimitIso forgetCommRingToAb ((OpenNhds.inclusion x).op ⋙ X.presheaf)).symm

/-- The map of `unitStalkIso` to `𝒪_{X,x}`. -/
noncomputable def unitStalkFun :
    TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x → X.presheaf.stalk x :=
  fun m ↦ (unitStalkIso X x).hom m

/-- The map of `unitStalkIso` takes the germ of a section to its germ in `𝒪_{X,x}`. -/
theorem unitStalkFun_germ (U : X.Opens) (hx : x ∈ U) (t : Γ(unitModule X, U)) :
    unitStalkFun X x (((unitModule X).presheaf.germ U x hx).hom t) =
      (X.presheaf.germ U x hx).hom (show Γ(X, U) from t) :=
  ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv (G := forgetCommRingToAb)
      (F := (OpenNhds.inclusion x).op ⋙ X.presheaf) (j := op ⟨U, hx⟩)) t

/-- `unitStalkFun_germ` for global sections. -/
theorem unitStalkFun_Γgerm (t : Γ(unitModule X, ⊤)) :
    unitStalkFun X x (((unitModule X).presheaf.Γgerm x).hom t) =
      (X.presheaf.Γgerm x).hom (show Γ(X, ⊤) from t) :=
  unitStalkFun_germ X x ⊤ True.intro t

/-- `unitStalkFun` is additive. -/
theorem unitStalkFun_add (m m' : TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x) :
    unitStalkFun X x (m + m') = unitStalkFun X x m + unitStalkFun X x m' := map_add _ m m'

/-- Restricting a section to a smaller neighbourhood of `y` does not change its germ. -/
private theorem germ_res_eq_of_germ_eq {C : Type*} [Category C] [HasColimits C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] {T : TopCat} (F : T.Presheaf C) {y : T} {V W : Opens T} (h : W ≤ V)
    (hyW : y ∈ W) {t : ToType (F.obj (op V))} {m : ToType (F.stalk y)}
    (ht : ConcreteCategory.hom (F.germ V y (h hyW)) t = m) :
    ConcreteCategory.hom (F.germ W y hyW) (ConcreteCategory.hom (F.map (homOfLE h).op) t) = m := by
  rw [TopCat.Presheaf.germ_res_apply, ht]

/-- The map of `unitStalkIso` is linear over `𝒪_{X,x}`. -/
theorem unitStalkFun_smul (r : X.presheaf.stalk x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x) :
    unitStalkFun X x (r • m) = r * unitStalkFun X x m := by
  obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (unitModule X).presheaf m
  obtain ⟨W, hxW, a, ha⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  have hxU : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  have hm := germ_res_eq_of_germ_eq (unitModule X).presheaf (inf_le_left : V ⊓ W ≤ V) hxU ht
  have hr := germ_res_eq_of_germ_eq X.presheaf (inf_le_right : V ⊓ W ≤ W) hxU ha
  rw [← hm, ← hr, ← germ_smul, unitStalkFun_germ, unitStalkFun_germ]
  exact map_mul (X.presheaf.germ (V ⊓ W) x hxU).hom _ _

/-- The stalk at `x` of `𝒪_X` as a module over itself is `𝒪_{X,x}` as a module over itself. -/
noncomputable def unitStalkEquiv :
    TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x ≃ₗ[X.presheaf.stalk x]
      X.presheaf.stalk x where
  toFun := unitStalkFun X x
  map_add' := unitStalkFun_add X x
  map_smul' r m := (unitStalkFun_smul X x r m).trans (smul_eq_mul r (unitStalkFun X x m)).symm
  invFun y := (unitStalkIso X x).inv y
  left_inv m := ConcreteCategory.congr_hom (unitStalkIso X x).hom_inv_id m
  right_inv y := ConcreteCategory.congr_hom (unitStalkIso X x).inv_hom_id y

/-- `unitStalkEquiv` is given by `unitStalkFun`. -/
@[simp] theorem unitStalkEquiv_apply
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x) :
    unitStalkEquiv X x m = unitStalkFun X x m := rfl

/-- The map of `unitStalkIso` takes `𝔪_x · (𝒪_X)_x` into `𝔪_x`. -/
theorem mem_maximalIdeal_of_mem_maximalSmul
    {m : TopCat.Presheaf.stalk (C := Ab.{u}) (unitModule X).presheaf x}
    (hm : m ∈ maximalSmul (unitModule X) x) :
    unitStalkFun X x m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro s hs n _
    rw [unitStalkFun_smul]
    exact Ideal.mul_mem_right _ _ hs
  · intro y z hy hz
    rw [unitStalkFun_add]
    exact add_mem hy hz

/-- The germ of the section `1` at a point `x` is not in `𝔪_x · (𝒪_X)_x`. -/
theorem Γgerm_notMem_maximalSmul_of_eq_one (t : Γ(unitModule X, ⊤))
    (ht : (1 : Γ(X, ⊤)) = show Γ(X, ⊤) from t) :
    ((unitModule X).presheaf.Γgerm x).hom t ∉ maximalSmul (unitModule X) x := by
  intro h
  have hmem := mem_maximalIdeal_of_mem_maximalSmul X x h
  rw [unitStalkFun_Γgerm, ← ht, map_one] at hmem
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one hmem

/-- Multiplying the unit section of `𝒪_X` by a global section `r` gives back `r`. -/
theorem smul_unitModule_one (r : Γ(X, ⊤)) :
    (r • (show Γ(unitModule X, ⊤) from (1 : Γ(X, ⊤))) : Γ(unitModule X, ⊤)) =
      show Γ(unitModule X, ⊤) from r := mul_one r

/-- The section `1` of `𝒪_X` vanishes nowhere, and every global section is a multiple of it. -/
noncomputable def unitBasis : NonvanishingBasis (unitModule X) where
  gen := show Γ(unitModule X, ⊤) from (1 : Γ(X, ⊤))
  nonvanishing :=
    Set.eq_univ_of_forall fun y ↦ Γgerm_notMem_maximalSmul_of_eq_one X y _ rfl
  surjective t := ⟨_, smul_unitModule_one X (show Γ(X, ⊤) from t)⟩

end DCAG.Ample
