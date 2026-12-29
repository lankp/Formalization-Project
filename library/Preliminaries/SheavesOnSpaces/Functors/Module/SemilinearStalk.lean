/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/SemilinearStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Tags.StacksAttribute

/-!
# Semilinear identifications of stalks of pullback sheaves of modules

Let `f : X ⟶ Y` be a continuous map, `O` a presheaf of rings on `Y` and `G` a presheaf of
`O`-modules. The isomorphism `TopCat.Presheaf.stalkPullbackIso` identifies the stalks at `x` of
the pullbacks `DCAG.PresheafOfModules.Pullback.pullbackRing` of `O` and
`DCAG.PresheafOfModules.Pullback.pullbackAb` of `G` with the stalks of `O` and `G` at `f x`.
These identifications are compatible with the scalar action: `θ_G (a • m) = θ_O a • θ_G m`.

## Main results

* `SemilinearStalk.stalkMap_smul`: a morphism `φ : M ⟶ (restrictScalars ρ).obj N` of
  presheaves of modules over a morphism `ρ : R ⟶ R'` of presheaves of rings induces a map on
  stalks which is semilinear over the stalk map of `ρ`.
* `SemilinearStalk.restrictScalars_stalk_smul`: the action of `R_x` on the stalk of `N`
  obtained by restricting scalars along `ι : R ⟶ R'` is the action of `R'_x` along the stalk
  map of `ι`.
* `SemilinearStalk.comm_smul_eq`: the actions on a stalk of the `CommRingCat`-valued and the
  `RingCat`-valued stalks of a presheaf of commutative rings agree.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Limits Opposite
universe u

namespace SemilinearStalk

/-- A stalk element of a ring-valued and one of an `Ab`-valued presheaf are germs of sections
over a common open neighbourhood. -/
private theorem exists_germ_eq_pair {X : TopCat.{u}} (F : TopCat.Presheaf RingCat.{u} X)
    (G : TopCat.Presheaf Ab.{u} X) {x : X} (s : F.stalk x) (t : G.stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (a : F.obj (op U)) (m : G.obj (op U)),
      F.germ U x hx a = s ∧ G.germ U x hx m = t := by
  obtain ⟨U₁, hU₁, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq F s
  obtain ⟨U₂, hU₂, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G t
  exact ⟨U₁ ⊓ U₂, ⟨hU₁, hU₂⟩, F.map (homOfLE inf_le_left).op a, G.map (homOfLE inf_le_right).op m,
    TopCat.Presheaf.germ_res_apply F _ x _ a, TopCat.Presheaf.germ_res_apply G _ x _ m⟩

/-! ### Semilinearity of a stalk map along a restriction of scalars -/

section StalkMap

variable {X : TopCat.{u}} {R R' : TopCat.Presheaf RingCat.{u} X} (ρ : R ⟶ R')
  {M : PresheafOfModules.{u} R} {N : PresheafOfModules.{u} R'}
  (φ : M ⟶ (PresheafOfModules.restrictScalars ρ).obj N) (x : X)

/-- The map on stalks of abelian groups induced by a morphism of presheaves of modules
along a restriction of scalars. -/
noncomputable def stalkMap :
    TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x ⟶
      TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} x).map ((PresheafOfModules.toPresheaf R).map φ)

/-- The map on stalks of rings induced by `ρ`. -/
noncomputable def ringStalkMap : R.stalk x ⟶ R'.stalk x :=
  (TopCat.Presheaf.stalkFunctor RingCat.{u} x).map ρ

/-- Germwise description of `stalkMap`. -/
theorem stalkMap_germ (U : Opens X) (hx : x ∈ U) (m : M.obj (op U)) :
    stalkMap ρ φ x (TopCat.Presheaf.germ M.presheaf U x hx m)
      = TopCat.Presheaf.germ N.presheaf U x hx (PresheafOfModules.Hom.app φ (op U) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf R).map φ) m

/-- Germwise description of `ringStalkMap`. -/
theorem ringStalkMap_germ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) :
    ringStalkMap ρ x (R.germ U x hx r) = R'.germ U x hx (ρ.app (op U) r) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ρ r

/-- Semilinearity of `stalkMap` on germs. -/
theorem stalkMap_germ_smul (U : Opens X) (hx : x ∈ U) (a : R.obj (op U)) (m : M.obj (op U)) :
    stalkMap ρ φ x (TopCat.Presheaf.germ M.presheaf U x hx (a • m))
      = ringStalkMap ρ x (R.germ U x hx a) •
        stalkMap ρ φ x (TopCat.Presheaf.germ M.presheaf U x hx m) := by
  rw [stalkMap_germ, stalkMap_germ, ringStalkMap_germ,
    (PresheafOfModules.Hom.app φ (op U)).hom.map_smul]
  exact PresheafOfModules.germ_ringCat_smul N x U hx _ _

/-- **Semilinearity of `stalkMap`.**  A morphism of presheaves of modules over a morphism
`ρ` of presheaves of rings induces a stalk map which is semilinear over `ringStalkMap ρ`. -/
theorem stalkMap_smul (r : R.stalk x) (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    stalkMap ρ φ x (r • m) = ringStalkMap ρ x r • stalkMap ρ φ x m := by
  obtain ⟨U, hx, a, n, rfl, rfl⟩ := exists_germ_eq_pair R M.presheaf r m
  have key := stalkMap_germ_smul ρ φ x U hx a n
  erw [PresheafOfModules.germ_ringCat_smul M x U hx] at key
  exact key

end StalkMap

/-! ### Restriction of scalars does not change the stalk -/

section RestrictScalars

variable {X : TopCat.{u}} {R R' : TopCat.Presheaf RingCat.{u} X} (ι : R ⟶ R')
  (N : PresheafOfModules.{u} R') (x : X)

/-- The `R_x`-module structure on the stalk of `N` at `x` obtained by restricting scalars
along `ι`: the `R_x`-action on the stalk of `(restrictScalars ι).obj N`. -/
@[instance_reducible] noncomputable def restrictScalarsStalkModule :
    Module (R.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x) :=
  inferInstanceAs (Module (R.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u})
      ((PresheafOfModules.restrictScalars ι).obj N).presheaf x))

/-- The `R_x`-action on the stalk of `N` obtained by restricting scalars along `ι` is the
`R'_x`-action along `ringStalkMap ι`. -/
theorem restrictScalars_stalk_smul (r : R.stalk x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x) :
    letI := restrictScalarsStalkModule ι N x
    r • m = ringStalkMap ι x r • m := by
  have h := stalkMap_smul ι (𝟙 ((PresheafOfModules.restrictScalars ι).obj N)) x r m
  have e : stalkMap ι (𝟙 ((PresheafOfModules.restrictScalars ι).obj N)) x
      = 𝟙 (TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x) := by
    rw [stalkMap, CategoryTheory.Functor.map_id]
    exact (TopCat.Presheaf.stalkFunctor Ab.{u} x).map_id _
  rwa [e] at h

end RestrictScalars

/-! ### Comparing the `CommRingCat` and `RingCat` stalk actions

Mathlib puts two module structures on the stalk of a presheaf of modules `M` over
`R ⋙ forget₂ CommRingCat.{u} RingCat.{u}`: one over the `RingCat`-valued stalk of `R ⋙ forget₂`
(`PresheafOfModules.germ_ringCat_smul`) and one over the `CommRingCat`-valued stalk of `R`
(`PresheafOfModules.germ_smul`). They agree through the canonical comparison isomorphism. -/

section CommRing

variable {X : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} X) (x : X)

/-- The comparison isomorphism `(R ⋙ forget₂)_x ≅ R_x` given by the preservation of the
filtered colimit computing the stalk by `forget₂ CommRingCat RingCat`. -/
noncomputable def commStalkIso :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x ≅
      (forget₂ CommRingCat.{u} RingCat.{u}).obj
        (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R x) :=
  (preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R)).symm

/-- `commStalkIso` as a ring equivalence of the underlying rings. -/
noncomputable def commStalkRingEquiv :
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x) ≃+*
      ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R x) :=
  (commStalkIso R x).ringCatIsoToRingEquiv

/-- `commStalkRingEquiv` matches the germ maps. -/
theorem commStalkRingEquiv_germ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) :
    commStalkRingEquiv R x
        (TopCat.Presheaf.germ (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r)
      = R.germ U x hx r :=
  congrArg (fun φ ↦ (ConcreteCategory.hom φ) r) <| ι_preservesColimitIso_inv
    (forget₂ CommRingCat.{u} RingCat.{u}) ((OpenNhds.inclusion x).op ⋙ R) (op ⟨U, hx⟩)

/-- On germs the two stalk actions agree. -/
theorem comm_smul_germ (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) (m : M.obj (op U)) :
    R.germ U x hx r • TopCat.Presheaf.germ M.presheaf U x hx m
      = TopCat.Presheaf.germ (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r •
        TopCat.Presheaf.germ M.presheaf U x hx m :=
  (PresheafOfModules.germ_smul M x U hx r m).symm.trans
    (PresheafOfModules.germ_ringCat_smul M x U hx r m)

/-- **The `CommRingCat` and `RingCat` stalk actions agree** through `commStalkRingEquiv`. -/
theorem comm_smul_eq (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (s : TopCat.Presheaf.stalk (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    commStalkRingEquiv R x s • m = s • m := by
  obtain ⟨U, hx, r, n, rfl, rfl⟩ :=
    exists_germ_eq_pair (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) M.presheaf s m
  rw [commStalkRingEquiv_germ]
  exact comm_smul_germ R x M U hx _ _

end CommRing

end SemilinearStalk
