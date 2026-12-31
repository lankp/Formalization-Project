/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/SemilinearStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Semilinear maps on the stalks of presheaves of modules

## Main definitions

* `SemilinearStalk.stalkMap`: let `ρ : R ⟶ R'` be a morphism of presheaves of rings. The map on
  stalks of a morphism from an `R`-module to an `R'`-module.
* `SemilinearStalk.commStalkRingEquiv`: the stalks of a presheaf of commutative rings as a
  presheaf of rings and as one of commutative rings agree.

## Main results

* `SemilinearStalk.stalkMap_smul`: the map on stalks is semilinear.
* `SemilinearStalk.comm_smul_eq`: the two stalks of a presheaf of commutative rings act in the
  same way on the stalk of a module.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Limits Opposite
universe u

namespace SemilinearStalk

/-- An element of the stalk of a presheaf of rings and one of the stalk of a presheaf of abelian
groups are the germs of sections over a common open neighbourhood. -/
private theorem exists_germ_eq_pair {X : TopCat.{u}} (F : TopCat.Presheaf RingCat.{u} X)
    (G : TopCat.Presheaf Ab.{u} X) {x : X} (s : F.stalk x) (t : G.stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (a : F.obj (op U)) (m : G.obj (op U)),
      F.germ U x hx a = s ∧ G.germ U x hx m = t := by
  obtain ⟨U₁, hU₁, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq F s
  obtain ⟨U₂, hU₂, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G t
  exact ⟨U₁ ⊓ U₂, ⟨hU₁, hU₂⟩, F.map (homOfLE inf_le_left).op a, G.map (homOfLE inf_le_right).op m,
    TopCat.Presheaf.germ_res_apply F _ x _ a, TopCat.Presheaf.germ_res_apply G _ x _ m⟩

section StalkMap

variable {X : TopCat.{u}} {R R' : TopCat.Presheaf RingCat.{u} X} (ρ : R ⟶ R')
  {M : PresheafOfModules.{u} R} {N : PresheafOfModules.{u} R'}
  (φ : M ⟶ (PresheafOfModules.restrictScalars ρ).obj N) (x : X)

/-- The map on the stalks at `x` of a morphism from an `R`-module to an `R'`-module over `ρ : R ⟶
R'`. -/
noncomputable def stalkMap :
    TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x ⟶
      TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} x).map ((PresheafOfModules.toPresheaf R).map φ)

/-- The map `R_x ⟶ R'_x` given by `ρ`. -/
noncomputable def ringStalkMap : R.stalk x ⟶ R'.stalk x :=
  (TopCat.Presheaf.stalkFunctor RingCat.{u} x).map ρ

/-- The map `M_x ⟶ N_x` sends the germ of `m` to the germ of its image. -/
theorem stalkMap_germ (U : Opens X) (hx : x ∈ U) (m : M.obj (op U)) :
    stalkMap ρ φ x (TopCat.Presheaf.germ M.presheaf U x hx m)
      = TopCat.Presheaf.germ N.presheaf U x hx (PresheafOfModules.Hom.app φ (op U) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf R).map φ) m

/-- The map `R_x ⟶ R'_x` sends the germ of `r` to the germ of `ρ(r)`. -/
theorem ringStalkMap_germ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) :
    ringStalkMap ρ x (R.germ U x hx r) = R'.germ U x hx (ρ.app (op U) r) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ρ r

/-- The map `M_x ⟶ N_x` is semilinear over `R_x ⟶ R'_x`, for germs of sections. -/
theorem stalkMap_germ_smul (U : Opens X) (hx : x ∈ U) (a : R.obj (op U)) (m : M.obj (op U)) :
    stalkMap ρ φ x (TopCat.Presheaf.germ M.presheaf U x hx (a • m))
      = ringStalkMap ρ x (R.germ U x hx a) •
        stalkMap ρ φ x (TopCat.Presheaf.germ M.presheaf U x hx m) := by
  rw [stalkMap_germ, stalkMap_germ, ringStalkMap_germ,
    (PresheafOfModules.Hom.app φ (op U)).hom.map_smul]
  exact PresheafOfModules.germ_ringCat_smul N x U hx _ _

/-- The map `M_x ⟶ N_x` is semilinear over `R_x ⟶ R'_x`. -/
theorem stalkMap_smul (r : R.stalk x) (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    stalkMap ρ φ x (r • m) = ringStalkMap ρ x r • stalkMap ρ φ x m := by
  obtain ⟨U, hx, a, n, rfl, rfl⟩ := exists_germ_eq_pair R M.presheaf r m
  exact (congrArg (stalkMap ρ φ x) (PresheafOfModules.germ_ringCat_smul M x U hx a n)).symm.trans
    (stalkMap_germ_smul ρ φ x U hx a n)

end StalkMap

section RestrictScalars

variable {X : TopCat.{u}} {R R' : TopCat.Presheaf RingCat.{u} X} (ι : R ⟶ R')
  (N : PresheafOfModules.{u} R') (x : X)

/-- The `R_x`-module structure on the stalk of an `R'`-module given by restriction of scalars along
`ι : R ⟶ R'`. -/
@[instance_reducible] noncomputable def restrictScalarsStalkModule :
    Module (R.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x) :=
  inferInstanceAs (Module (R.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u})
      ((PresheafOfModules.restrictScalars ι).obj N).presheaf x))

/-- The action of `R_x` on the stalk of an `R'`-module is that of `R'_x` along `R_x ⟶ R'_x`. -/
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

section CommRing

variable {X : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} X) (x : X)

/-- The stalk of a presheaf of commutative rings as a presheaf of rings is its stalk as a presheaf
of commutative rings. -/
noncomputable def commStalkIso :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x ≅
      (forget₂ CommRingCat.{u} RingCat.{u}).obj
        (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R x) :=
  (preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R)).symm

/-- The stalk of a presheaf of commutative rings as a presheaf of rings is its stalk as a presheaf
of commutative rings, as an equivalence of rings. -/
noncomputable def commStalkRingEquiv :
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x) ≃+*
      ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R x) :=
  (commStalkIso R x).ringCatIsoToRingEquiv

/-- The equivalence between the two stalks of a presheaf of commutative rings preserves germs. -/
theorem commStalkRingEquiv_germ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) :
    commStalkRingEquiv R x
        (TopCat.Presheaf.germ (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r)
      = R.germ U x hx r :=
  congrArg (fun φ ↦ (ConcreteCategory.hom φ) r) <| ι_preservesColimitIso_inv
    (forget₂ CommRingCat.{u} RingCat.{u}) ((OpenNhds.inclusion x).op ⋙ R) (op ⟨U, hx⟩)

/-- The two stalks of a presheaf of commutative rings act in the same way on a germ of a module. -/
theorem comm_smul_germ (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) (m : M.obj (op U)) :
    R.germ U x hx r • TopCat.Presheaf.germ M.presheaf U x hx m
      = TopCat.Presheaf.germ (C := RingCat.{u}) (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r •
        TopCat.Presheaf.germ M.presheaf U x hx m :=
  (PresheafOfModules.germ_smul M x U hx r m).symm.trans
    (PresheafOfModules.germ_ringCat_smul M x U hx r m)

/-- The two stalks of a presheaf of commutative rings act in the same way on the stalk of a module.
-/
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
