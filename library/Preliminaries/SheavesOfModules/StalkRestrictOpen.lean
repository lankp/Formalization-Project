/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkRestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.SheavesOfModules.Colimits

/-!
# Stalks of the restriction to an open set

## Main definitions

* `DCAG.SheafOfModules.restrictStalkRingIso`: the stalk of the restriction of a sheaf of rings is
  that of the sheaf.
* `DCAG.SheafOfModules.stalkRestrictIso`: the stalk of the restriction of a module is that of the
  module.
* `DCAG.SheafOfModules.stalkRestrictNatIso`: the isomorphism `stalkRestrictIso`, natural in the
  module.
* `AlgebraicGeometry.RingedSpace.restrictModulesStalkRingIso`: the stalk of the structure sheaf of
  an open subspace `U` at `y` is that of `W` at `y`.
* `AlgebraicGeometry.RingedSpace.restrictModulesStalkNatIso`: the stalk of the restriction of a
  module to an open subspace `U` at `y` is that of the module at `y`.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

/-! ### The stalk of a morphism of sheaves of modules, on germs -/

section Germ

variable {X : TopCat.{u}} {R : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (x : X)

/-- On stalks, a morphism of modules sends the germ of a section to that of its image. -/
theorem stalkFunctor_map_germ_apply {M N : _root_.SheafOfModules.{u} R} (g : M ⟶ N)
    (U : Opens X) (hx : x ∈ U) (m : M.val.obj (op U)) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor R x).map g
        (TopCat.Presheaf.germ M.val.presheaf U x hx m) =
      TopCat.Presheaf.germ N.val.presheaf U x hx (g.val.app (op U) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf R.obj).map g.val) m

end Germ

/-! ### The two stalk identifications -/

variable {Y Z : TopCat.{u}} {f : Z ⟶ Y} (hf : IsOpenEmbedding f)
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u}) (z : Z)

/-- The stalk of the restriction of a sheaf of rings is that of the sheaf. -/
def restrictStalkRingIso :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (restrictSheafOfRings hf O).obj z ≅
      TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj (f z) :=
  PresheafedSpace.restrictStalkIso (⟨Y, O.obj⟩ : PresheafedSpace RingCat.{u}) hf z

/-- The isomorphism `restrictStalkRingIso` sends germs to germs. -/
theorem restrictStalkRingIso_hom_germ_apply (V : Opens Z) (hz : z ∈ V)
    (r : (restrictSheafOfRings hf O).obj.obj (op V)) :
    (restrictStalkRingIso hf O z).hom
        (TopCat.Presheaf.germ (restrictSheafOfRings hf O).obj V z hz r) =
      TopCat.Presheaf.germ O.obj (hf.functor.obj V) (f z) ⟨z, hz, rfl⟩ r :=
  PresheafedSpace.restrictStalkIso_hom_eq_germ_apply
    (⟨Y, O.obj⟩ : PresheafedSpace RingCat.{u}) hf V z hz r

variable (M : _root_.SheafOfModules.{u} O)

/-- The stalk of the restriction of a module is that of the module, as a group. -/
def restrictStalkAddIso :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf z ≅
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf (f z) :=
  PresheafedSpace.restrictStalkIso (⟨Y, M.val.presheaf⟩ : PresheafedSpace AddCommGrpCat.{u}) hf z

/-- The isomorphism `restrictStalkAddIso` sends germs to germs. -/
theorem restrictStalkAddIso_hom_germ_apply (V : Opens Z) (hz : z ∈ V)
    (m : ((restrictSheafOfModules.{u} hf O).obj M).val.obj (op V)) :
    (restrictStalkAddIso hf O z M).hom
        (TopCat.Presheaf.germ ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf V z hz m) =
      TopCat.Presheaf.germ M.val.presheaf (hf.functor.obj V) (f z) ⟨z, hz, rfl⟩ m :=
  PresheafedSpace.restrictStalkIso_hom_eq_germ_apply
    (⟨Y, M.val.presheaf⟩ : PresheafedSpace AddCommGrpCat.{u}) hf V z hz m

/-! ### Semilinearity -/

/-- The isomorphism `restrictStalkAddIso` is semilinear on germs. -/
private theorem restrictStalkAddIso_hom_germ_smul (V : Opens Z) (hz : z ∈ V)
    (r : (restrictSheafOfRings hf O).obj.obj (op V))
    (m : ((restrictSheafOfModules.{u} hf O).obj M).val.obj (op V)) :
    (restrictStalkAddIso hf O z M).hom
        (TopCat.Presheaf.germ (restrictSheafOfRings hf O).obj V z hz r •
          TopCat.Presheaf.germ ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf V z hz m) =
      (restrictStalkRingIso hf O z).hom
          (TopCat.Presheaf.germ (restrictSheafOfRings hf O).obj V z hz r) •
        (restrictStalkAddIso hf O z M).hom
          (TopCat.Presheaf.germ ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf V z hz
            m) := by
  rw [← PresheafOfModules.germ_ringCat_smul ((restrictSheafOfModules.{u} hf O).obj M).val z V hz
      r m, restrictStalkAddIso_hom_germ_apply, restrictStalkAddIso_hom_germ_apply,
    restrictStalkRingIso_hom_germ_apply]
  exact PresheafOfModules.germ_ringCat_smul M.val (f z) (hf.functor.obj V) ⟨z, hz, rfl⟩ r m

/-- The isomorphism `restrictStalkAddIso` is semilinear. -/
theorem restrictStalkAddIso_hom_smul
    (r : TopCat.Presheaf.stalk (C := RingCat.{u}) (restrictSheafOfRings hf O).obj z)
    (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf z) :
    (restrictStalkAddIso hf O z M).hom (r • m) =
      (restrictStalkRingIso hf O z).hom r • (restrictStalkAddIso hf O z M).hom m := by
  obtain ⟨V₂, hV₂, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq
    ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf m
  obtain ⟨V, hle, hV, r₀, hr⟩ := TopCat.Presheaf.exists_le_germ_eq
    (restrictSheafOfRings hf O).obj r hV₂
  have hm' : TopCat.Presheaf.germ ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf V z hV
      (((restrictSheafOfModules.{u} hf O).obj M).val.map (homOfLE hle).op m₀) = m :=
    (TopCat.Presheaf.germ_res_apply
      ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf (homOfLE hle) z hV m₀).trans hm
  rw [← hr, ← hm']
  exact restrictStalkAddIso_hom_germ_smul hf O z M V hV r₀ _

/-! ### Naturality -/

/-- The isomorphism `restrictStalkAddIso` is natural on germs. -/
private theorem restrictStalkAddIso_hom_stalkMap_germ
    {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N) (V : Opens Z) (hz : z ∈ V)
    (m : ((restrictSheafOfModules.{u} hf O).obj M).val.obj (op V)) :
    (restrictStalkAddIso hf O z N).hom
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor (restrictSheafOfRings hf O) z).map
          ((restrictSheafOfModules.{u} hf O).map g)
          (TopCat.Presheaf.germ ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf V z hz
            m)) =
      (AlgebraicGeometry.SheafOfModules.stalkFunctor O (f z)).map g
        ((restrictStalkAddIso hf O z M).hom
          (TopCat.Presheaf.germ ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf V z hz
            m)) := by
  have h₁ := stalkFunctor_map_germ_apply z ((restrictSheafOfModules.{u} hf O).map g) V hz m
  have h₂ := restrictStalkAddIso_hom_germ_apply hf O z N V hz
    (((restrictSheafOfModules.{u} hf O).map g).val.app (op V) m)
  have h₃ := restrictStalkAddIso_hom_germ_apply hf O z M V hz m
  have h₄ := stalkFunctor_map_germ_apply (f z) g (hf.functor.obj V) ⟨z, hz, rfl⟩ m
  rw [h₁, h₂, h₃]
  exact h₄.symm

/-- The isomorphism `restrictStalkAddIso` is natural in the module. -/
theorem restrictStalkAddIso_hom_stalkMap {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N)
    (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf z) :
    (restrictStalkAddIso hf O z N).hom
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor (restrictSheafOfRings hf O) z).map
          ((restrictSheafOfModules.{u} hf O).map g) m) =
      (AlgebraicGeometry.SheafOfModules.stalkFunctor O (f z)).map g
        ((restrictStalkAddIso hf O z M).hom m) := by
  obtain ⟨V, hzV, m₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    ((restrictSheafOfModules.{u} hf O).obj M).val.presheaf m
  exact restrictStalkAddIso_hom_stalkMap_germ hf O z g V hzV m₀

/-! ### The comparison isomorphism of modules -/

/-- The homomorphism `restrictStalkAddIso` as one of modules over the stalk of the restriction of
the rings. -/
def stalkRestrictHom :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor (restrictSheafOfRings hf O) z).obj
        ((restrictSheafOfModules.{u} hf O).obj M) ⟶
      (ModuleCat.restrictScalars.{u} (restrictStalkRingIso hf O z).hom.hom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor O (f z)).obj M) :=
  ConcreteCategory.ofHom
    (C := ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (restrictSheafOfRings hf O).obj z))
    { toFun := fun m ↦ (restrictStalkAddIso hf O z M).hom m
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun r m ↦ restrictStalkAddIso_hom_smul hf O z M r m }

/-- The homomorphism `stalkRestrictHom` is `restrictStalkAddIso` on groups. -/
theorem forget₂_map_stalkRestrictHom :
    (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (restrictSheafOfRings hf O).obj z)) AddCommGrpCat.{u}).map
        (stalkRestrictHom hf O z M) =
      (restrictStalkAddIso hf O z M).hom := by
  ext m
  rfl

/-- The homomorphism `stalkRestrictHom` is an isomorphism. -/
instance isIso_stalkRestrictHom : IsIso (stalkRestrictHom hf O z M) := by
  rw [← isIso_iff_of_reflects_iso _
      (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (restrictSheafOfRings hf O).obj z)) AddCommGrpCat.{u}),
    forget₂_map_stalkRestrictHom]
  exact Iso.isIso_hom _

/-- The stalk of the restriction of a module is that of the module. -/
@[stacks 00A0 "(3) for sheaves of modules: the stalk of the restriction of a sheaf of modules at
`z` is its stalk at `f z`, semilinearly over the identification of stalks of rings"]
def stalkRestrictIso :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor (restrictSheafOfRings hf O) z).obj
        ((restrictSheafOfModules.{u} hf O).obj M) ≅
      (ModuleCat.restrictScalars.{u} (restrictStalkRingIso hf O z).hom.hom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor O (f z)).obj M) :=
  asIso (stalkRestrictHom hf O z M)

/-- The isomorphism `stalkRestrictIso`, natural in the module. -/
def stalkRestrictNatIso :
    restrictSheafOfModules.{u} hf O ⋙
        AlgebraicGeometry.SheafOfModules.stalkFunctor (restrictSheafOfRings hf O) z ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor O (f z) ⋙
        ModuleCat.restrictScalars.{u} (restrictStalkRingIso hf O z).hom.hom :=
  NatIso.ofComponents (stalkRestrictIso hf O z) fun {M N} g ↦ by
    ext m
    exact restrictStalkAddIso_hom_stalkMap hf O z g m

end DCAG.SheafOfModules

/-! ### The ringed-space idiom -/

namespace AlgebraicGeometry.RingedSpace

open DCAG.SheafOfModules StrictlyPerfect

variable (W : AlgebraicGeometry.RingedSpace.{u, u}) (U : Opens W.carrier)
  {y : W.carrier} (hy : y ∈ U)

/-- The stalk of the structure sheaf of an open subspace `U` at `y` is that of `W` at `y`. -/
def restrictModulesStalkRingIso :
    TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafOfRings (W.restrict U.isOpenEmbedding)).obj ⟨y, hy⟩ ≅
      TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafOfRings W).obj y :=
  restrictStalkRingIso U.isOpenEmbedding (structureSheafOfRings W) ⟨y, hy⟩

/-- The stalk of the restriction of a module to an open subspace `U` at `y` is that of the module at
`y`. -/
def restrictModulesStalkNatIso :
    restrictModules.{u, u, u} W U ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafOfRings (W.restrict U.isOpenEmbedding)) ⟨y, hy⟩ ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings W) y ⋙
        ModuleCat.restrictScalars.{u} (restrictModulesStalkRingIso W U hy).hom.hom :=
  stalkRestrictNatIso U.isOpenEmbedding (structureSheafOfRings W) ⟨y, hy⟩

end AlgebraicGeometry.RingedSpace

end
