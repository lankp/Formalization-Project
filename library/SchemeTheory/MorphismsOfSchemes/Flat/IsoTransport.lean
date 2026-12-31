/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/IsoTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# Flatness over the base and isomorphisms of modules

For a morphism `p : X ⟶ Y` of ringed spaces, flatness over `Y` of an `𝒪_X`-module, at a point or
everywhere, depends only on the isomorphism class of the module.

## Main results

* `AlgebraicGeometry.isFlatOverAt_iff_of_moduleIso`: flatness at a point.
* `AlgebraicGeometry.isFlatOver_iff_of_moduleIso`: flatness everywhere.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Flatness over the base at a point transfers along an isomorphism of modules. -/
theorem isFlatOverAt_of_moduleIso {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (p : X ⟶ Y)
    {F G : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf)}
    (e : F ≅ G) (x : X) (hF : IsFlatOverAt p F x) : IsFlatOverAt p G x := by
  let M : PresheafOfModules.{u}
      (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val
  let N : PresheafOfModules.{u}
      (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := G.val
  let : Module (Y.presheaf.stalk (p.hom.base x))
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :=
    Module.compHom _ (p.hom.stalkMap x).hom
  let : Module (Y.presheaf.stalk (p.hom.base x))
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x) :=
    Module.compHom _ (p.hom.stalkMap x).hom
  let e' := ((SheafOfModules.stalkFunctor _ x).mapIso e).toLinearEquiv
  let e'' : (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x)
      ≃ₗ[Y.presheaf.stalk (p.hom.base x)]
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x) :=
    { e'.toAddEquiv with
      map_smul' := by
        intro r m
        obtain ⟨s, hs⟩ := (SemilinearStalk.commStalkRingEquiv X.presheaf x).surjective
          ((p.hom.stalkMap x).hom r)
        have hFsmul := SemilinearStalk.comm_smul_eq X.presheaf x F.val s m
        let em : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x := e' m
        have hGsmul := SemilinearStalk.comm_smul_eq X.presheaf x G.val s em
        rw [hs] at hFsmul hGsmul
        change e' (((p.hom.stalkMap x).hom r) • m) =
          ((p.hom.stalkMap x).hom r) • em
        rw [hFsmul, hGsmul]
        exact e'.map_smul s m }
  exact Module.Flat.of_linearEquiv e''.symm

/-- Flatness over the base at a point depends only on the isomorphism class of the module. -/
theorem isFlatOverAt_iff_of_moduleIso {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (p : X ⟶ Y)
    {F G : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf)}
    (e : F ≅ G) (x : X) : IsFlatOverAt p F x ↔ IsFlatOverAt p G x :=
  ⟨isFlatOverAt_of_moduleIso p e x, isFlatOverAt_of_moduleIso p e.symm x⟩

/-- Flatness over the base depends only on the isomorphism class of the module. -/
theorem isFlatOver_iff_of_moduleIso {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (p : X ⟶ Y)
    {F G : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf)}
    (e : F ≅ G) : IsFlatOver p F ↔ IsFlatOver p G :=
  forall_congr' fun x ↦ isFlatOverAt_iff_of_moduleIso p e x

end AlgebraicGeometry
