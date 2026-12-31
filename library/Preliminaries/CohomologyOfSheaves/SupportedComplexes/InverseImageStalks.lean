/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPullbackLeftExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace

/-!
# Stalks of the structure sheaf of an inverse image

For a ringed space $X$ and a continuous map $i : Z \to X$, the stalk of $i^{-1}\mathcal{O}_X$ at $z$
is $\mathcal{O}_{X, i(z)}$, through the stalk map of
$(Z, i^{-1}\mathcal{O}_X) \to (X, \mathcal{O}_X)$.  The stalks of the structure sheaf in rings and
in commutative rings are compared as well.

## Main definitions

* `DCAG.RingedSpace.ringStalkCommIso`: the two stalks of the structure sheaf agree.
* `AlgebraicGeometry.RingedSpace.inverseImageStalkIso`: the stalk of $i^{-1}\mathcal{O}_X$.

## Main results

* `AlgebraicGeometry.SheafOfModules.mono_of_stalk_mono`: monomorphisms are detected on stalks.
* `AlgebraicGeometry.RingedSpace.isIso_stalkMap_inverseImageProjection`: the stalk maps of
  $(Z, i^{-1}\mathcal{O}_X) \to (X, \mathcal{O}_X)$ are isomorphisms.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- A morphism of sheaves of modules is a monomorphism if its stalk maps are. -/
theorem mono_of_stalk_mono {X : TopCat.{u}}
    (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N)
    (h : ∀ x, Mono ((stalkFunctor O x).map g)) : Mono g :=
  (_root_.SheafOfModules.toSheaf O).mono_of_mono_map <|
    (TopCat.Presheaf.mono_iff_stalk_mono _).mpr fun x ↦
      (AddCommGrpCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective _).mp (h x))

end AlgebraicGeometry.SheafOfModules

namespace DCAG.RingedSpace

/-- The stalk of the structure sheaf in rings is its stalk in commutative rings. -/
noncomputable def ringStalkCommIso (X : AlgebraicGeometry.RingedSpace.{u, u}) (x : X.carrier) :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing X).obj x ≅
      (forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.stalk x) :=
  SemilinearStalk.commStalkIso X.presheaf x

/-- `ringStalkCommIso` sends the germ of a section `r` of `structureSheafRing X` on `V` to the germ
of `r` in the stalk of `X.presheaf`. -/
theorem ringStalkCommIso_germ (X : AlgebraicGeometry.RingedSpace.{u, u}) (x : X.carrier)
    (V : Opens X.carrier) (hV : x ∈ V) (r : (structureSheafRing X).obj.obj (op V)) :
    (ringStalkCommIso X x).hom.hom
        ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing X).obj V x hV).hom r) =
      (X.presheaf.germ V x hV).hom r :=
  SemilinearStalk.commStalkRingEquiv_germ X.presheaf x V hV r

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- The stalk map of a morphism of ringed spaces, in rings, is its stalk map in commutative
rings. -/
theorem stalkRingMap_comp_ringStalkCommIso :
    stalkRingMap f x ≫ (ringStalkCommIso X x).hom =
      (ringStalkCommIso Y (f.hom.base x)).hom ≫
        (forget₂ CommRingCat.{u} RingCat.{u}).map (f.hom.stalkMap x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hV
  apply ConcreteCategory.ext_apply
  intro r
  have h3 : (ringStalkCommIso X x).hom.hom
      ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing X).obj
          ((opensMap f).obj V) x hV).hom
        ((structureSheafHom f).hom.app (op V) r)) =
      (X.presheaf.germ ((opensMap f).obj V) x hV).hom ((f.hom.c.app (op V)).hom r) :=
    ringStalkCommIso_germ X x ((opensMap f).obj V) hV _
  change (ringStalkCommIso X x).hom.hom
      ((stalkRingMap f x).hom
        ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing Y).obj V
          (f.hom.base x) hV).hom r)) =
    (f.hom.stalkMap x).hom ((ringStalkCommIso Y (f.hom.base x)).hom.hom
      ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing Y).obj V
        (f.hom.base x) hV).hom r))
  rw [stalkRingMap_germ f x V hV r, ringStalkCommIso_germ Y (f.hom.base x) V hV r, h3]
  exact (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply f.hom V x hV r).symm

end DCAG.RingedSpace

namespace AlgebraicGeometry.RingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u}) {Z : TopCat.{u}} (i : Z ⟶ X.carrier)

/-- The map from the presheaf inverse image of $\mathcal{O}_X$ to $i^{-1}\mathcal{O}_X$. -/
private noncomputable def presheafInverseImageToStructureSheaf :
    (TopCat.Presheaf.pullback CommRingCat.{u} i).obj X.presheaf ⟶ (inverseImage X i).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology Z) _ ≫
    ((TopCat.Sheaf.pullbackIso CommRingCat.{u} i).inv.app X.sheaf).hom

/-- On sections, the structure map of $(Z, i^{-1}\mathcal{O}_X) \to (X, \mathcal{O}_X)$ is the unit
for presheaves followed by `presheafInverseImageToStructureSheaf`. -/
private theorem inverseImageProjection_c_eq (U : Opens X.carrier) :
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} i).unit.app
        X.presheaf).app (op U) ≫
      (presheafInverseImageToStructureSheaf X i).app
        (op ((TopologicalSpace.Opens.map i).obj U)) =
      (inverseImageProjection X i).hom.c.app (op U) :=
  congrArg (fun t ↦ ((TopCat.Sheaf.forget CommRingCat.{u} X.carrier).map t).app (op U))
    (Adjunction.unit_leftAdjointUniq_hom_app
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
        (TopologicalSpace.Opens.map i) CommRingCat.{u}
          (Opens.grothendieckTopology X.carrier) (Opens.grothendieckTopology Z))
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i) X.sheaf)

/-- The stalk map of $(Z, i^{-1}\mathcal{O}_X) \to (X, \mathcal{O}_X)$ is the comparison for the
presheaf inverse image followed by the stalk of `presheafInverseImageToStructureSheaf`. -/
private theorem stalkMap_inverseImageProjection (z : Z) :
    (inverseImageProjection X i).hom.stalkMap z =
      TopCat.Presheaf.stalkPullbackHom CommRingCat.{u} i X.presheaf z ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat.{u} z).map
          (presheafInverseImageToStructureSheaf X i) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  refine (PresheafedSpace.stalkMap_germ (inverseImageProjection X i).hom U z hU).trans ?_
  refine .trans ?_ (TopCat.Presheaf.germ_stalkPullbackHom_assoc CommRingCat.{u} i X.presheaf z U hU
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} z).map _)).symm
  refine .trans ?_ (congrArg (_ ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ
    ((TopologicalSpace.Opens.map i).obj U) z hU (presheafInverseImageToStructureSheaf X i))).symm
  exact (congrArg (· ≫ (inverseImage X i).presheaf.germ ((TopologicalSpace.Opens.map i).obj U) z hU)
    (inverseImageProjection_c_eq X i U).symm).trans (Category.assoc _ _ _)

/-- The stalk maps of $(Z, i^{-1}\mathcal{O}_X) \to (X, \mathcal{O}_X)$ are isomorphisms. -/
theorem isIso_stalkMap_inverseImageProjection (z : Z) :
    IsIso ((inverseImageProjection X i).hom.stalkMap z) := by
  have h := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z CommRingCat.{u}
    ((TopCat.Presheaf.pullback CommRingCat.{u} i).obj X.presheaf)
  have h' := ((TopCat.Sheaf.forget CommRingCat.{u} Z ⋙
    TopCat.Presheaf.stalkFunctor CommRingCat.{u} z).mapIso
      ((TopCat.Sheaf.pullbackIso CommRingCat.{u} i).symm.app X.sheaf)).isIso_hom
  have h'' : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} z).map
      (presheafInverseImageToStructureSheaf X i)) :=
    (congrArg IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} z).map_comp _ _)).mpr
      (IsIso.comp_isIso' h h')
  exact (congrArg IsIso (stalkMap_inverseImageProjection X i z)).mpr (IsIso.comp_isIso'
    (TopCat.Presheaf.stalkPullbackIso CommRingCat.{u} i X.presheaf z).isIso_hom h'')

/-- The stalk of $i^{-1}\mathcal{O}_X$ at $z$ is the stalk of $\mathcal{O}_X$ at $i(z)$. -/
noncomputable def inverseImageStalkIso (z : Z) :
    TopCat.Presheaf.stalk (inverseImage X i).presheaf z ≅
      TopCat.Presheaf.stalk X.presheaf (i z) :=
  have := isIso_stalkMap_inverseImageProjection X i z
  (asIso ((inverseImageProjection X i).hom.stalkMap z)).symm

/-- The inverse of `inverseImageStalkIso` is the stalk map of
$(Z, i^{-1}\mathcal{O}_X) \to (X, \mathcal{O}_X)$. -/
theorem inverseImageStalkIso_inv (z : Z) :
    (inverseImageStalkIso X i z).inv = (inverseImageProjection X i).hom.stalkMap z :=
  rfl

end AlgebraicGeometry.RingedSpace

end
