/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/IdealSheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Factorization
public import SchemeTheory.MorphismsOfSchemes.IdealSheafRestrict.Basic

/-!
# The conormal sheaf of an immersion

The conormal sheaf of an immersion `i : Z ⟶ X` is the pullback of the ideal sheaf of
`i.liftCoborder`. Every factorization of `i` through a closed immersion `i'` into an open gives the
same sheaf `i'^* ℐ(i')`.

## Main definitions

* `DCAG.Conormal.conormalSheaf`: the conormal sheaf.
* `DCAG.Conormal.pullbackIdealSheafCompIso`: for an open immersion `j`, the isomorphism `(k ≫ j)^*
  ℐ(k ≫ j) ≅ k^* ℐ(k)`.
* `DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf`: the isomorphism with `i'^* ℐ(i')`.
* `DCAG.Conormal.conormalQuotientMap`: the map from `ℐ(i')` to the direct image of the conormal
  sheaf.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal

/-- The conormal sheaf of an immersion `i`: the pullback of the ideal sheaf of the closed immersion
`i.liftCoborder`. -/
@[stacks 01R2 "construction"]
noncomputable abbrev conormalSheaf {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    SheafOfModules.{u} (structureSheafRing Z.toLocallyRingedSpace.toRingedSpace) :=
  (modulePullback i.liftCoborder.toLRSHom.toShHom).obj
    (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom)

/-- For a morphism `k` and an open immersion `j`, the isomorphism `(k ≫ j)^* ℐ(k ≫ j) ≅ k^* ℐ(k)`.
-/
noncomputable def pullbackIdealSheafCompIso {Z U V : Scheme.{u}} (k : Z ⟶ U) (j : U ⟶ V)
    [IsOpenImmersion j] :
    (modulePullback (k ≫ j).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≅
      (modulePullback k.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) :=
  ((DCAG.PullbackPseudofunctor.modulePullbackCompIso j.toLRSHom.toShHom
        k.toLRSHom.toShHom).app
      (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom)).trans
    ((modulePullback k.toLRSHom.toShHom).mapIso
      (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k))

/-- For an open immersion `j` and `L = k ≫ j`, the isomorphism `L^* ℐ(L) ≅ k^* ℐ(k)`. -/
noncomputable def pullbackIdealSheafIsoOfCompEq {Z U V : Scheme.{u}} (k : Z ⟶ U) (j : U ⟶ V)
    [IsOpenImmersion j] (L : Z ⟶ V) (hL : k ≫ j = L) :
    (modulePullback L.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom) ≅
      (modulePullback k.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) := by
  subst hL
  exact pullbackIdealSheafCompIso k j

/-- If an immersion `i` factors through a closed immersion `i'` into an open, its conormal sheaf is
`i'^* ℐ(i')`. -/
@[stacks 01R3 "part (1): pullback of the ideal sheaf"]
noncomputable def conormalSheafIsoPullbackIdealSheaf {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) :
    conormalSheaf i ≅
      (modulePullback i'.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom) :=
  pullbackIdealSheafIsoOfCompEq i'
    (X.homOfLE (le_coborderRange_of_comp_eq i U i' hfac)) i.liftCoborder
    (comp_homOfLE_eq_liftCoborder i U i' hfac)

/-- The map from the ideal sheaf of `i'` to the direct image of the conormal sheaf of `i`. -/
noncomputable def conormalQuotientMap {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) :
    DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom ⟶
      (modulePushforward i'.toLRSHom.toShHom).obj (conormalSheaf i) :=
  (modulePullbackPushforwardAdjunction i'.toLRSHom.toShHom).unit.app
      (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom) ≫
    (modulePushforward i'.toLRSHom.toShHom).map
      (conormalSheafIsoPullbackIdealSheaf i U i' hfac).inv

section UnitModule

open DCAG.ClosedImmersion DCAG.IdealSheafRestrict DCAG.PullbackPseudofunctor

variable {U V : Scheme.{u}}

/-- For an open immersion `j : U ⟶ V`, the isomorphism `j^* 𝒪_V ≅ 𝒪_U` is adjoint to `𝒪_V ⟶ j_*
𝒪_U`. -/
theorem unit_comp_map_pullbackUnitModuleIso (j : U ⟶ V) [IsOpenImmersion j] :
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app (unitModule V) ≫
      (Scheme.Modules.pushforward j).map (pullbackUnitModuleIso j).hom = structureMap j := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction j) (unitModule V)
  have h3 : (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (unitModule V) ≫
      (pullbackUnitModuleIso j).hom = (restrictUnitModuleIso j).hom := by
    simp [pullbackUnitModuleIso]
  have h2 : (Scheme.Modules.restrictAdjunction j).unit.app (unitModule V) ≫
      (Scheme.Modules.pushforward j).map (restrictUnitModuleIso j).hom = structureMap j := by
    ext O x
    have hap : V.presheaf.map (homOfLE (j.image_preimage_le O)).op ≫
        (j.appIso (j ⁻¹ᵁ O)).hom = j.app O := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app]
    exact congr($hap x)
  rw [← h1, Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun z ↦ (Scheme.Modules.restrictAdjunction j).unit.app (unitModule V) ≫
    (Scheme.Modules.pushforward j).map z) h3).trans h2

end UnitModule

end DCAG.Conormal
