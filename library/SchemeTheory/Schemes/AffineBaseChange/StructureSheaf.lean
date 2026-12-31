/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChange/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.Units
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The structure morphism as a morphism of sheaves of modules

For a morphism of schemes `f : X ⟶ S`, the structure morphism `𝒪_S ⟶ f_* 𝒪_X` corresponds under `f^*
⊣ f_*` to the isomorphism `f^* 𝒪_S ≅ 𝒪_X`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineBaseChange.structureUnitHom`: `𝒪_S ⟶ f_* 𝒪_X`
* `DCAG.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso`: `f^* 𝒪_S ≅ 𝒪_X`

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChange.homEquiv_pullbackUnitIso`
* `DCAG.AlgebraicGeometry.AffineBaseChange.homEquiv_baseChangeNatTrans`: the adjoint of the
  base-change morphism of a commutative square

## Implementation notes

The definitions are those of `RingedSpaceModuleAdjunction` with their types written in
`Scheme.Modules`.  The two spellings of the ring sheaf, `structureSheafRing X.toRingedSpace` and
`X.ringCatSheaf`, are equal by `rfl` only, and `rw` and `simp` fail where they meet.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChange

/-! ### The structure morphism as a morphism of sheaves of modules -/

section StructureUnit

variable {X S : Scheme.{u}}

/-- The structure sheaf of a scheme as a module over itself. -/
def unitObj (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (structureSheafRing X.toRingedSpace)

/-- The structure morphism `𝒪_S ⟶ h_* 𝒪_X` of a morphism of schemes, as a morphism of
`𝒪_S`-modules. -/
def structureUnitHom (h : X ⟶ S) :
    unitObj S ⟶ (Scheme.Modules.pushforward h).obj (unitObj X) :=
  structureSheafModuleHom h.toLRSHom.toShHom

/-- The isomorphism `h^* 𝒪_S ≅ 𝒪_X`. -/
def pullbackUnitIso (h : X ⟶ S) :
    (Scheme.Modules.pullback h).obj (unitObj S) ≅ unitObj X :=
  modulePullbackObjUnitIso h.toLRSHom.toShHom

/-- The forward map of `pullbackUnitIso h` is that of
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_hom (h : X ⟶ S) :
    (pullbackUnitIso h).hom = (modulePullbackObjUnitIso h.toLRSHom.toShHom).hom :=
  rfl

/-- The inverse map of `pullbackUnitIso h` is that of
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_inv (h : X ⟶ S) :
    (pullbackUnitIso h).inv = (modulePullbackObjUnitIso h.toLRSHom.toShHom).inv :=
  rfl

/-- The structure morphism is the adjoint of `h^* 𝒪_S ≅ 𝒪_X`. -/
theorem homEquiv_pullbackUnitIso (h : X ⟶ S) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (pullbackUnitIso h).hom =
      structureUnitHom h :=
  homEquiv_modulePullbackUnitToUnit h.toLRSHom.toShHom

/-- The structure morphism read through the unit of `h^* ⊣ h_*`. -/
theorem unit_comp_map_pullbackUnitIso (h : X ⟶ S) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (unitObj S) ≫
        (Scheme.Modules.pushforward h).map (pullbackUnitIso h).hom =
      structureUnitHom h :=
  (Adjunction.homEquiv_unit (adj := Scheme.Modules.pullbackPushforwardAdjunction h)
      (X := unitObj S) (Y := unitObj X)
      (f := (pullbackUnitIso h).hom)).symm.trans
    (homEquiv_pullbackUnitIso h)

end StructureUnit

/-! ### The base-change morphism at the structure sheaf -/

section BaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The direct image along `f` of the unit of `(g')^* ⊣ (g')_*` at `𝒪_X`, followed by that of
`(g')^* 𝒪_X ≅ 𝒪_{X'}`, is the direct image of the structure morphism of `g'`. -/
theorem map_unit_comp_map_map_pullbackUnitIso (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app (unitObj X)) ≫
        ((Scheme.Modules.pushforward f).map
            ((Scheme.Modules.pushforward g').map (pullbackUnitIso g').hom) ≫
          (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X')) =
      (Scheme.Modules.pushforward f).map (structureUnitHom g') ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X') :=
  (Category.assoc _ _ _).symm.trans
    (congrArg
      (fun u ↦ u ≫ (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X'))
      ((Functor.map_comp _ _ _).symm.trans
        (congrArg (fun u ↦ (Scheme.Modules.pushforward f).map u)
          (unit_comp_map_pullbackUnitIso g'))))

/-- The adjoint of the base-change morphism of a commutative square. -/
theorem homEquiv_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) (F : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((AffinePushforward.baseChangeNatTrans w).app F) =
      (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F) ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app
          ((Scheme.Modules.pullback g').obj F) :=
  (Adjunction.homEquiv_unit (adj := Scheme.Modules.pullbackPushforwardAdjunction g)
      (f := (AffinePushforward.baseChangeNatTrans w).app F)).trans
    (unit_comp_pushforward_baseChangeNatTrans w F)

end BaseChange

end DCAG.AlgebraicGeometry.AffineBaseChange
