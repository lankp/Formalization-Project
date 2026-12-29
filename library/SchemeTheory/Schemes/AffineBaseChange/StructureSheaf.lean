/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChange/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.Units
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The base-change morphism carries the structure sheaf to the structure sheaf

For a commutative square of schemes
```
X' --g'--> X
|f'        |f
S' --g-->  S
```
the base-change morphism `g^* f_* ⟶ f'_* (g')^*` of
`DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans` is evaluated here at the
**structure sheaf** of `X`, read as a module over itself. The answer is that it carries the
structure morphism `f^♯` of `f` to the structure morphism `(f')^♯` of `f'`, the two inverse
images of structure sheaves being identified with structure sheaves by
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineBaseChange.structureUnitHom` — the structure morphism
  `f^♯ : 𝒪_S ⟶ f_* 𝒪_X` as a morphism of sheaves of `𝒪_S`-modules, which is
  `RingedSpaceModuleAdjunction.structureSheafModuleHom`, ascribed at the `Scheme.Modules`
  spelling of the two categories.
* `DCAG.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso` — the identification
  `f^* 𝒪_S ≅ 𝒪_X`, which is `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`, ascribed
  the same way.

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChange.homEquiv_pullbackUnitIso` — `f^♯` is the adjoint
  transpose of `f^* 𝒪_S ≅ 𝒪_X`.

## Implementation notes

The whole content is in `RingedSpaceModuleAdjunction`: there the structure morphism of a
composite is the composite of the structure morphisms **by `rfl`**
(`RingedSpaceModuleAdjunction.structureSheafModuleHom_comp`), because the direct image of
sheaves of modules along a composite of morphisms of ringed spaces is definitionally the
composite of the direct images. So no computation on sections is needed anywhere below: the
proof of the main result is one application of the hom-set bijection of `g^* ⊣ g_*`, the
characterising equation `..AffineBaseChange.unit_comp_pushforward_baseChangeNatTrans` of the
mate, and that `rfl`. The affine statement of the last section is the one place where sections
are computed: there the comparison of Tag 01I9 is characterised only by its effect on the
canonical global sections, and the tilde--global-sections adjunction reduces a morphism out of
`𝒪_{Spec R}` to an `R`-linear map out of `R`.

`structureUnitHom` and `pullbackUnitIso` exist because of the clash the implementation notes
of `Preliminaries.ModulesOnSites.Sheaf.PullbackStrictUnit` record: the index
`DCAG.RingedSpace.structureRingSheaf X.toRingedSpace` and the index `X.ringCatSheaf` are
equal by `rfl` and not syntactically, so a goal that applies a `Scheme.Modules` functor to an
object spelled with the first is not type-correct at the `implicit` transparency level and
every `rw`, `simp` and `subst` on it fails. The cure prescribed there is applied: both are
`def`s with an **ascribed** type at the `Scheme.Modules` spelling, every statement below is
written with them, and the crossing happens inside a proof given by `:=`.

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

/-- The structure sheaf of a scheme, read as a module over itself and ascribed at the
`AlgebraicGeometry.Scheme.Modules` spelling of the category it lives in. -/
def unitObj (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (structureSheafRing X.toRingedSpace)

/-- The structure morphism `f^♯ : 𝒪_S ⟶ f_* 𝒪_X` of a morphism of schemes, read as a morphism
of sheaves of `𝒪_S`-modules between the two structure sheaves regarded as modules over
themselves. This is `RingedSpaceModuleAdjunction.structureSheafModuleHom`, ascribed at the
`Scheme.Modules` spelling of the two categories. -/
def structureUnitHom (h : X ⟶ S) :
    unitObj S ⟶ (Scheme.Modules.pushforward h).obj (unitObj X) :=
  structureSheafModuleHom h.toLRSHom.toShHom

/-- The identification `f^* 𝒪_S ≅ 𝒪_X`, which is
`RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`, ascribed at the `Scheme.Modules`
spelling. -/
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

/-- **The structure morphism is the adjoint transpose of `f^* 𝒪_S ≅ 𝒪_X`.** -/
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

/-- Fusing the unit of `(g')^* ⊣ (g')_*` with the direct image of `(g')^* 𝒪_X ≅ 𝒪_{X'}` inside
the direct image along `f`: the result is the direct image of the structure morphism of `g'`. -/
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
      (fun u => u ≫ (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X'))
      ((Functor.map_comp _ _ _).symm.trans
        (congrArg (fun u => (Scheme.Modules.pushforward f).map u)
          (unit_comp_map_pullbackUnitIso g'))))

/-- The adjoint transpose of the base-change morphism. -/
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

end
