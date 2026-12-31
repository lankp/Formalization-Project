/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartZariskiIdealChartPush.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiIdealSubmodule

/-!
# The Zariski restriction of a sheaf of ideals of an algebraic space, as a module

For a sheaf of ideals `N` of `𝒪_X` on an algebraic space `X` and an étale scheme chart `A`, the
submodule `AlgebraicGeometry.Space.chartZariskiIdealSheaf` of `𝒪_A` is, as a module, the Zariski
chart
restriction `AlgebraicGeometry.Space.chartPush` of `N`.

## Main definitions

* `AlgebraicGeometry.Space.chartZariskiIdealSheafIsoChartPush`: the isomorphism.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The comparison on sections over one Zariski open -/

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-- The isomorphism of `Γ(A, W)`-modules between the sections of
`AlgebraicGeometry.Space.chartZariskiIdealSheaf` over a Zariski open `W` of the chart's scheme and
the sections of `AlgebraicGeometry.Space.chartPush` of `N` over `W`, given by the comparison of
scalars restricted to the two ideals of sections. -/
noncomputable def chartZariskiIdealSectionsIso (A : SmallEtale B S hS X.1)
    (W : (chartScheme A).Opens) :
    (chartZariskiIdealSheaf B S hS X N A).toSheafOfModules.val.obj (op W) ≅
      (chartPush B S hS X N.toSheafOfModules A).val.obj (op W) where
  hom := ModuleCat.ofHom
    (X := (chartZariskiIdealSheaf B S hS X N A).toSheafOfModules.val.obj (op W))
    (Y := (chartPush B S hS X N.toSheafOfModules A).val.obj (op W))
    { toFun := fun r ↦
        ⟨chartSectionsRingHom B S hS X A W r.1,
          (mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X N A W r.1).1 r.2⟩
      map_add' := fun r r' ↦ Subtype.ext (map_add (chartSectionsRingHom B S hS X A W) r.1 r'.1)
      map_smul' := fun c r ↦ Subtype.ext (map_mul (chartSectionsRingHom B S hS X A W) c r.1) }
  inv := ModuleCat.ofHom
    (X := (chartPush B S hS X N.toSheafOfModules A).val.obj (op W))
    (Y := (chartZariskiIdealSheaf B S hS X N A).toSheafOfModules.val.obj (op W))
    { toFun := fun y ↦
        ⟨openChartTopRingHom B S hS X A W y.1,
          (mem_openChartIdeal_iff_chartSectionsRingHom_mem B S hS X N A W _).2
            (((chartSectionsRingHom_openChartTopRingHom B S hS X A W y.1).symm ▸ y.2 :
              chartSectionsRingHom B S hS X A W (openChartTopRingHom B S hS X A W y.1) ∈
                N.obj (op (openChartOfComparison B S hS X A W))))⟩
      map_add' := fun y y' ↦ Subtype.ext (map_add (openChartTopRingHom B S hS X A W) y.1 y'.1)
      map_smul' := fun c y ↦
        Subtype.ext
          ((map_mul (openChartTopRingHom B S hS X A W)
              (chartSectionsRingHom B S hS X A W c) y.1).trans
            (congrArg (fun z ↦ z * openChartTopRingHom B S hS X A W y.1)
              (openChartTopRingHom_chartSectionsRingHom B S hS X A W c))) }
  hom_inv_id :=
    ModuleCat.hom_ext (LinearMap.ext fun r ↦
      Subtype.ext (openChartTopRingHom_chartSectionsRingHom B S hS X A W r.1))
  inv_hom_id :=
    ModuleCat.hom_ext (LinearMap.ext fun y ↦
      Subtype.ext (chartSectionsRingHom_openChartTopRingHom B S hS X A W y.1))

/-! ### The morphism and the isomorphism of modules -/

/-- The isomorphism of presheaves of modules underlying
`AlgebraicGeometry.Space.chartZariskiIdealSheafIsoChartPush`. -/
noncomputable def chartZariskiIdealSheafPresheafIsoChartPush (A : SmallEtale B S hS X.1) :
    (chartZariskiIdealSheaf B S hS X N A).toSheafOfModules.val ≅
      (chartPush B S hS X N.toSheafOfModules A).val :=
  PresheafOfModules.isoMk (fun W ↦ chartZariskiIdealSectionsIso B S hS X N A W.unop)
    fun {_ _} f ↦
      ModuleCat.hom_ext (LinearMap.ext fun r ↦
        Subtype.ext (chartSectionsRingHom_restrict B S hS X A f.unop r.1))

/-- The Zariski restriction of a sheaf of ideals of `𝒪_X` to an étale scheme chart, as a submodule
of the structure sheaf of the chart, is isomorphic to its chart restriction as a sheaf of
modules. -/
noncomputable def chartZariskiIdealSheafIsoChartPush (A : SmallEtale B S hS X.1) :
    (chartZariskiIdealSheaf B S hS X N A).toSheafOfModules ≅
      (chartPush B S hS X N.toSheafOfModules A :
        SheafOfModules.{u} (chartScheme A).ringCatSheaf) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (chartZariskiIdealSheafPresheafIsoChartPush B S hS X N A)

end AlgebraicGeometry.Space
