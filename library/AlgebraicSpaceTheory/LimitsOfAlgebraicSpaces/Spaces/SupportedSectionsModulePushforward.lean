/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportedSectionsModulePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import all AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsPushforward

/-!
# Direct images of supported sections

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `F` an `𝒪_X`-module and `T` a closed subset of
the points of `Y`. The direct image of the submodule of sections of `F` supported on the inverse
image of `T` is the submodule of sections of `f_*F` supported on `T`, for the direct image
`AlgebraicGeometry.Space.modulePushforward`.

## Main results

* `AlgebraicGeometry.Space.modulePushforward_supportedSectionsSubmodule_range_eq`: [Stacks Project,
  Tag 085B] for the direct image of [Stacks Project, Tag 03LU]. For a morphism `f : X ⟶ Y` of
  algebraic spaces over `S`, a closed subset `T` of the points of `Y` and an `𝒪_X`-module `F`, the
  direct image of the subsheaf of sections of `F` supported on `|f|⁻¹T` and the subsheaf of sections
  of `f_*F` supported on `T` have the same image in `f_*F` over every chart.

## References

* [Stacks Project, Tag 085B](https://stacks.math.columbia.edu/tag/085B)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- The direct image `modulePushforward` of [Stacks Project, Tag 03LU] and the direct image of the
morphism of ringed topoi of [Stacks Project, Tag 03G8] send a morphism of modules to morphisms with
the same image on the sections over a chart. -/
theorem range_modulePushforward_map_val_app_eq
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) (W : SmallEtale B S hS Y.1) :
    Set.range (((modulePushforward B S hS f).map φ).val.app (op W)) =
      Set.range ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).map φ).val.app
        (op W)) :=
  rfl

/-- The sections supported on `T` ([Stacks Project, Tag 0859]) of the direct image
`modulePushforward` are those of the direct image of the morphism of ringed topoi. -/
theorem setOf_sectionSupportedIn_modulePushforward_eq
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (T : Set (points B S hS Y.1))
    (F : Modules.{u, u} B S hS X.1 X.2) (W : SmallEtale B S hS Y.1) :
    {s : (((modulePushforward B S hS f).obj F).val.obj (op W) : Type u) |
        SectionSupportedIn B S hS Y.1 Y.2 T ((modulePushforward B S hS f).obj F) W s} =
      {s : ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F).val.obj
            (op W) : Type u) |
        SectionSupportedIn B S hS Y.1 Y.2 T
          (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F) W s} :=
  rfl

/-- [Stacks Project, Tag 085B] for the direct image of [Stacks Project, Tag 03LU]. For a morphism
`f : X ⟶ Y` of algebraic spaces over `S`, a closed subset `T` of the points of `Y` and an
`𝒪_X`-module `F`, the direct image of the subsheaf of sections of `F` supported on `|f|⁻¹T` and the
subsheaf of sections of `f_*F` supported on `T` have the same image in `f_*F` over every chart. -/
@[stacks 085B "the equality of the two subsheaves of the direct image"]
theorem modulePushforward_supportedSectionsSubmodule_range_eq
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (T : Set (points B S hS Y.1))
    (hT : @IsClosed _ (pointTopology B S hS Y.1) T)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS Y.1) :
    Set.range (((modulePushforward B S hS f).map
        (supportedSectionsSubmodule B S hS X.1 X.2
          (pointsMap B S hS X.1 f.hom ⁻¹' T) F).ι).val.app (op W)) =
      Set.range ((supportedSectionsSubmodule B S hS Y.1 Y.2 T
        ((modulePushforward B S hS f).obj F)).ι.val.app (op W)) :=
  by
  have hpf : Set.range ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).map
        (supportedSectionsSubmodule B S hS X.1 X.2
          (pointsMap B S hS X.1 f.hom ⁻¹' T) F).ι).val.app (op W)) =
      {s : ((((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F).val.obj
            (op W) : Type u) |
        SectionSupportedIn B S hS Y.1 Y.2 T
          (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F) W s} :=
    (pushforward_supportedSectionsSubmodule_range_eq B S hS f T hT F W).trans
      (range_supportedSectionsSubmodule B S hS Y T
        (((smallEtaleRingedToposHom B S hS f).pushforwardModules).obj F) W)
  have hmp : Set.range (((modulePushforward B S hS f).map
        (supportedSectionsSubmodule B S hS X.1 X.2
          (pointsMap B S hS X.1 f.hom ⁻¹' T) F).ι).val.app (op W)) =
      {s : (((modulePushforward B S hS f).obj F).val.obj (op W) : Type u) |
        SectionSupportedIn B S hS Y.1 Y.2 T ((modulePushforward B S hS f).obj F) W s} := by
    rw [range_modulePushforward_map_val_app_eq B S hS f
      (supportedSectionsSubmodule B S hS X.1 X.2
        (pointsMap B S hS X.1 f.hom ⁻¹' T) F).ι W,
      setOf_sectionSupportedIn_modulePushforward_eq B S hS f T F W]
    exact hpf
  rw [hmp, range_supportedSectionsSubmodule B S hS Y T ((modulePushforward B S hS f).obj F) W]

end AlgebraicGeometry.Space

end
