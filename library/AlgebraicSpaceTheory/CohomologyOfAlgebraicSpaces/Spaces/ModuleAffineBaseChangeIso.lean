/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleAffineBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentPullback
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherentUnconditional
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties

/-!
# Affine base change of a quasi-coherent module, as an isomorphism

Let

```
X' --g'--> X
|f'         |f
v           v
Y' --g-->  Y
```

be a cartesian square of algebraic spaces over a scheme `S` of a big fppf site `B`, with `f`
affine and `g` arbitrary. For every quasi-coherent `𝒪_X`-module `F` the base change map
`g^*f_*F ⟶ f'_*(g')^*F` is an isomorphism; this is the base change clause of Stacks 07U8,
`AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_app_of_isAffineHom` in
`library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/Spaces/ModuleAffineBaseChange.lean`. This
file packages it as an
isomorphism and evaluates it at the structure sheaf, and records the bijectivity of the counit on
the sections over a base-changed chart for a representable `f`.

## Main results

* `AlgebraicGeometry.Space.bijective_modulePushforwardCounitApp_smallBaseChangeDiagram`: for a
  representable `f` the sections of `f_*F` over an étale chart `V` project bijectively to the
  sections of `F` over the base-changed chart `V ×_Y X`.

The quasi-coherence assertion of Stacks 07U8 is
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_isAffineHom_unconditional`,
in
`CohomologyOfAlgebraicSpaces/Spaces/AffineDirectImageQuasicoherentUnconditional.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- The base-changed chart `V ×_Y X` of an étale chart `V` of `Y` along a representable `f`, as
a chart diagram over `f`. -/
abbrev smallBaseChangeDiagram (f : X ⟶ Y) (hrep : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) : ChartDiagram B S hS X.1 Y.1 f.hom :=
  ⟨(smallBaseChange B S hS f hrep).obj V, V, hrep.snd V.1.hom, hrep.w V.1.hom⟩

/-- The cartesian form of the base-changed chart diagram is the comparison isomorphism of the two
base changes. -/
theorem chartLift_smallBaseChangeDiagram (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallBaseChangeComparisonIso B S hS f hrep V).hom =
      chartLift B S hS f (smallBaseChangeDiagram f hrep V) :=
  chartLift_eq B S hS f (smallBaseChangeDiagram f hrep V) _
    (smallBaseChangeComparisonIso_hom_projection B S hS f hrep V)

/-- The cartesian form of the base-changed chart diagram is surjective. -/
theorem isSurjective_chartLift_smallBaseChangeDiagram (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map
      (chartLift B S hS f (smallBaseChangeDiagram f hrep V))).hom := by
  rw [← chartLift_smallBaseChangeDiagram f hrep V]
  let e := (SpacesEtale.toSpaces B S hS X).mapIso (smallBaseChangeComparisonIso B S hS f hrep V)
  intro y
  refine ⟨pointsMap B S hS _ e.inv.hom y, ?_⟩
  rw [← pointsMap_comp_apply]
  have h : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (fun q => q.hom) e.inv_hom_id
  change pointsMap B S hS _ (e.inv.hom ≫ e.hom.hom) y = y
  rw [h, pointsMap_id, id_eq]

/-- **The sections of `f_*F` over an étale chart `V` are the sections of `F` over the
base-changed chart `V ×_Y X`, for a representable `f`**: the projection to that chart is
bijective. -/
theorem bijective_modulePushforwardCounitApp_smallBaseChangeDiagram (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1) :
    Function.Bijective
      (modulePushforwardCounitApp B S hS f F (smallBaseChangeDiagram f hrep V)) := by
  have hc := isSurjective_chartLift_smallBaseChangeDiagram f hrep V
  refine ⟨injective_modulePushforwardCounitApp f F _ hc, fun p => ?_⟩
  let W := (smallBaseChange B S hS f hrep).obj V
  have hmono : Mono (chartLift B S hS f (smallBaseChangeDiagram f hrep V)) := by
    rw [← chartLift_smallBaseChangeDiagram f hrep V]
    infer_instance
  have hR : IsPullback ((comparisonFunctor B S hS X).map (𝟙 W))
      ((comparisonFunctor B S hS X).map (𝟙 W))
      (chartLift B S hS f (smallBaseChangeDiagram f hrep V))
      (chartLift B S hS f (smallBaseChangeDiagram f hrep V)) := by
    rw [(comparisonFunctor B S hS X).map_id]
    exact IsKernelPair.id_of_mono _
  have hk : IsSurjective B S hS
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map (𝟙 W))).hom := by
    rw [(comparisonFunctor B S hS X).map_id, (SpacesEtale.toSpaces B S hS X).map_id]
    exact isSurjective_id B S hS _
  exact exists_modulePushforwardCounitApp_eq f F _ hc (𝟙 W) (𝟙 W) hR (𝟙 W) hk p rfl

end AlgebraicGeometry.Space
