/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BaseRingTensorModuleFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposHom
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.Topology.Dimension.KrullSupplement
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Category.Preorder
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.GlobalSectionsTensor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification

/-!
# `𝒪_X ⊗_R -` along a morphism `f : X ⟶ Spec(R)`, and its exactness for flat `f`

Let `X` be an algebraic space over a scheme `S` and let `f : X ⟶ T` be a morphism to an object
`T` of the big fppf site, viewed as an algebraic space; write `R = Γ(T, 𝒪_T)`.  This file
constructs the base-ring datum `R →+* Γ(X, 𝒪_X)` of `f`, so that
`AlgebraicGeometry.Space.baseRingTensorModule` applied to it is the module `𝒪_X ⊗_R M` of
Stacks 0D3F, and proves that for flat `f` and affine `T` the functor `M ↦ 𝒪_X ⊗_R M` carries
injections of `R`-modules to monomorphisms of `𝒪_X`-modules.

## Main definitions

* `AlgebraicGeometry.Space.chartToBaseOfMap`: the morphism `U ⟶ T` induced by `f` on an étale chart
  `U` of `X`.
* `AlgebraicGeometry.Space.globalFunctionsOfMap`: the ring map `Γ(T, 𝒪_T) →+* Γ(X, 𝒪_X)`
  pulling a function back to every étale chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : AlgebraicSpaces B S hS} (T : BigFppfOver B S hS)

/-- The ring `R = Γ(T, 𝒪_T)` of global regular functions of an object of the site. -/
abbrev baseRing : Type u := Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj T))

variable {B S hS T}

/-- The morphism of the site from the scheme underlying an étale chart of `X` to `T` induced by a
morphism `f : X ⟶ T` of algebraic spaces. -/
def chartToBaseOfMap (f : X ⟶ schemeSpace T) (U : SmallEtale B S hS X.1) : U.obj.left ⟶ T :=
  yoneda.preimage (U.obj.hom ≫ f.hom)

/-- The image of `chartToBaseOfMap f U` under the Yoneda embedding is the composite of the chart
`U ⟶ X` with `f`. -/
theorem yoneda_map_chartToBaseOfMap (f : X ⟶ schemeSpace T) (U : SmallEtale B S hS X.1) :
    yoneda.map (chartToBaseOfMap f U) = U.obj.hom ≫ f.hom :=
  yoneda.map_preimage _

/-- The morphisms `chartToBaseOfMap f U` are compatible with morphisms `U ⟶ V` of étale charts
of `X`. -/
theorem chartToBaseOfMap_naturality (f : X ⟶ schemeSpace T) {U V : SmallEtale B S hS X.1}
    (m : U ⟶ V) : m.hom.left ≫ chartToBaseOfMap f V = chartToBaseOfMap f U := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda_map_chartToBaseOfMap, yoneda_map_chartToBaseOfMap]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) (CostructuredArrow.w m.hom))

/-- **The global functions of `T` pulled back along `f : X ⟶ T`**: a regular function on `T`
gives, on every étale chart `U` of `X`, its pullback along `U ⟶ T`. -/
def globalFunctionsOfMap (f : X ⟶ schemeSpace T) :
    baseRing B S hS T →+* GlobalFunctionRing (structureSheaf B S hS X.1 X.2) where
  toFun r := ⟨fun U => (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      (chartToBaseOfMap f U.unop)).op).hom r, fun {U V} m => by
    change (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m.unop.hom.left).op).hom
        ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          (chartToBaseOfMap f U.unop)).op).hom r) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Γ.map_comp, ← op_comp, ← Functor.map_comp,
      chartToBaseOfMap_naturality]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

end AlgebraicGeometry.Space

end
