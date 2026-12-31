/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BaseRingTensorModuleFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.GlobalSectionsTensor
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull

/-!
# The functions pulled back along a morphism to a scheme

Let `f : X ⟶ T` be a morphism from an algebraic space to a scheme of the site. The functions on `T`
pull back to `X`.

## Main definitions

* `AlgebraicGeometry.Space.chartToBaseOfMap`: the morphism `U ⟶ T` of an étale chart `U` of `X`.
* `AlgebraicGeometry.Space.globalFunctionsOfMap`: the ring map `Γ(T, 𝒪_T) ⟶ Γ(X, 𝒪_X)`.

## References

* [Stacks Project, Tag 0D3F](https://stacks.math.columbia.edu/tag/0D3F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : AlgebraicSpaces B S hS} (T : BigFppfOver B S hS)

/-- The ring of functions on a scheme `T` of the site. -/
abbrev baseRing : Type u := Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj T))

variable {B S hS T}

/-- The morphism `U ⟶ T` of an étale chart `U` of `X`, for a morphism `f : X ⟶ T`. -/
def chartToBaseOfMap (f : X ⟶ schemeSpace T) (U : SmallEtale B S hS X.1) : U.obj.left ⟶ T :=
  yoneda.preimage (U.obj.hom ≫ f.hom)

/-- The morphism `chartToBaseOfMap f U` is the chart `U ⟶ X` followed by `f`. -/
theorem yoneda_map_chartToBaseOfMap (f : X ⟶ schemeSpace T) (U : SmallEtale B S hS X.1) :
    yoneda.map (chartToBaseOfMap f U) = U.obj.hom ≫ f.hom :=
  yoneda.map_preimage _

/-- The morphisms `chartToBaseOfMap f U` are compatible with morphisms of étale charts. -/
theorem chartToBaseOfMap_naturality (f : X ⟶ schemeSpace T) {U V : SmallEtale B S hS X.1}
    (m : U ⟶ V) : m.hom.left ≫ chartToBaseOfMap f V = chartToBaseOfMap f U := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda_map_chartToBaseOfMap, yoneda_map_chartToBaseOfMap]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) (CostructuredArrow.w m.hom))

/-- The ring map from the functions on `T` to the functions on `X` of a morphism `f : X ⟶ T`. -/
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
