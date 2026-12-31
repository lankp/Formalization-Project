/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSpaceGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.FieldTheory.Galois.Profinite
public import Preliminaries.SitesAndSheaves.Density
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CommonBigSites

/-!
# The global functions of an affine algebraic space

Let `T` be an object of the big fppf site of `S`. The algebraic space `h_T` it represents has
`Γ(T, 𝒪_T)` as its ring of global regular functions: a compatible family of regular functions on the
étale charts of `h_T` is determined by its value on the identity chart, which is arbitrary.

## Main definitions

* `AlgebraicGeometry.Space.reprGlobalFunctionsEquiv`: the ring isomorphism `Γ(h_T, 𝒪) ≅ Γ(T, 𝒪_T)`,
  given by restriction to the identity chart.
* `AlgebraicGeometry.Space.globalFunctionsMapEquiv`: the global functions of isomorphic algebraic
  spaces are isomorphic rings, along `AlgebraicGeometry.Space.globalFunctionsMap`.

## Main results

* `AlgebraicGeometry.Space.reprGlobalFunctionsSection_val`: the chart formula for the global
  function attached to a regular function on `T`.
* `AlgebraicGeometry.Space.globalFunctionsChartRestriction_eq_of_idChart`: the same formula for an
  arbitrary global function on `h_T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (yonedaSpace)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of the algebraic space represented by an object of the site, given by the identity
of the presheaf. -/
abbrev reprSpaceId (T : BigFppfOver B S hS) :
    AlgebraicGeometry.yonedaSpace B S hS T ⟶ AlgebraicGeometry.yonedaSpace B S hS T :=
  ObjectProperty.homMk (𝟙 (yoneda.obj T))

/-! ### Restriction to the identity chart, and its inverse -/

/-- Restriction of a global regular function on `h_T` to the identity chart. -/
def reprGlobalFunctionsRestriction (T : BigFppfOver B S hS) :
    globalFunctions B S hS (yoneda.obj T) →+*
      Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  globalFunctionsChartRestriction B S hS (AlgebraicGeometry.yonedaSpace B S hS T) (idChart B S hS T)

/-- The global regular function on `h_T` given by the pullbacks of a regular function on `T` to the
étale charts. -/
def reprGlobalFunctionsSection (T : BigFppfOver B S hS) :
    Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+*
      globalFunctions B S hS (yoneda.obj T) :=
  pullbackToGlobalFunctions B S hS (AlgebraicGeometry.yonedaSpace B S hS T) T (reprSpaceId B S hS T)

/-- The value at an étale chart `V` of the global function attached to a regular
function `s` on `T` is the pullback of `s` along the morphism of schemes `V ⟶ T`. -/
theorem reprGlobalFunctionsSection_val {T : BigFppfOver B S hS}
    (V : SmallEtale B S hS (yoneda.obj T))
    (s : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    (reprGlobalFunctionsSection B S hS T s).val (op V) =
      Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
        (yoneda.preimage V.obj.hom))) s := by
  refine (pullbackToGlobalFunctions_apply_chart B S hS (AlgebraicGeometry.yonedaSpace B S hS T) T
    (reprSpaceId B S hS T) V s).trans ?_
  have hcomp : V.obj.hom ≫ (reprSpaceId B S hS T).hom = V.obj.hom := Category.comp_id _
  rw [hcomp]

/-- The value of a global regular function on `h_T` at an étale chart `V` is the pullback along
`V ⟶ T` of its value at the identity chart. -/
theorem globalFunctionsChartRestriction_eq_of_idChart {T : BigFppfOver B S hS}
    (V : SmallEtale B S hS (yoneda.obj T))
    (s : globalFunctions B S hS (yoneda.obj T)) :
    globalFunctionsChartRestriction B S hS (AlgebraicGeometry.yonedaSpace B S hS T) V s =
      Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS (yoneda.obj T)).map
          ((idChartIsTerminal B S hS T).from V))))
        (reprGlobalFunctionsRestriction B S hS T s) :=
  (congrFun (globalFunctionsChartRestriction_naturality B S hS
      (AlgebraicGeometry.yonedaSpace B S hS T)
    ((idChartIsTerminal B S hS T).from V)) s).symm

/-- The unique morphism of an étale chart `V` of `h_T` to the identity chart is given by the
structure morphism `V ⟶ T`. -/
theorem toOver_map_from_idChart {T : BigFppfOver B S hS}
    (V : SmallEtale B S hS (yoneda.obj T)) :
    (SmallEtale.toOver B S hS (yoneda.obj T)).map ((idChartIsTerminal B S hS T).from V) =
      yoneda.preimage V.obj.hom := by
  refine yoneda.map_injective ?_
  refine Eq.trans ?_ (yoneda.map_preimage V.obj.hom).symm
  exact (Category.comp_id _).symm.trans (CostructuredArrow.w _)

/-- `reprGlobalFunctionsRestriction` is a left inverse of `reprGlobalFunctionsSection`. -/
theorem reprGlobalFunctionsRestriction_section (T : BigFppfOver B S hS)
    (s : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    reprGlobalFunctionsRestriction B S hS T
        (reprGlobalFunctionsSection B S hS T s) = s := by
  have h : (BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (idChart B S hS T).obj.hom : T ⟶ T) = 𝟙 _ :=
    (congrArg _ (yoneda.preimage_id (X := T))).trans (CategoryTheory.Functor.map_id _ _)
  exact (reprGlobalFunctionsSection_val B S hS (idChart B S hS T) s).trans
    ((congrArg (fun φ : (BigFppfOver.toScheme B S hS).obj T ⟶ (BigFppfOver.toScheme B S hS).obj T ↦
      Scheme.Γ.map (op φ) s) h).trans
      (ConcreteCategory.congr_hom
        (Scheme.Γ.map_id (op ((BigFppfOver.toScheme B S hS).obj T))) s))

/-- `reprGlobalFunctionsSection` is a left inverse of `reprGlobalFunctionsRestriction`. -/
theorem reprGlobalFunctionsSection_restriction (T : BigFppfOver B S hS)
    (s : globalFunctions B S hS (yoneda.obj T)) :
    reprGlobalFunctionsSection B S hS T
        (reprGlobalFunctionsRestriction B S hS T s) = s := by
  refine Subtype.ext (funext fun V ↦ ?_)
  refine (reprGlobalFunctionsSection_val B S hS V.unop
    (reprGlobalFunctionsRestriction B S hS T s)).trans ?_
  rw [← toOver_map_from_idChart B S hS V.unop]
  exact (globalFunctionsChartRestriction_eq_of_idChart B S hS V.unop s).symm

/-- **The global functions of the algebraic space of a scheme over `S` are the regular functions on
that scheme**, by restriction to the identity chart. -/
def reprGlobalFunctionsEquiv (T : BigFppfOver B S hS) :
    globalFunctions B S hS (yoneda.obj T) ≃+*
      Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) where
  toFun := reprGlobalFunctionsRestriction B S hS T
  invFun := reprGlobalFunctionsSection B S hS T
  left_inv := reprGlobalFunctionsSection_restriction B S hS T
  right_inv := reprGlobalFunctionsRestriction_section B S hS T
  map_mul' := map_mul _
  map_add' := map_add _

/-! ### Transport along an isomorphism of algebraic spaces -/

/-- The global functions of isomorphic algebraic spaces are isomorphic rings, along
`AlgebraicGeometry.Space.globalFunctionsMap`. -/
def globalFunctionsMapEquiv {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) :
    globalFunctions' B S hS Y.obj ≃+* globalFunctions' B S hS X.obj where
  toFun := globalFunctionsMap B S hS e.hom
  invFun := globalFunctionsMap B S hS e.inv
  left_inv s := by
    rw [← RingHom.comp_apply, ← globalFunctionsMap_comp, e.inv_hom_id,
      globalFunctionsMap_id, RingHom.id_apply]
  right_inv s := by
    rw [← RingHom.comp_apply, ← globalFunctionsMap_comp, e.hom_inv_id,
      globalFunctionsMap_id, RingHom.id_apply]
  map_mul' := map_mul _
  map_add' := map_add _

end AlgebraicGeometry.Space
