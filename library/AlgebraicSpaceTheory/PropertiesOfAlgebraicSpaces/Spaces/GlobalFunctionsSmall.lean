/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalFunctionsSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.MorphismsOfSchemes.Flat.FaithfullyFlatSections

/-!
# The ring of global functions of an algebraic space is small

## Main results

* `AlgebraicGeometry.Space.globalFunctionsChartRestriction_injective`: the restriction of global
  functions to a surjective étale chart is injective.
* `AlgebraicGeometry.Space.small_globalFunctions`: the ring of global functions is small.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of the global functions of an algebraic space to a surjective étale chart is
injective. -/
theorem globalFunctionsChartRestriction_injective (X : AlgebraicSpaces B S hS)
    (D : AtlasKernelPairData B S hS X) :
    Function.Injective (globalFunctionsChartRestriction B S hS X
      (chartFromEtaleHom B S hS X D.U D.f D.etale)) := by
  intro a b hab
  apply Subtype.ext
  funext V
  let hrep := D.etale.1
  let W := hrep.pullback V.unop.1.hom
  let i := hrep.fst' V.unop.1.hom
  let j := hrep.snd V.unop.1.hom
  let hp := hrep.isPullback' V.unop.1.hom
  have hjEtale := D.etale.property V.unop.1.hom (yoneda.map i) j hp
  let WC := chartFromEtaleHom B S hS X W (yoneda.map j ≫ V.unop.1.hom)
    (chart_preimage_etale B S hS X V.unop.1.hom V.unop.2 j hjEtale)
  let AC := chartFromEtaleHom B S hS X D.U D.f D.etale
  let iC : WC ⟶ AC := ObjectProperty.homMk (CostructuredArrow.homMk i hp.w)
  let jC : WC ⟶ V.unop := ObjectProperty.homMk (CostructuredArrow.homMk j rfl)
  have hi := globalFunctionsChartRestriction_naturality B S hS X iC
  have hj := globalFunctionsChartRestriction_naturality B S hS X jC
  have hw : globalFunctionsChartRestriction B S hS X WC a =
      globalFunctionsChartRestriction B S hS X WC b := by
    rw [← congrFun hi a, ← congrFun hi b]
    exact congrArg (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map i))) hab
  have _ : Surjective ((BigFppfOver.toScheme B S hS).map j) :=
    D.surjective.property V.unop.1.hom (yoneda.map i) j hp
  have _ : Etale ((BigFppfOver.toScheme B S hS).map j) := hjEtale
  exact Scheme.Hom.appTop_injective_of_flat_of_surjective
    ((BigFppfOver.toScheme B S hS).map j) ((congrFun hj a).trans (hw.trans (congrFun hj b).symm))

/-- The ring of global functions of an algebraic space is small. -/
instance small_globalFunctions (X : AlgebraicSpaces B S hS) :
    Small.{u} (globalFunctions B S hS X.1) :=
  small_of_injective
    (globalFunctionsChartRestriction_injective B S hS X (chosenAtlasKernelPair B S hS X))

end AlgebraicGeometry.Space
