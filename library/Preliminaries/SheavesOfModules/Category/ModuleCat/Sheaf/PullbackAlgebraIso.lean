/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackAlgebraIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCanonical
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullback and the tensor algebra of a sheaf of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `F` be a sheaf of `𝒪_Y`-modules.
Stacks 01CI asserts `f^*T(F) = T(f^*F)`, and similarly for the exterior and symmetric algebras.
This file proves the **tensor-algebra** half, degreewise and on the underlying direct-sum sheaf,
by reducing it to Stacks 01CD — pullback commutes with the tensor product of sheaves of modules,
`DCAG.RingedSpace.comparisonIso` — together with the identification `f^*𝒪_Y = 𝒪_X`.

The degree-`n` piece of `T(F)` is the `n`-fold tensor power `F^{⊗ n}`
(`SheafOfModules.TensorExteriorSymmetricAlgebras.tensorPieceIso`), and `SheafOfModules.tensorPower`
is defined by the left-nested recursion `F^{⊗ 0} = 𝒪`, `F^{⊗ 1} = F`,
`F^{⊗ (n+2)} = F ⊗ F^{⊗ (n+1)}`. So `f^*(F^{⊗ n}) ≅ (f^*F)^{⊗ n}` follows by induction from
01CD at the single pair `(F, F^{⊗ (n+1)})` at each step, with the structure sheaf as the base
case. No reassociation of tensor products occurs, so no coherence of 01CD with the associator is
needed — which matters, because none is available (see the implementation notes).

## Main definitions

* `DCAG.PullbackAlgebra.unitComparison` and `pullbackUnitIso`: the comparison
  `f^*𝒪_Y ⟶ 𝒪_X` of sheaves of modules and the fact that it is an isomorphism.
* `DCAG.PullbackAlgebra.pullbackTensorPieceIso` and `pullbackTensorSheafIso`: **Stacks 01CI for
  the tensor algebra**, degreewise and on the underlying direct-sum sheaf.

## Main results

* `DCAG.PullbackAlgebra.final_opensMap`: the inverse-image functor `f⁻¹ : Opens Y ⥤ Opens X` is
  final. This is what makes Mathlib's `SheafOfModules.pullbackObjUnitToUnit` invertible, hence
  what gives `f^*𝒪_Y = 𝒪_X`.
* `DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit`: the structure-sheaf comparison
  carries the pullback-unit image of `a ∈ 𝒪_Y(U)` to `f^♯(a) ∈ 𝒪_X(f⁻¹U)`.
* `DCAG.PullbackAlgebra.pullbackTensorPieceIso_generator`: the degree-one component carries the
  pullback of the degree-one generator of `T(F)` to the degree-one generator of `T(f^*F)`.
* `DCAG.PullbackAlgebra.pullbackTensorPieceIso_unit`: the degree-zero component carries the
  pullback of the unit of `T(F)` to the unit of `T(f^*F)`.

## Implementation notes

**What the tag covers, and what it does not.** The two `@[stacks 01CI]` declarations are about the
tensor algebra only. Neither the exterior nor the symmetric algebra is treated, and this is a
genuine mathematical gap rather than an omission:

* `SheafOfModules.TensorExteriorSymmetricAlgebras` records `⋀ⁿF` and `SymⁿF` only through the
  universal property of the whole graded algebra — there is no presentation of `⋀ⁿF` or `SymⁿF`
  in terms of tensor powers, so the induction above has no analogue for them.
  `Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences` builds the two maps
  of the Stacks 01CJ sequences but proves neither exactness nor epimorphy, so it cannot supply one.
* The route through the universal property instead — build a graded-algebra structure on `f^*A`
  and invert `SheafOfModules.GradedAlgebra.pullbackComparison` by initiality of `⋀(f^*F)` — needs
  the multiplication `f^*(A_i) ⊗ f^*(A_j) ⟶ f^*(A_{i+j})` obtained by conjugating `A`'s
  multiplication with 01CD, and then needs its **associativity**, i.e. compatibility of the 01CD
  comparison with the associator of the tensor product of sheaves of modules. That compatibility
  is not proved anywhere: `modulePullback` is not known to be a monoidal functor. The exterior
  case needs one further input, that square-zero-ness of the pulled-back generator on *all* local
  sections of `f^*F` follows from square-zero-ness on the pullback-unit images, i.e. that those
  images generate `f^*F` locally.

**Why the two comparison isomorphisms are used through names rather than inlined.**
`unitComparison` here, and `DCAG.RingedSpace.pullbackTensorIsoApp` in the 01CD file, are each
`asIso` of a morphism that already has an `IsIso` instance, so both look like they could be
written out at the point of use. They cannot: at a point of use the isomorphism's *type* is
wanted in the folded spelling that the consumer has —
`(pullbackFunctor f).obj (tensorPow Y F (n + 2))` rather than
the pullback of the native tensor of `F` with `tensorPow Y F (n + 1)`, which are
definitionally but not syntactically equal — and then the instance argument of `asIso` is sought
against a goal that still carries a metavariable and the synthesis fails. Naming the morphism
first, at its own type, and letting the folded spelling be reached by the defeq check of `:=`, is
what makes `pullbackTensorPowStep` elaborate. This is the same spelling discipline as elsewhere in
this directory: ascribe, do not rewrite.

**Two instances are restated here to short-circuit instance search, not because they are
missing.** `hasColimitsOfShape_discrete_nat` and `preservesColimitsOfShape_pullbackFunctor` are
each one application of an existing instance.
They are needed because importing
`Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCanonical` — the 01CD file — enlarges
the instance set enough that `HasCoproduct (fun n : ℕ => A.piece n)` and
`PreservesColimit (Discrete.functor _) (modulePullback f)` exceed the default
`synthInstance.maxHeartbeats`, even though both are found without that import (for instance in
`ExteriorAlgebraPullback.lean`, which states the same coproducts). Naming the one-step
instantiations fixes that without raising any limit.

**Two opened namespaces supply the `IsIso (comparison f A B)` instance.**
`DCAG.PullbackTensor` and `DCAG.RingedSpace` each provide one — the two routes to Stacks
01CD — and both namespaces are opened here. That needs nothing: `IsIso` is a `Prop`, so
whichever instance search picks, the two are interchangeable by proof irrelevance.

**Universes.** Everything is at a single universe `u`, because `modulePullback` is: the
ringed-space pullback of sheaves of modules is only available at `RingedSpace.{u, u}` with modules
in `u`. `SheafOfModules.tensorPower` and `TensorExteriorSymmetricAlgebras` are stated over an
arbitrary site with the site universes independent of the module universe; the specializations
`tensorPow` and `Algebras` collapse them, and that is forced by `modulePullback`, not chosen.

**The degree is kept a variable.** `pullbackTensorPowIso` is defined by recursion and every lemma
about it quantifies over the degree; the two literal degrees that appear (`0` and `1`) appear only
as instantiations of already-elaborated statements.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.PullbackTensor

open scoped TensorProduct

universe u

namespace DCAG.PullbackAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### Finality of the inverse-image functor on open subsets -/

/-- The inverse-image functor `f⁻¹ : Opens Y ⥤ Opens X` on open subsets is final. -/
instance final_opensMap : (opensMap f).Final where
  out V := by
    let top : StructuredArrow V (opensMap f) :=
      StructuredArrow.mk (Y := (⊤ : Opens Y.carrier)) (homOfLE (by simp))
    have hto : ∀ j : StructuredArrow V (opensMap f), j ⟶ top := fun j =>
      StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
    have : Nonempty (StructuredArrow V (opensMap f)) := ⟨top⟩
    exact zigzag_isConnected fun j₁ j₂ =>
      (Relation.ReflTransGen.single (Zag.of_hom (hto j₁))).tail (Zag.of_inv (hto j₂))

/-- Countable direct sums of sheaves of modules on a ringed space, as a one-step instance. -/
instance hasColimitsOfShape_discrete_nat (Z : RingedSpace.{u, u}) :
    HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{u} (structureRingSheaf Z)) :=
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    (structureRingSheaf Z) (Discrete ℕ)

/-- Pullback preserves small-shape colimits, as a one-step instance. -/
noncomputable instance preservesColimitsOfShape_pullbackFunctor (K : Type) [Category.{0} K] :
    PreservesColimitsOfShape K (pullbackFunctor f) :=
  (modulePullbackPushforwardAdjunction f).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-! ### Pullback of the structure sheaf -/

/-- The pullback of the structure sheaf of `Y`, read as a module over itself, is the structure
sheaf of `X`. -/
noncomputable def unitComparison :
    (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) ⟶
      SheafOfModules.unit (structureRingSheaf X) :=
  SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)

/-- The comparison `unitComparison f` is an isomorphism. -/
instance isIso_unitComparison : IsIso (unitComparison f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (structureSheafHom f)

/-- The pullback of the structure sheaf of `Y`, read as a module over itself, is the structure
sheaf of `X`. -/
noncomputable def pullbackUnitIso :
    (pullbackFunctor f).obj (SheafOfModules.unit (structureRingSheaf Y)) ≅
      SheafOfModules.unit (structureRingSheaf X) :=
  asIso (unitComparison f)

/-- The forward map of `pullbackUnitIso f` is `unitComparison f`. -/
@[simp]
theorem pullbackUnitIso_hom : (pullbackUnitIso f).hom = unitComparison f := rfl

/-- The structure-sheaf comparison on local sections: it carries the pullback-unit image of a
section `a` of `𝒪_Y` to the image of `a` under the structure morphism of `f`. -/
theorem pullbackUnitIso_hom_pullbackUnit (U : (Opens Y.carrier)ᵒᵖ)
    (a : (structureRingSheaf Y).obj.obj U) :
    (pullbackUnitIso f).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f (SheafOfModules.unit (structureRingSheaf Y)) U a) =
      sharp f U a :=
  (SheafOfModules.GradedAlgebra.homEquiv_symm_val_app_unit f
      (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)) U a).trans
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply (structureSheafHom f) a)

end DCAG.PullbackAlgebra

end
