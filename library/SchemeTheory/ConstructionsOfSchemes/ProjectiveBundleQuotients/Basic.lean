/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleQuotients/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# Base change of invertible quotients

Let `g : X' ⟶ X` be a morphism of schemes and `E` an `𝒪_X`-module. An invertible quotient of `E`
pulls back to an invertible quotient of `g^* E`, compatibly with isomorphisms of quotients.

## Main definitions

* `pullbackIso`: the pullback of modules along a morphism of schemes is the pullback along the
  underlying morphism of ringed spaces.
* `InvertibleQuotient.baseChange`: the pullback of an invertible quotient of `E` along `g`, as an
  invertible quotient of a module `E'` isomorphic to `g^* E`.
* `baseChangeClass`: the pullback on isomorphism classes of invertible quotients.

## Main results

* `isInvertible_pullback_obj`: the pullback of an invertible module along a morphism of schemes is
  invertible.
* `baseChange_isEquivalent`: equivalent invertible quotients have equivalent pullbacks.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open RingedSpaceModuleAdjunction

namespace DCAG.ProjectiveBundleQuotients

universe u

/-! ### The two spellings of the pullback of module sheaves -/

/-- The pullback of modules along a morphism of schemes is the pullback along the underlying
morphism of ringed spaces. -/
def pullbackIso {X X' : Scheme.{u}} (g : X' ⟶ X) :
    Scheme.Modules.pullback g ≅ modulePullback g.toLRSHom.toShHom :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjointUniq
    (modulePullbackPushforwardAdjunction g.toLRSHom.toShHom)

/-- [Stacks, Tag 0B8L] The pullback of an invertible module along a morphism of schemes is
invertible. -/
instance isInvertible_pullback_obj {X X' : Scheme.{u}} (g : X' ⟶ X) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    DCAG.SheafOfModules.IsInvertible X'.presheaf X'.ringCatSheaf.2
      ((Scheme.Modules.pullback g).obj L) :=
  DCAG.SheafOfModules.isInvertible_of_iso _ _ ((pullbackIso g).app L).symm

/-! ### Base change -/

variable {X : Scheme.{u}} {E : X.Modules}
variable {X' : Scheme.{u}} (g : X' ⟶ X) {E' : X'.Modules}

/-- The pullback of an invertible quotient of `E` along `g`, as an invertible quotient of a module
`E'` isomorphic to `g^* E`. -/
def InvertibleQuotient.baseChange (hE : E' ≅ (Scheme.Modules.pullback g).obj E)
    (Q : DCAG.Divisors.InvertibleQuotient X E) :
    DCAG.Divisors.InvertibleQuotient X' E' where
  L := (Scheme.Modules.pullback g).obj Q.L
  invertible :=
    letI := Q.invertible
    isInvertible_pullback_obj g Q.L
  q := hE.hom ≫ (Scheme.Modules.pullback g).map Q.q
  epi :=
    have := Q.epi
    epi_comp _ _

/-- The quotient map of the pullback is the isomorphism `E' ≅ g^* E` followed by the pullback of the
quotient map. -/
@[simp]
theorem InvertibleQuotient.baseChange_q (hE : E' ≅ (Scheme.Modules.pullback g).obj E)
    (Q : DCAG.Divisors.InvertibleQuotient X E) :
    (InvertibleQuotient.baseChange g hE Q).q =
      hE.hom ≫ (Scheme.Modules.pullback g).map Q.q := rfl

/-- Equivalent invertible quotients have equivalent pullbacks. -/
theorem baseChange_isEquivalent (hE : E' ≅ (Scheme.Modules.pullback g).obj E)
    {Q R : DCAG.Divisors.InvertibleQuotient X E} (h : Q.IsEquivalent R) :
    (InvertibleQuotient.baseChange g hE Q).IsEquivalent
      (InvertibleQuotient.baseChange g hE R) := by
  obtain ⟨α, hα⟩ := h
  refine ⟨(Scheme.Modules.pullback g).mapIso α, ?_⟩
  dsimp only [InvertibleQuotient.baseChange, Functor.mapIso_hom]
  rw [Category.assoc, ← Functor.map_comp, hα]

/-- The pullback on isomorphism classes of invertible quotients. -/
def baseChangeClass (hE : E' ≅ (Scheme.Modules.pullback g).obj E) :
    DCAG.Divisors.InvertibleQuotientClass X E →
      DCAG.Divisors.InvertibleQuotientClass X' E' :=
  Quotient.map (fun Q ↦ InvertibleQuotient.baseChange g hE Q) fun _ _ h ↦
    baseChange_isEquivalent g hE h

/-- The pullback of the class of an invertible quotient is the class of its pullback. -/
@[simp]
theorem baseChangeClass_mk (hE : E' ≅ (Scheme.Modules.pullback g).obj E)
    (Q : DCAG.Divisors.InvertibleQuotient X E) :
    baseChangeClass g hE (Quotient.mk (DCAG.Divisors.invertibleQuotientSetoid X E) Q) =
      Quotient.mk (DCAG.Divisors.invertibleQuotientSetoid X' E')
        (InvertibleQuotient.baseChange g hE Q) := rfl

end DCAG.ProjectiveBundleQuotients

end
