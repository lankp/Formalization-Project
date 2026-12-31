/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteAlgebraLimitPresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.FiniteLimitPresentation
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness

/-!
# Finite sheaves of algebras and finite morphisms

## Main results

* `DCAG.FiniteAlgebraLimitPresentation.pushforwardAlgebra_isFinite_iff`: an affine morphism is
  finite if and only if its sheaf of algebras is.
* `DCAG.FiniteAlgebraLimitPresentation.isFinite_of_iso`: finiteness of sheaves of algebras is
  invariant under isomorphisms.

## References

* [Stacks Project, Tag 086N](https://stacks.math.columbia.edu/tag/086N)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AffineAlgebraEquivalence
open DCAG.RelativeSpec

universe u

namespace DCAG.FiniteAlgebraLimitPresentation

/-- An affine morphism is finite if and only if its sheaf of algebras is finite. -/
lemma pushforwardAlgebra_isFinite_iff
    {Y S : Scheme.{u}} (f : Y ⟶ S) [IsAffineHom f] :
    (pushforwardAlgebra f).IsFinite ↔ IsFinite f := by
  rw [AlgebraicGeometry.isFinite_iff]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

/-- Let `P` be a property of ring homomorphisms invariant under isomorphisms, and `A ≅ B`. If the
structure maps of `B` over the affine opens have `P`, then so do those of `A`. -/
private lemma structure_map_app_of_iso {S : Scheme.{u}} {A B : AlgebraSheaf S} (e : A ≅ B)
    {P : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    (hP : RingHom.RespectsIso P)
    (hB : ∀ U : S.Opens, IsAffineOpen U → P (B.hom.hom.app (.op U)).hom) :
    ∀ U : S.Opens, IsAffineOpen U → P (A.hom.hom.app (.op U)).hom := by
  intro U hU
  have hcomp : A.hom.hom.app (.op U) ≫ e.hom.right.hom.app (.op U) =
      B.hom.hom.app (.op U) := congrArg (fun f ↦ f.hom.app (.op U)) e.hom.w
  let eU := (sheafToPresheaf (Opens.grothendieckTopology S) CommRingCat ⋙
    (evaluation _ _).obj (.op U)).mapIso ((Under.forget S.sheaf).mapIso e)
  have : IsIso (e.hom.right.hom.app (.op U)) := by
    change IsIso eU.hom
    infer_instance
  have hfin := hB U hU
  rw [← hcomp] at hfin
  exact (hP.cancel_right_isIso
    (A.hom.hom.app (.op U)) (e.hom.right.hom.app (.op U))).mp hfin

/-- Finiteness of a sheaf of algebras is invariant under isomorphisms. -/
lemma isFinite_of_iso {S : Scheme.{u}} {A B : AlgebraSheaf S}
    (e : A ≅ B) (hB : B.IsFinite) : A.IsFinite :=
  structure_map_app_of_iso e RingHom.finite_respectsIso hB

end DCAG.FiniteAlgebraLimitPresentation
