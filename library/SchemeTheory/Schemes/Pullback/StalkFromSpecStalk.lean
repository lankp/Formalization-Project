/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pullback/StalkFromSpecStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Flat.Localization

/-!
# The morphism from the spectrum of a local ring

The morphism `Spec 𝒪_{X, x} ⟶ X` is flat, and Mathlib has that it is a preimmersion. A flat
preimmersion induces isomorphisms on local rings, and both properties are stable under base change.

## Main results

* `AlgebraicGeometry.flat_fromSpecStalk`
* `AlgebraicGeometry.isIso_stalkMap_of_flat_isPreimmersion`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The morphism `Spec 𝒪_{X, x} ⟶ X` is flat. -/
lemma flat_fromSpecStalk (X : Scheme.{u}) (x : X) :
    Flat (X.fromSpecStalk x) := by
  let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := X.affineCover.covers x
  change Flat (hU.fromSpecStalk hx)
  dsimp [IsAffineOpen.fromSpecStalk]
  have hflat : (X.presheaf.germ U x hx).hom.Flat := by
    let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := Flat.SpecMap_iff.mpr hflat
  infer_instance

/-- A flat preimmersion induces isomorphisms on local rings. -/
lemma isIso_stalkMap_of_flat_isPreimmersion {X Y : Scheme.{u}} (g : X ⟶ Y)
    [Flat g] [IsPreimmersion g] (x : X) : IsIso (g.stalkMap x) := by
  have hinj : Function.Injective (g.stalkMap x).hom := by
    algebraize [(g.stalkMap x).hom]
    have : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap g x) (g.toLRSHom.prop x)
    exact ‹RingHom.FaithfullyFlat _›.injective
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, g.stalkMap_surjective x⟩

end AlgebraicGeometry
