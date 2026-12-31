/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving

/-!
# Limit-preserving presheaves under isomorphisms and equivalences

## Main results

* `AlgebraicGeometry.limitPreserving_of_natIso`: invariance under isomorphisms of presheaves.
* `AlgebraicGeometry.limitPreserving_whiskerEquivalence`: invariance under equivalences of the
  source over schemes.

## References

* [Stacks Project, Tag 049J](https://stacks.math.columbia.edu/tag/049J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w w' z z' zC zD

namespace AlgebraicGeometry

/-- A presheaf isomorphic to a limit-preserving one is limit preserving. -/
theorem limitPreserving_of_natIso
    {C : Type z} [Category.{z', z} C] {toScheme : C ⥤ Scheme.{u}}
    {P Q : Cᵒᵖ ⥤ Type v} (e : P ≅ Q)
    (hP : LimitPreserving.{u, v, w, w', z, z'} toScheme P) :
    LimitPreserving.{u, v, w, w', z, z'} toScheme Q := fun I _ _ D c hc hD hC ↦
  (hP I D c hc hD hC).map (IsColimit.mapCoconeEquiv e)

/-- The composition of a limit-preserving presheaf with an equivalence over schemes is limit
preserving. -/
theorem limitPreserving_whiskerEquivalence
    {C : Type z} [Category.{zC, z} C] {D : Type z'} [Category.{zD, z'} D]
    (e : C ≌ D) {toSchemeC : C ⥤ Scheme.{u}} {toSchemeD : D ⥤ Scheme.{u}}
    (hTo : toSchemeC = e.functor ⋙ toSchemeD)
    (F : Dᵒᵖ ⥤ Type v)
    (hF : LimitPreserving.{u, v, w, w', z', zD} toSchemeD F) :
    LimitPreserving.{u, v, w, w', z, zC} toSchemeC (e.functor.op ⋙ F) := by
  intro I instCat instCof D₀ c hc hAffine hAffineLimit
  cases hTo
  exact hF I (D₀ ⋙ e.functor) (e.functor.mapCone c)
    (hc.ofIsoLimit (Functor.mapConeMapCone (H := e.functor) (H' := toSchemeD) c).symm)
    hAffine hAffineLimit

end AlgebraicGeometry
