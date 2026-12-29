/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RegularSpaceStalkBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Regularity of an algebraic space under base change along a flat preimmersion

Let `G` be a regular algebraic space over a scheme `S` with a morphism `q : G ⟶ V` locally of
finite type to a scheme `V` of the site, and let `τ : T ⟶ V` be a morphism of the site whose
underlying morphism of schemes is flat and a preimmersion, with `T` locally Noetherian — the
canonical morphism `Spec 𝒪_{V, v} ⟶ V` out of the spectrum of a local ring of a Noetherian `V`
is the case of interest. Then the base change `G ×_V T` is again regular.

A flat preimmersion induces isomorphisms on local rings
(`AlgebraicGeometry.isIso_stalkMap_of_flat_isPreimmersion`), and both flatness and being a
preimmersion are stable under base change; so for a regular étale atlas `Q ⟶ G` the base change
`Q ×_V T` has the local rings of `Q`, and it is locally Noetherian, being locally of finite type
over `T`. The base change of the atlas is an étale surjective atlas of `G ×_V T`.

## Main results

* `AlgebraicGeometry.isRegular_of_isIso_stalkMap`: a locally Noetherian scheme mapping to a
  regular scheme by a morphism which is an isomorphism on every local ring is regular.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Regularity along isomorphisms of local rings.** A locally Noetherian scheme `Y` with a
morphism `i : Y ⟶ X` to a regular scheme which induces an isomorphism on every local ring is
regular: its local rings are those of `X`. -/
theorem isRegular_of_isIso_stalkMap {X Y : Scheme.{u}} (i : Y ⟶ X)
    (hi : ∀ y : Y, IsIso (i.stalkMap y)) (hY : IsLocallyNoetherian Y) (hX : IsRegular X) :
    IsRegular Y := by
  have hiff (W : Scheme.{u}) : IsRegular W ↔ IsLocallyNoetherian W ∧
      ∀ x : W, IsRegularLocalRing (W.presheaf.stalk x) :=
    (isRegular_tfae W).out 1 2 (by simp) (by simp)
  obtain ⟨-, hregX⟩ := (hiff X).mp hX
  refine (hiff Y).mpr ⟨hY, fun y => ?_⟩
  have := hi y
  have := hregX (i y)
  exact IsRegularLocalRing.of_ringEquiv (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv

end AlgebraicGeometry

end
