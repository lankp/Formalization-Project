/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FlatBaseChange

/-!
# Flat base change of a perfect morphism

## Main results

* `Algebra.Perfect.of_isPushout_of_flat`: a flat base change of a perfect algebra is perfect.
* `AlgebraicGeometry.perfect_of_isPullback_of_flat`: a flat base change of a perfect morphism of
  schemes is perfect (Tag 0688).
* `AlgebraicGeometry.perfect_pullback_snd`: the same for the chosen pullback.

## References

* [Stacks Project, Lemma 37.61.3 (Tag 0688)](https://stacks.math.columbia.edu/tag/0688)
* [Stacks Project, Definition 15.84.1 (Tag 067H)](https://stacks.math.columbia.edu/tag/067H)
* [Stacks Project, Lemma 15.68.14 (Tag 066M)](https://stacks.math.columbia.edu/tag/066M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-- Let `B` be a perfect `A`-algebra and let `A'` be a flat `A`-algebra. Then the base change
`B' = A' ⊗_A B` is a perfect `A'`-algebra. -/
theorem Algebra.Perfect.of_isPushout_of_flat (A B A' B' : Type u) [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra B B']
    [Algebra A' B'] [IsScalarTower A B B'] [IsScalarTower A A' B'] [Algebra.IsPushout A A' B B']
    [Module.Flat A A'] (h : Algebra.Perfect A B) : Algebra.Perfect A' B' := by
  rw [← RingHom.perfect_algebraMap, RingHom.perfect_iff_pseudoCoherent_and_hasFiniteTorDimension,
    RingHom.pseudoCoherent_algebraMap] at h ⊢
  exact ⟨h.1.of_isPushout_of_flat, .of_isPushout_of_flat A A' B B' h.2⟩

namespace AlgebraicGeometry

/-- In a cartesian square of schemes whose base map `g` is flat, with `f` perfect, the map on
sections of `f'` over a product `U' = g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V'` of affine opens lying over an affine
open `V` of `S` is perfect. -/
private theorem perfect_appLE_of_isPullback {X X' S S' : Scheme.{u}} {f : X ⟶ S}
    {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g) [Flat g] [Perfect f]
    {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V)
    {V' : S'.Opens} (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V)
    {U' : X'.Opens} (hU' : U' = g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :
    (f'.appLE V' U' (hU'.le.trans inf_le_right)).hom.Perfect := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra Γ(S, V) Γ(S', V') := (g.appLE V V' hV'V).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X', U') := (g'.appLE U U' (hU'.le.trans inf_le_left)).hom.toAlgebra
  let : Algebra Γ(S', V') Γ(X', U') := (f'.appLE V' U' (hU'.le.trans inf_le_right)).hom.toAlgebra
  let : Algebra Γ(S, V) Γ(X', U') :=
    ((g'.appLE U U' (hU'.le.trans inf_le_left)).hom.comp (f.appLE V U hUV).hom).toAlgebra
  have hcomp : (g'.appLE U U' (hU'.le.trans inf_le_left)).hom.comp (f.appLE V U hUV).hom =
      (f'.appLE V' U' (hU'.le.trans inf_le_right)).hom.comp (g.appLE V V' hV'V).hom := by
    simpa using congrArg CommRingCat.Hom.hom
      (isPushout_appLE_of_isPullback sq hV hU hUV hV' hV'V hU').w
  have : IsScalarTower Γ(S, V) Γ(X, U) Γ(X', U') := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, V) Γ(S', V') Γ(X', U') := IsScalarTower.of_algebraMap_eq' hcomp
  have := algebra_isPushout_appLE_of_isPullback sq hV hU hUV hV' hV'V hU'
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have : Module.Flat Γ(S, V) Γ(S', V') :=
    HasRingHomProperty.appLE @Flat g ‹Flat g› ⟨V, hV⟩ ⟨V', hV'⟩ hV'V
  exact Algebra.Perfect.of_isPushout_of_flat Γ(S, V) Γ(X, U) Γ(S', V') Γ(X', U')
    (HasRingHomProperty.appLE @Perfect f ‹_› ⟨V, hV⟩ ⟨U, hU⟩ hUV)

/-- A flat base change of a perfect morphism of schemes is perfect: if `f : X ⟶ S` is perfect, `g :
S' ⟶ S` is flat and the square with sides `g' : X' ⟶ X` and `f' : X' ⟶ S'` is cartesian, then `f'`
is perfect. -/
@[stacks 0688]
theorem perfect_of_isPullback_of_flat {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g) [Flat g] [Perfect f] :
    Perfect f' := by
  refine (perfect_iff_exists_appLE f').2 fun x ↦ ?_
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (g (f' x)))
  obtain ⟨V', hV', hxV', hV'V⟩ := exists_isAffineOpen_mem_and_subset (show f' x ∈ g ⁻¹ᵁ V from hxV)
  have hx : g' x ∈ f ⁻¹ᵁ V := by
    change (g' ≫ f) x ∈ V
    rw [sq.w]
    exact hxV
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨V', hV'⟩, ⟨g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V', IsAffineOpen.inf_preimage_of_isPullback sq hV hU hUV hV'
    hV'V rfl⟩, ⟨hxU, hxV'⟩, inf_le_right, perfect_appLE_of_isPullback sq hV hU hUV hV' hV'V rfl⟩

/-- The projection to a flat base from the fibre product of a perfect morphism with it is
perfect. -/
theorem perfect_pullback_snd {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) [Flat g]
    [Perfect f] : Perfect (Limits.pullback.snd f g) :=
  perfect_of_isPullback_of_flat (IsPullback.of_hasPullback f g)

end AlgebraicGeometry
