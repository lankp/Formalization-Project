/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentPerfectColimit.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineDictionaryNatural
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectUnion

/-!
# Relatively perfect objects along a relative descent situation

Let `S = lim Sᵢ` be a directed inverse limit of quasi-compact, quasi-separated schemes with affine
transition maps and `X₀ ⟶ S₀` a flat morphism of finite presentation with base changes `Xᵢ ⟶ Sᵢ`
and `X ⟶ S` ([Stacks, Tag 0DI6]).

For `K₀` pseudo-coherent and `L₀` in `D_QCoh(𝒪_{X₀})` of locally finite Tor dimension over
`(X₀ ⟶ S₀)⁻¹𝒪_{S₀}`, the map `colim_i Hom_{D(𝒪_{Xᵢ})}(Lf_{i0}^*K₀, Lf_{i0}^*L₀) ⟶
Hom_{D(𝒪_X)}(Lf₀^*K₀, Lf₀^*L₀)` is bijective ([Stacks, Tag 0DI7]). The category of `S`-perfect
objects of `D(𝒪_X)` is the colimit of the categories of `Sᵢ`-perfect objects of `D(𝒪_{Xᵢ})`
([Stacks, Tag 0DI8]).

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.homDescent_of_isPseudoCoherent`: the map on derived
  morphism sets is bijective ([Stacks, Tag 0DI7]).
* `AlgebraicGeometry.RelativeDescentSituation.homDescentAt_of_isPerfectAt`: full faithfulness of
  the comparison out of the colimit of the categories of relatively perfect objects.
* `AlgebraicGeometry.RelativeDescentSituation.perfectEssentiallySurjectiveCanonical`: its essential
  surjectivity.

## References

* [Stacks Project, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 0DI5](https://stacks.math.columbia.edu/tag/0DI5)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

/-- The limit `X = S ×_{S₀} X₀` as the base change of the stage `Xᵢ` along `S ⟶ Sᵢ`. -/
def limitIsoPullback (i : D.LaterIndex) :
    pullback (D.structureMapAt i) (D.descent.limitCone.π.app (op i.1)) ≅ D.limitScheme :=
  pullbackLeftPullbackSndIso D.X₀.hom (D.baseMap i) (D.descent.limitCone.π.app (op i.1)) ≪≫
    pullback.congrHom rfl (D.descent.limitCone.w (homOfLE i.2).op)

/-- Under `limitIsoPullback`, the structure morphism `X ⟶ S` of the limit is the second projection
of the pullback. -/
theorem limitIsoPullback_hom_structureMapLimit (i : D.LaterIndex) :
    (D.limitIsoPullback i).hom ≫ D.structureMapLimit =
      pullback.snd (D.structureMapAt i) (D.descent.limitCone.π.app (op i.1)) := by
  dsimp only [limitIsoPullback, Iso.trans_hom, pullback.congrHom, asIso_hom, structureMapLimit]
  rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]

/-- Under `limitIsoPullback`, the projection `X ⟶ Xᵢ` from the limit is the first projection of
the pullback. -/
theorem limitIsoPullback_hom_projection (i : D.LaterIndex) :
    (D.limitIsoPullback i).hom ≫ D.projection i =
      pullback.fst (D.structureMapAt i) (D.descent.limitCone.π.app (op i.1)) := by
  dsimp only [limitIsoPullback, Iso.trans_hom, pullback.congrHom, asIso_hom, projection,
    structureMapAt]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc]
    exact pullback.condition.symm

/-! ### Descent of derived morphisms from a pseudo-coherent object -/

/-- Locally finite Tor dimension over `S₀` passes to an affine open `V₀ ⊆ X₀` lying over an open
`W₀ ⊆ S₀`, read over `V₀ ⟶ W₀`. -/
theorem locallyHasFiniteTorDimension_resLE
    (W₀ : (D.descent.system.obj (op D.descent.base)).Opens) (V₀ : D.X₀.left.Opens)
    (hV₀ : IsAffineOpen V₀) (hVW : V₀ ≤ D.X₀.hom ⁻¹ᵁ W₀)
    (L₀ : DerivedCategory (OXMod.{u, u} D.X₀.left.toRingedSpace))
    (h : RingedSpace.LocallyHasFiniteTorDimension
      (RingedSpace.inverseImage (D.descent.system.obj (op D.descent.base)).toRingedSpace
        D.X₀.hom.base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((Scheme.Hom.derivedScalarRestriction D.X₀.hom).obj L₀)) :
    RingedSpace.LocallyHasFiniteTorDimension
      (RingedSpace.inverseImage W₀.toScheme.toRingedSpace (D.X₀.hom.resLE W₀ V₀ hVW).base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((Scheme.Hom.derivedScalarRestriction (D.X₀.hom.resLE W₀ V₀ hVW)).obj
        ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀)) := by
  have : CompactSpace V₀.toScheme := isCompact_iff_compactSpace.mp hV₀.isCompact
  exact (Scheme.Hom.locallyHasFiniteTorDimension_baseOpen_iff (D.X₀.hom.resLE W₀ V₀ hVW) W₀.ι
    (Scheme.Hom.resLE_comp_ι _ _) _).1
    (Scheme.Hom.locallyHasFiniteTorDimension_derivedScalarRestriction_comp_openImmersion D.X₀.hom
      V₀.ι L₀ h)

/-- **Descent of derived morphisms** ([Stacks, Tag 0DI7]). In a relative descent situation let `K₀`
and `L₀` be objects of `D(𝒪_{X₀})` with `K₀` pseudo-coherent and `L₀` in `D_QCoh(𝒪_{X₀})` of locally
finite Tor dimension as an object of `D((X₀ ⟶ S₀)⁻¹𝒪_{S₀})`. Then `colim_i
Hom_{D(𝒪_{Xᵢ})}(Lf_{i0}^*K₀, Lf_{i0}^*L₀) ⟶ Hom_{D(𝒪_X)}(Lf₀^*K₀, Lf₀^*L₀)` is bijective. -/
theorem homDescent_of_isPseudoCoherent
    (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))
    (hK₀ : RingedSpace.IsPseudoCoherent (X := D.X₀.left.toRingedSpace) K₀)
    (hL₀qc : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor D.X₀.left.Modules n).obj L₀).IsQuasicoherent)
    (hL₀tor : RingedSpace.LocallyHasFiniteTorDimension
      (RingedSpace.inverseImage (D.descent.system.obj (op D.descent.base)).toRingedSpace
        D.X₀.hom.base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((Scheme.Hom.derivedScalarRestriction D.X₀.hom).obj L₀)) :
    D.HomDescent K₀ L₀ :=
  D.homDescent_of_restrictHomDescent_shift_isAffineOpenOverAffine K₀ L₀
    fun V₀ hV₀ ⟨W₀, hW₀, hVW⟩ n ↦
      D.restrictHomDescent_of_isAffineOpen_resLE W₀ V₀ hV₀ hVW hW₀ (K₀⟦n⟧) L₀ (hK₀.shift n)
        hL₀qc (D.locallyHasFiniteTorDimension_resLE W₀ V₀ hV₀ hVW L₀ hL₀tor)

/-! ### Descent of relatively perfect objects -/

/-- For `Sᵢ`-perfect objects `K` and `L` of `D(𝒪_{Xᵢ})`, the map `colim_{j ≥ i}
Hom_{D(𝒪_{Xⱼ})}(Lf_{ji}^*K, Lf_{ji}^*L) ⟶ Hom_{D(𝒪_X)}(Lfᵢ^*K, Lfᵢ^*L)` is bijective. -/
theorem homDescentAt_of_isPerfectAt (i : D.LaterIndex)
    (K L : DerivedCategory (OXMod.{u, u} (D.schemeAt i).toRingedSpace))
    (hK : D.IsPerfectAt i K) (hL : D.IsPerfectAt i L) : D.HomDescentAt i K L :=
  D.homDescentAt_of_reindex i K L ((D.reindex i).homDescent_of_isPseudoCoherent K L hK.1
    (isQuasicoherentDerived_of_isPseudoCoherent (D.schemeAt i) L hL.1) hL.2)

/-- Essential surjectivity of the comparison out of the colimit of the categories of relatively
perfect objects. Every `S`-perfect object of `D(𝒪_X)` is the derived pullback, from some stage `i`,
of an `Sᵢ`-perfect object of `D(𝒪_{Xᵢ})`. -/
theorem perfectEssentiallySurjectiveCanonical : D.PerfectEssentiallySurjectiveCanonical :=
  D.perfectEssentiallySurjectiveCanonical_of_fullyFaithful
    fun D' ↦ D'.homDescentAt_of_isPerfectAt

end AlgebraicGeometry.RelativeDescentSituation
