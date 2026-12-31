/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/ConnectedFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, names of modules; docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Fibres.IdempotentExtensionApproximation
public import SchemeTheory.CohomologyOfSchemes.Fibres.SectionsFromFibre
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.ConnectedFibresOverField
public import SchemeTheory.MoreOnMorphisms.GeometricallyConnectedFibre
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.Fiber.Proper
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Connectedness of the fibres in a Stein factorization

Let `f : X ⟶ S` be a proper surjective morphism with `f_*𝒪_X = 𝒪_S`.  A function on the fibre `X_s`
that extends over a neighbourhood of `s` comes from the residue field `κ(s)`, so idempotents of
`Γ(X_s, 𝒪)`, which extend by [Stacks, Tag 0G7X], are trivial, and `X_s` is connected.  By base
change to étale neighbourhoods the fibres of `f` are geometrically connected.  This applies to the
first factor of the Stein factorization of a proper morphism ([Stacks, Tag 03H2]).

## Main results

* `DCAG.AlgebraicGeometry.exists_appTop_eq_of_extendsOverNeighbourhood`: a function on `X_s` that
  extends over a neighbourhood comes from `κ(s)`.
* `DCAG.AlgebraicGeometry.connectedSpace_fiber_of_isIso_c`: the nonempty fibres of `f` are
  connected.
* `DCAG.AlgebraicGeometry.geometricallyConnected_fiberToSpecResidueField_of_isIso_c`: the fibres of
  `f` are geometrically connected.
* `DCAG.AlgebraicGeometry.flat_fromSpecResidueField_of_isIso_residue`: `Spec κ(x) ⟶ X` is flat if
  `𝒪_{X,x} = κ(x)`.
* `DCAG.SteinFactorization.geometricallyConnected_toNormalization_of_isProper`: the first factor of
  the Stein factorization of a proper morphism has geometrically connected fibres.

## References

* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 0G7X](https://stacks.math.columbia.edu/tag/0G7X)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The preimage of a neighbourhood of `s` under `Spec κ(s) ⟶ S` is everything. -/
theorem top_le_preimage_fromSpecResidueField {s : S} {U : S.Opens} (hs : s ∈ U) :
    (⊤ : (Spec (S.residueField s)).Opens) ≤ S.fromSpecResidueField s ⁻¹ᵁ U := by
  intro x _
  change S.fromSpecResidueField s x ∈ U
  rw [Scheme.fromSpecResidueField_apply]
  exact hs

/-- The ring of global sections of a nonempty fibre is nontrivial. -/
private theorem nontrivial_sections_fiber (f : X ⟶ S) (s : S) [Nonempty (f.fiber s)] :
    Nontrivial Γ(f.fiber s, ⊤) :=
  have : Nonempty ((⊤ : (f.fiber s).Opens)) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  Scheme.component_nontrivial _ ⊤

/-- The fibre of a surjective morphism over any point is nonempty. -/
private theorem nonempty_fiber_of_surjective (f : X ⟶ S) [Surjective f] (s : S) :
    Nonempty (f.fiber s) := by
  obtain ⟨x, hx⟩ := f.surjective s
  exact ⟨(f.fiberHomeo s).symm ⟨x, hx⟩⟩

/-- The restriction to the fibre `X_s` of the pullback of a section of `𝒪_S` over a neighbourhood of
`s` is the pullback of its value in `κ(s)`. -/
theorem app_comp_fiberι_appLE (f : X ⟶ S) (s : S) {U : S.Opens} (hs : s ∈ U) :
    f.app U ≫ (f.fiberι s).appLE (f ⁻¹ᵁ U) ⊤
        (Fibres.fiberι_preimage_preimage_eq_top f hs).ge =
      (S.fromSpecResidueField s).appLE U ⊤ (top_le_preimage_fromSpecResidueField hs) ≫
        (f.fiberToSpecResidueField s).appTop := by
  have hap : (f.fiberToSpecResidueField s).appTop
      = (f.fiberToSpecResidueField s).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact DCAG.AffineAlgebraEquivalence.appLE_congr_hom rfl _ _
  rw [hap, Scheme.Hom.appLE_comp_appLE (f.fiberToSpecResidueField s)
    (S.fromSpecResidueField s), Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE (f.fiberι s) f]
  exact DCAG.AffineAlgebraEquivalence.appLE_congr_hom (Scheme.Hom.fiber_fac f s) _ _

/-- Let `f : X ⟶ S` be a morphism with `f_*𝒪_X = 𝒪_S`.  A function on the fibre `X_s` that
extends over a neighbourhood of `s` is the pullback of a function on `Spec κ(s)`. -/
theorem exists_appTop_eq_of_extendsOverNeighbourhood (f : X ⟶ S) (s : S) (hc : IsIso f.c)
    {e : Γ(f.fiber s, ⊤)} (he : Fibres.ExtendsOverNeighbourhood f s e) :
    ∃ c, (f.fiberToSpecResidueField s).appTop c = e := by
  obtain ⟨U, hsU, a, ha⟩ := he
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (f.app U)).2 a
  refine ⟨(S.fromSpecResidueField s).appLE U ⊤ (top_le_preimage_fromSpecResidueField hsU) b, ?_⟩
  rw [← CommRingCat.comp_apply, ← app_comp_fiberι_appLE f s hsU, CommRingCat.comp_apply, hb, ha]

/-- Let `f : X ⟶ S` be a morphism with `f_*𝒪_X = 𝒪_S` and `X_s` a nonempty fibre.  An idempotent of
`Γ(X_s, 𝒪)` that extends over a neighbourhood of `s` is `0` or `1`. -/
theorem eq_zero_or_one_of_isIdempotentElem_of_extendsOverNeighbourhood (f : X ⟶ S) (s : S)
    (hc : IsIso f.c) [Nonempty (f.fiber s)] {e : Γ(f.fiber s, ⊤)} (hidem : IsIdempotentElem e)
    (he : Fibres.ExtendsOverNeighbourhood f s e) : e = 0 ∨ e = 1 := by
  have := nontrivial_sections_fiber f s
  obtain ⟨c, hc'⟩ := exists_appTop_eq_of_extendsOverNeighbourhood f s hc he
  set ψ : S.residueField s ⟶ Γ(f.fiber s, ⊤) :=
    (Scheme.ΓSpecIso (S.residueField s)).inv ≫ (f.fiberToSpecResidueField s).appTop with hψ
  have hinj : Function.Injective ψ.hom := RingHom.injective _
  set r : S.residueField s := (Scheme.ΓSpecIso (S.residueField s)).hom c with hr
  have hre : ψ r = e := by
    rw [hψ, hr]
    simpa using hc'
  have : IsIdempotentElem r := hinj <| by
    rw [map_mul, hre]
    exact hidem
  obtain h | h := IsIdempotentElem.iff_eq_zero_or_one.mp this
  · exact Or.inl (by rw [← hre, h, map_zero])
  · exact Or.inr (by rw [← hre, h, map_one])

/-- **The fibres are connected if `f_*𝒪_X = 𝒪_S`**: a nonempty fibre of a proper morphism
`f : X ⟶ S` with `f_*𝒪_X = 𝒪_S` is connected. -/
theorem connectedSpace_fiber_of_isIso_c (f : X ⟶ S) [IsProper f] (s : S) (hc : IsIso f.c)
    [Nonempty (f.fiber s)] : ConnectedSpace (f.fiber s) := by
  have := nontrivial_sections_fiber f s
  exact ProperGeomConnected.connectedSpace_of_isProper_of_isIdempotentElem
    (L := S.residueField s) (f.fiberToSpecResidueField s) fun e hidem ↦
      eq_zero_or_one_of_isIdempotentElem_of_extendsOverNeighbourhood f s hc hidem
        (Fibres.extendsOverNeighbourhood_of_isProper f s e hidem)

/-- **The fibres are geometrically connected if `f_*𝒪_X = 𝒪_S`**, for a proper and surjective
morphism `f : X ⟶ S`.  See also [Stacks, Tag 03H2]. -/
theorem geometricallyConnected_fiberToSpecResidueField_of_isIso_c (f : X ⟶ S) [IsProper f]
    [Surjective f] (s : S) (hc : IsIso f.c) :
    GeometricallyConnected (f.fiberToSpecResidueField s) := by
  rw [geometricallyConnected_fiber_iff_forall_etaleNeighborhood]
  intro U
  have : Flat U.toBase := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  have hpb : IsPullback (pullback.fst f U.toBase) (pullback.snd f U.toBase) f U.toBase :=
    IsPullback.of_hasPullback _ _
  have hc' : IsIso (pullback.snd f U.toBase).c := isIso_c_of_isPullback_of_flat hpb hc
  have := nonempty_fiber_of_surjective (pullback.snd f U.toBase) U.point
  exact connectedSpace_fiber_of_isIso_c _ U.point hc'

/-- The morphism `Spec κ(x) ⟶ X` is flat if the local ring `𝒪_{X,x}` is its residue field. -/
theorem flat_fromSpecResidueField_of_isIso_residue (x : X) [IsIso (X.residue x)] :
    Flat (X.fromSpecResidueField x) := by
  rw [Scheme.fromSpecResidueField]
  have h₁ : Flat (Spec.map (X.residue x)) := inferInstance
  have h₂ : Flat (X.fromSpecStalk x) := flat_fromSpecStalk X x
  exact MorphismProperty.comp_mem _ _ _ h₁ h₂

end DCAG.AlgebraicGeometry

namespace DCAG.SteinFactorization

open DCAG.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **The first factor of the Stein factorization has geometrically connected fibres**
([Stacks, Tag 03H2], a part of (1)): for a proper morphism `f : X ⟶ S` with Stein factorization
`X ⟶ S' ⟶ S`, the morphism `X ⟶ S'` has geometrically connected fibres.  See also
[EGA, III, 4.3.4]. -/
@[stacks 03H2 "a part of (1)"]
theorem geometricallyConnected_toNormalization_of_isProper (f : X ⟶ S) [IsProper f] :
    GeometricallyConnected f.toNormalization := by
  have := isProper_toNormalization f
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
  intro s
  exact geometricallyConnected_fiberToSpecResidueField_of_isIso_c f.toNormalization s
    (isIso_c_toNormalization f)

end DCAG.SteinFactorization
