/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDifferentials/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative

/-!
# Relative differentials on an open and Kähler differentials of its sections

Let `f : X ⟶ S` be a morphism of schemes, `V` an open of `S` and `U ≤ f ⁻¹ᵁ V` an open of `X`. The
universal property of the Kähler differentials gives a map `Ω_{Γ(X, U) / Γ(S, V)} ⟶ Γ(Ω_{X/S}, U)`.
It carries the universal derivation to the universal relative derivation and is the only possible
inverse of an isomorphism compatible with the derivations.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineDifferentials.comorphismDerivation`: a derivation relative to
  `f⁻¹ 𝒪_S`, read as a derivation relative to the comorphism of `f`.
* `DCAG.AlgebraicGeometry.AffineDifferentials.sectionsDerivation`: the universal relative derivation
  as a derivation of `Γ(X, U)` over `Γ(S, V)`.
* `DCAG.AlgebraicGeometry.AffineDifferentials.kaehlerToSections`: the map
  `Ω_{Γ(X, U) / Γ(S, V)} ⟶ Γ(Ω_{X/S}, U)`.

## Main results

* `DCAG.AlgebraicGeometry.AffineDifferentials.iso_unique`: at most one isomorphism
  `Γ(Ω_{X/S}, U) ≅ Ω_{Γ(X, U) / Γ(S, V)}` is compatible with the universal derivations.
* `DCAG.AlgebraicGeometry.AffineDifferentials.existsUnique_affineDifferentialsIso_iff_isIso`: there
  is exactly one if and only if `kaehlerToSections` is an isomorphism.

## References

* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.AffineDifferentials

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Reading a relative derivation along the comorphism -/

/-- A derivation of the structure sheaf of `X` relative to the inverse image of the structure
sheaf of `S`, read as a derivation relative to the comorphism of `f`. -/
noncomputable def comorphismDerivation (M : X.Modules)
    (D : SheafOfModules.SheafDerivation (inverseImageStructureMap f) M) :
    PresheafOfModulesOfCommRing.Derivation M.val f.c := by
  refine { d := D.d, d_mul := D.d_mul, d_map := D.d_map, d_app := fun {V} a => ?_ }
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base
  let fc : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf := ⟨f.c⟩
  have hfc : adj.homEquiv S.sheaf X.sheaf (inverseImageStructureMap f) = fc :=
    (adj.homEquiv S.sheaf X.sheaf).apply_symm_apply fc
  change D.d ((fc.hom.app V).hom a) = 0
  rw [← hfc, adj.homEquiv_unit]
  exact D.d_app (((adj.unit.app S.sheaf).hom.app V).hom a)

/-- Reading a relative derivation along the comorphism does not change its underlying additive
map on an open. -/
theorem comorphismDerivation_d (M : X.Modules)
    (D : SheafOfModules.SheafDerivation (inverseImageStructureMap f) M) (U : X.Opens) :
    (comorphismDerivation f M D).d (X := .op U) = D.d := rfl

/-- A derivation of the structure sheaf of `X` relative to the inverse image of the structure
sheaf of `S` annihilates the image of `Γ(S, V)` in `Γ(X, U)`, for every open `U ≤ f ⁻¹ᵁ V`. -/
theorem d_appLE_eq_zero (M : X.Modules)
    (D : SheafOfModules.SheafDerivation (inverseImageStructureMap f) M)
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (r : Γ(S, V)) :
    D.d ((f.appLE V U hUV).hom r) = 0 := by
  have h0 : D.d ((f.app V).hom r) = 0 := by
    rw [← comorphismDerivation_d f M D (f ⁻¹ᵁ V)]
    exact (comorphismDerivation f M D).d_app (X := .op V) r
  have h1 : D.d ((X.presheaf.map (homOfLE hUV).op).hom ((f.app V).hom r)) =
      M.val.map (homOfLE hUV).op (D.d ((f.app V).hom r)) := by
    rw [← comorphismDerivation_d f M D U, ← comorphismDerivation_d f M D (f ⁻¹ᵁ V)]
    exact (comorphismDerivation f M D).d_map (homOfLE hUV).op _
  exact h1.trans ((congrArg _ h0).trans (map_zero _))

/-! ### The comparison with the Kähler differentials of the sections -/

variable (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)

/-- The universal relative derivation of `f`, read on an open `U ≤ f ⁻¹ᵁ V` as a derivation of
`Γ(X, U)` relative to the ring map `Γ(S, V) ⟶ Γ(X, U)` induced by `f`. -/
noncomputable def sectionsDerivation :
    ((Scheme.Hom.relativeDifferentials f).val.obj (.op U)).Derivation (f.appLE V U hUV) :=
  ModuleCat.Derivation.mk (fun a => (Scheme.Hom.universalRelativeDerivation f).d a)
    (fun a b => map_add _ a b)
    (fun a b => (Scheme.Hom.universalRelativeDerivation f).d_mul a b)
    (fun r => d_appLE_eq_zero f _ (Scheme.Hom.universalRelativeDerivation f) V U hUV r)

/-- The canonical map from the Kähler differentials of `Γ(S, V) ⟶ Γ(X, U)` to the sections of
the sheaf of relative differentials of `f` on `U`, for any open `U ≤ f ⁻¹ᵁ V`. -/
noncomputable def kaehlerToSections :
    CommRingCat.KaehlerDifferential (f.appLE V U hUV) ⟶
      (Scheme.Hom.relativeDifferentials f).val.obj (.op U) :=
  (sectionsDerivation f V U hUV).desc

/-- The canonical map carries the universal differential of a section of the structure sheaf to
the universal relative differential of that section. -/
theorem kaehlerToSections_d (a : Γ(X, U)) :
    (kaehlerToSections f V U hUV).hom (CommRingCat.KaehlerDifferential.d a) =
      (Scheme.Hom.universalRelativeDerivation f).d a :=
  (sectionsDerivation f V U hUV).desc_d a

/-! ### Uniqueness -/

/-- If `g ≫ h = 𝟙` and `g x = y`, then `h y = x`. -/
private theorem hom_apply_eq_of_comp_eq_id {R : Type*} [Ring R] {A B : ModuleCat R}
    {g : A ⟶ B} {h : B ⟶ A} (hgh : g ≫ h = 𝟙 A) {x : A} {y : B} (hx : g.hom x = y) :
    h.hom y = x :=
  (congrArg (fun z => ModuleCat.Hom.hom h z) hx).symm.trans
    (congrArg (fun k => ModuleCat.Hom.hom k x) hgh)

/-- An isomorphism from the sections of the relative differentials on `U` to the Kähler
differentials of the sections, carrying the universal relative derivation to the
ring-theoretic one, has an inverse that carries universal differentials to universal relative
differentials. -/
theorem inv_hom_apply_d
    (e : (Scheme.Hom.relativeDifferentials f).val.obj (.op U) ≅
      CommRingCat.KaehlerDifferential (f.appLE V U hUV))
    (he : ∀ a : Γ(X, U), e.hom.hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
      CommRingCat.KaehlerDifferential.d a) (a : Γ(X, U)) :
    e.inv.hom (CommRingCat.KaehlerDifferential.d a) =
      (Scheme.Hom.universalRelativeDerivation f).d a :=
  hom_apply_eq_of_comp_eq_id e.hom_inv_id (he a)

/-- An isomorphism from the sections on `U` of the sheaf of relative differentials to the
Kähler differentials of the sections, compatible with the universal derivations, has the
canonical comparison map as its inverse. -/
theorem kaehlerToSections_eq_inv
    (e : (Scheme.Hom.relativeDifferentials f).val.obj (.op U) ≅
      CommRingCat.KaehlerDifferential (f.appLE V U hUV))
    (he : ∀ a : Γ(X, U), e.hom.hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
      CommRingCat.KaehlerDifferential.d a) :
    kaehlerToSections f V U hUV = e.inv := by
  ext a
  exact (kaehlerToSections_d f V U hUV a).trans
    (inv_hom_apply_d f V U hUV e he a).symm

/-- **Stacks 01UT, uniqueness.** There is at most one isomorphism from the
sections on `U` of the sheaf of relative differentials of `f` to the Kähler differentials of
`Γ(S, V) ⟶ Γ(X, U)` carrying the universal relative derivation to the ring-theoretic universal
derivation. -/
theorem iso_unique
    (e e' : (Scheme.Hom.relativeDifferentials f).val.obj (.op U) ≅
      CommRingCat.KaehlerDifferential (f.appLE V U hUV))
    (he : ∀ a : Γ(X, U), e.hom.hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
      CommRingCat.KaehlerDifferential.d a)
    (he' : ∀ a : Γ(X, U), e'.hom.hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
      CommRingCat.KaehlerDifferential.d a) :
    e = e' :=
  Iso.ext ((Iso.inv_eq_inv e e').1
    ((kaehlerToSections_eq_inv f V U hUV e he).symm.trans
      (kaehlerToSections_eq_inv f V U hUV e' he')))

/-- The sections on `U` of the sheaf of relative differentials of `f` are uniquely isomorphic to the
Kähler differentials of `Γ(S, V) ⟶ Γ(X, U)`, compatibly with the universal derivations, if and only
if `kaehlerToSections` is an isomorphism. -/
theorem existsUnique_affineDifferentialsIso_iff_isIso :
    (∃! e : (Scheme.Hom.relativeDifferentials f).val.obj (.op U) ≅
        CommRingCat.KaehlerDifferential (f.appLE V U hUV),
      ∀ a : Γ(X, U), e.hom.hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
        CommRingCat.KaehlerDifferential.d a) ↔ IsIso (kaehlerToSections f V U hUV) := by
  refine ⟨fun ⟨e, he, _⟩ => ?_, fun h => ?_⟩
  · have hk : kaehlerToSections f V U hUV = e.inv := kaehlerToSections_eq_inv f V U hUV e he
    exact ⟨⟨e.hom, hk ▸ e.inv_hom_id, hk ▸ e.hom_inv_id⟩⟩
  · have key : ∀ a : Γ(X, U),
        (inv (kaehlerToSections f V U hUV)).hom
            ((Scheme.Hom.universalRelativeDerivation f).d a) =
          CommRingCat.KaehlerDifferential.d a := fun a =>
      hom_apply_eq_of_comp_eq_id (IsIso.hom_inv_id (kaehlerToSections f V U hUV))
        (kaehlerToSections_d f V U hUV a)
    refine ⟨(asIso (kaehlerToSections f V U hUV)).symm, key, fun e' he' => ?_⟩
    exact iso_unique f V U hUV e' _ he' key

end DCAG.AlgebraicGeometry.AffineDifferentials

end
