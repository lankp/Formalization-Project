/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalBaseIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.IdealSheafEqToHom
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.InfinitesimalNeighbourhood

/-!
# Infinitesimal neighbourhoods of a fibre as closed subschemes

Let `f : X ⟶ Y` be a morphism of schemes, `y ∈ Y` with maximal ideal `𝔪` of `𝒪_{Y,y}`, and
`X' = X ×_Y Spec 𝒪_{Y,y}`.  The infinitesimal neighbourhood `Xₙ = X ×_Y Spec (𝒪_{Y,y} / 𝔪ⁿ)` of the
fibre is the closed subscheme of `X'` of the ideal `(𝔪 𝒪_{X'})ⁿ`.

## Main definitions

* `stalkBaseChange`: the scheme `X'`.
* `infinitesimalBaseIdealSheaf`: the sheaf of ideals `𝔪 𝒪_{X'}`.
* `infinitesimalιBaseChange`: the closed immersion `Xₙ ⟶ X'`.
* `infinitesimalNeighbourhoodIsoSubscheme`: the isomorphism of `Xₙ` with the closed subscheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02OD
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.FormalFunctions

open DCAG.Cohomology.FormalFunctions (baseIdealSheaf baseIdealSheaf_pow)

variable {X Y : Scheme.{u}}

/-! ### The base change to the spectrum of the local ring -/

/-- The scheme `X' = X ×_Y Spec 𝒪_{Y,y}`. -/
abbrev stalkBaseChange (f : X ⟶ Y) (y : Y) : Scheme.{u} :=
  pullback f (Y.fromSpecStalk y)

/-- The projection `X' ⟶ X`. -/
abbrev stalkBaseChangeι (f : X ⟶ Y) (y : Y) : stalkBaseChange f y ⟶ X :=
  pullback.fst f (Y.fromSpecStalk y)

/-- The projection `X' ⟶ Spec 𝒪_{Y,y}`. -/
abbrev stalkBaseChangeStructure (f : X ⟶ Y) (y : Y) :
    stalkBaseChange f y ⟶ Spec (Y.presheaf.stalk y) :=
  pullback.snd f (Y.fromSpecStalk y)

/-- The sheaf of ideals `𝔪 𝒪_{X'}`. -/
abbrev infinitesimalBaseIdealSheaf (f : X ⟶ Y) (y : Y) :
    (stalkBaseChange f y).IdealSheafData :=
  baseIdealSheaf (Y.presheaf.stalk y) (stalkMaximalIdeal y) (stalkBaseChangeStructure f y)

/-! ### The infinitesimal neighbourhoods over the base change -/

/-- The scheme `Xₙ` is the base change of `X'` to `Spec (𝒪_{Y,y} / 𝔪ⁿ)`. -/
def infinitesimalNeighbourhoodIsoPullback (f : X ⟶ Y) (y : Y) (n : ℕ) :
    pullback (stalkBaseChangeStructure f y) (Spec.map (toStalkQuotient y n)) ≅
      infinitesimalNeighbourhood f y n :=
  pullbackLeftPullbackSndIso f (Y.fromSpecStalk y) (Spec.map (toStalkQuotient y n))

/-- The morphism `Xₙ ⟶ X'`. -/
def infinitesimalιBaseChange (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalNeighbourhood f y n ⟶ stalkBaseChange f y :=
  (infinitesimalNeighbourhoodIsoPullback f y n).inv ≫
    pullback.fst (stalkBaseChangeStructure f y) (Spec.map (toStalkQuotient y n))

/-- The morphism `Xₙ ⟶ X'` followed by `X' ⟶ X` is the projection `Xₙ ⟶ X`. -/
@[reassoc (attr := simp)]
theorem infinitesimalιBaseChange_comp_ι (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalιBaseChange f y n ≫ stalkBaseChangeι f y = infinitesimalι f y n := by
  have h : (infinitesimalNeighbourhoodIsoPullback f y n).hom ≫ infinitesimalι f y n =
      pullback.fst (stalkBaseChangeStructure f y) (Spec.map (toStalkQuotient y n)) ≫
        stalkBaseChangeι f y :=
    pullbackLeftPullbackSndIso_hom_fst f (Y.fromSpecStalk y) (Spec.map (toStalkQuotient y n))
  rw [infinitesimalιBaseChange, Category.assoc, ← h, Iso.inv_hom_id_assoc]

/-- The two morphisms `Xₙ ⟶ Spec 𝒪_{Y,y}`, over `X'` and over `Spec (𝒪_{Y,y} / 𝔪ⁿ)`, agree. -/
@[reassoc]
theorem infinitesimalιBaseChange_comp_structure (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalιBaseChange f y n ≫ stalkBaseChangeStructure f y =
      infinitesimalStructure f y n ≫ Spec.map (toStalkQuotient y n) := by
  have h : (infinitesimalNeighbourhoodIsoPullback f y n).hom ≫ infinitesimalStructure f y n =
      pullback.snd (stalkBaseChangeStructure f y) (Spec.map (toStalkQuotient y n)) :=
    pullbackLeftPullbackSndIso_hom_snd f (Y.fromSpecStalk y) (Spec.map (toStalkQuotient y n))
  rw [infinitesimalιBaseChange, Category.assoc, pullback.condition, ← Category.assoc,
    ← h, Iso.inv_hom_id_assoc]

/-- The morphism `Xₙ ⟶ X'` is a closed immersion. -/
instance isClosedImmersion_infinitesimalιBaseChange (f : X ⟶ Y) (y : Y) (n : ℕ) :
    IsClosedImmersion (infinitesimalιBaseChange f y n) := by
  rw [infinitesimalιBaseChange]
  infer_instance

/-- The morphism `Xₙ ⟶ Xₘ` is a morphism over `X'`. -/
@[reassoc (attr := simp)]
theorem infinitesimalTransition_comp_ιBaseChange (f : X ⟶ Y) (y : Y) {n m : ℕ}
    (h : n ≤ m) :
    infinitesimalTransition f y h ≫ infinitesimalιBaseChange f y m =
      infinitesimalιBaseChange f y n := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, infinitesimalιBaseChange_comp_ι, infinitesimalTransition_ι,
      infinitesimalιBaseChange_comp_ι]
  · rw [Category.assoc, infinitesimalιBaseChange_comp_structure,
      ← Category.assoc, infinitesimalTransition_structure, Category.assoc,
      infinitesimalιBaseChange_comp_structure, baseTransition, ← Spec.map_comp,
      toStalkQuotient_comp_stalkQuotientFactor]

/-! ### The infinitesimal neighbourhoods as closed subschemes -/

/-- The closed subscheme of `𝔪ⁿ 𝒪_{X'}` is the base change of `X'` to `Spec (𝒪_{Y,y} / 𝔪ⁿ)`. -/
def basePullbackIso (f : X ⟶ Y) (y : Y) (n : ℕ) :
    (baseIdealSheaf (Y.presheaf.stalk y) (stalkMaximalIdeal y ^ n)
        (stalkBaseChangeStructure f y)).subscheme ≅
      pullback (stalkBaseChangeStructure f y) (Spec.map (toStalkQuotient y n)) :=
  DCAG.PuncturedSpectrumPicard.baseIdealSubschemeIsoPullback (Y.presheaf.stalk y)
    (stalkMaximalIdeal y ^ n) (stalkBaseChangeStructure f y)

/-- The isomorphism with the base change is compatible with the morphisms to `X'`. -/
theorem basePullbackIso_hom_fst (f : X ⟶ Y) (y : Y) (n : ℕ) :
    (basePullbackIso f y n).hom ≫
        pullback.fst (stalkBaseChangeStructure f y) (Spec.map (toStalkQuotient y n)) =
      (baseIdealSheaf (Y.presheaf.stalk y) (stalkMaximalIdeal y ^ n)
        (stalkBaseChangeStructure f y)).subschemeι :=
  DCAG.PuncturedSpectrumPicard.baseIdealSubschemeIsoPullback_hom_fst (Y.presheaf.stalk y)
    (stalkMaximalIdeal y ^ n) (stalkBaseChangeStructure f y)

/-- The scheme `Xₙ` is the closed subscheme of `X'` of the ideal `(𝔪 𝒪_{X'})ⁿ`. -/
def infinitesimalNeighbourhoodIsoSubscheme (f : X ⟶ Y) (y : Y) (n : ℕ) :
    (infinitesimalBaseIdealSheaf f y ^ n).subscheme ≅ infinitesimalNeighbourhood f y n :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (baseIdealSheaf_pow (Y.presheaf.stalk y) (stalkMaximalIdeal y)
        (stalkBaseChangeStructure f y) n).symm) ≪≫
    basePullbackIso f y n ≪≫ infinitesimalNeighbourhoodIsoPullback f y n

/-- The isomorphism of the closed subscheme with `Xₙ` is compatible with the morphisms to `X'`. -/
@[reassoc (attr := simp)]
theorem infinitesimalNeighbourhoodIsoSubscheme_hom_comp_ιBaseChange (f : X ⟶ Y) (y : Y)
    (n : ℕ) :
    (infinitesimalNeighbourhoodIsoSubscheme f y n).hom ≫ infinitesimalιBaseChange f y n =
      (infinitesimalBaseIdealSheaf f y ^ n).subschemeι := by
  rw [infinitesimalNeighbourhoodIsoSubscheme, infinitesimalιBaseChange, Iso.trans_hom,
    Iso.trans_hom, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    basePullbackIso_hom_fst, eqToIso.hom,
    AlgebraicGeometry.eqToHom_subscheme_comp_subschemeι]
  exact (baseIdealSheaf_pow (Y.presheaf.stalk y) (stalkMaximalIdeal y)
    (stalkBaseChangeStructure f y) n).symm

/-- The isomorphisms of the closed subschemes with the `Xₙ` are compatible with the inclusions for
`n ≤ m`. -/
theorem infinitesimalNeighbourhoodIsoSubscheme_hom_comp_transition (f : X ⟶ Y) (y : Y)
    {n m : ℕ} (h : n ≤ m) :
    (infinitesimalNeighbourhoodIsoSubscheme f y n).hom ≫ infinitesimalTransition f y h =
      Scheme.IdealSheafData.inclusion
          (Scheme.IdealSheafData.pow_le_pow_of_le (infinitesimalBaseIdealSheaf f y) h) ≫
        (infinitesimalNeighbourhoodIsoSubscheme f y m).hom := by
  rw [← cancel_mono (infinitesimalιBaseChange f y m), Category.assoc, Category.assoc,
    infinitesimalTransition_comp_ιBaseChange,
    infinitesimalNeighbourhoodIsoSubscheme_hom_comp_ιBaseChange,
    infinitesimalNeighbourhoodIsoSubscheme_hom_comp_ιBaseChange,
    Scheme.IdealSheafData.inclusion_subschemeι]

end DCAG.FormalFunctions
