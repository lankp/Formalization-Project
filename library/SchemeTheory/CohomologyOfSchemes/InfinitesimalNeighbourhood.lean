/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalNeighbourhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.Divisors.CoherentPullback.Basic

/-!
# Infinitesimal neighbourhoods of a fibre

Let `f : X ⟶ Y` be a morphism of schemes, `y ∈ Y` and `𝔪` the maximal ideal of `𝒪_{Y,y}`.  The
`n`-th infinitesimal neighbourhood of the fibre `X_y` is `Xₙ = X ×_Y Spec (𝒪_{Y,y} / 𝔪ⁿ)`.  For
`n ≤ m` it is a closed subscheme of `Xₘ`, and `X₁` is the fibre.

## Main definitions

* `infinitesimalBase`: the morphism `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Y`.
* `infinitesimalNeighbourhood`: the scheme `Xₙ`.
* `infinitesimalTransition`: the closed immersion `Xₙ ⟶ Xₘ` for `n ≤ m`.
* `fiberIsoInfinitesimalNeighbourhoodOne`: the isomorphism `X_y ≅ X₁`.

## Main results

* `isPullback_infinitesimalTransition`: `Xₙ` is the base change of `Xₘ` to `Spec (𝒪_{Y,y} / 𝔪ⁿ)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01J7, 02OD
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.FormalFunctions

variable {X Y : Scheme.{u}}

/-! ### The rings `𝒪_{Y,y} / 𝔪ⁿ` -/

/-- The maximal ideal `𝔪` of the local ring `𝒪_{Y,y}`. -/
abbrev stalkMaximalIdeal (y : Y) : Ideal (Y.presheaf.stalk y) :=
  IsLocalRing.maximalIdeal (Y.presheaf.stalk y)

/-- The ring `𝒪_{Y,y} / 𝔪ⁿ`. -/
abbrev stalkQuotient (y : Y) (n : ℕ) : CommRingCat.{u} :=
  .of (Y.presheaf.stalk y ⧸ stalkMaximalIdeal y ^ n)

/-- The projection `𝒪_{Y,y} ⟶ 𝒪_{Y,y} / 𝔪ⁿ`. -/
abbrev toStalkQuotient (y : Y) (n : ℕ) : Y.presheaf.stalk y ⟶ stalkQuotient y n :=
  CommRingCat.ofHom (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n))

/-- If `Y` is locally Noetherian, then `𝒪_{Y,y} / 𝔪ⁿ` is a Noetherian ring. -/
instance isNoetherianRing_stalkQuotient [IsLocallyNoetherian Y] (y : Y) (n : ℕ) :
    IsNoetherianRing (stalkQuotient y n) :=
  Ideal.Quotient.isNoetherianRing _

/-- The morphism `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Spec 𝒪_{Y,y}` is a closed immersion. -/
instance isClosedImmersion_specMap_toStalkQuotient (y : Y) (n : ℕ) :
    IsClosedImmersion (Spec.map (toStalkQuotient y n)) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The projection `𝒪_{Y,y} / 𝔪ᵐ ⟶ 𝒪_{Y,y} / 𝔪ⁿ` for `n ≤ m`. -/
abbrev stalkQuotientFactor (y : Y) {n m : ℕ} (h : n ≤ m) :
    stalkQuotient y m ⟶ stalkQuotient y n :=
  CommRingCat.ofHom
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := stalkMaximalIdeal y) h))

/-- The morphism `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Y`. -/
def infinitesimalBase (y : Y) (n : ℕ) : Spec (stalkQuotient y n) ⟶ Y :=
  Spec.map (toStalkQuotient y n) ≫ Y.fromSpecStalk y

/-- The morphism `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Y` is a preimmersion. -/
instance isPreimmersion_infinitesimalBase (y : Y) (n : ℕ) :
    IsPreimmersion (infinitesimalBase y n) :=
  inferInstanceAs (IsPreimmersion (Spec.map (toStalkQuotient y n) ≫ Y.fromSpecStalk y))

/-- The morphism `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Spec (𝒪_{Y,y} / 𝔪ᵐ)` for `n ≤ m`. -/
def baseTransition (y : Y) {n m : ℕ} (h : n ≤ m) :
    Spec (stalkQuotient y n) ⟶ Spec (stalkQuotient y m) :=
  Spec.map (stalkQuotientFactor y h)

/-- The morphism `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Spec (𝒪_{Y,y} / 𝔪ᵐ)` is a closed immersion. -/
instance isClosedImmersion_baseTransition (y : Y) {n m : ℕ} (h : n ≤ m) :
    IsClosedImmersion (baseTransition y h) :=
  IsClosedImmersion.spec_of_surjective (stalkQuotientFactor y h)
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := stalkMaximalIdeal y) h))

/-- The projections from `𝒪_{Y,y}` are compatible with those for `n ≤ m`. -/
@[simp]
theorem toStalkQuotient_comp_stalkQuotientFactor (y : Y) {n m : ℕ} (h : n ≤ m) :
    toStalkQuotient y m ≫ stalkQuotientFactor y h = toStalkQuotient y n :=
  congrArg CommRingCat.ofHom
    (Ideal.Quotient.factor_comp_mk (Ideal.pow_le_pow_right (I := stalkMaximalIdeal y) h))

/-- The projection for `n ≤ n` is the identity. -/
@[simp]
theorem stalkQuotientFactor_refl (y : Y) (n : ℕ) :
    stalkQuotientFactor y (le_refl n) = 𝟙 (stalkQuotient y n) :=
  (congrArg CommRingCat.ofHom
    (Ideal.Quotient.factor_eq (S := stalkMaximalIdeal y ^ n))).trans CommRingCat.ofHom_id

/-- The projections compose for `n ≤ m ≤ k`. -/
@[simp]
theorem stalkQuotientFactor_comp (y : Y) {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    stalkQuotientFactor y h₂ ≫ stalkQuotientFactor y h₁ =
      stalkQuotientFactor y (h₁.trans h₂) :=
  congrArg CommRingCat.ofHom
    (Ideal.Quotient.factor_comp (Ideal.pow_le_pow_right (I := stalkMaximalIdeal y) h₂)
      (Ideal.pow_le_pow_right (I := stalkMaximalIdeal y) h₁))

/-- The morphisms `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Spec (𝒪_{Y,y} / 𝔪ᵐ)` are morphisms over `Y`. -/
@[simp]
theorem baseTransition_comp_infinitesimalBase (y : Y) {n m : ℕ} (h : n ≤ m) :
    baseTransition y h ≫ infinitesimalBase y m = infinitesimalBase y n := by
  rw [infinitesimalBase, infinitesimalBase, baseTransition, ← Category.assoc, ← Spec.map_comp,
    toStalkQuotient_comp_stalkQuotientFactor]

/-- The morphism of spectra for `n ≤ n` is the identity. -/
@[simp]
theorem baseTransition_refl (y : Y) (n : ℕ) : baseTransition y (le_refl n) = 𝟙 _ := by
  rw [baseTransition, stalkQuotientFactor_refl, Spec.map_id]

/-- The morphisms of spectra compose for `n ≤ m ≤ k`. -/
@[simp]
theorem baseTransition_comp (y : Y) {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    baseTransition y h₁ ≫ baseTransition y h₂ = baseTransition y (h₁.trans h₂) := by
  rw [baseTransition, baseTransition, baseTransition, ← Spec.map_comp,
    stalkQuotientFactor_comp]

/-! ### The infinitesimal neighbourhoods -/

/-- The `n`-th infinitesimal neighbourhood `Xₙ = X ×_Y Spec (𝒪_{Y,y} / 𝔪ⁿ)` of the fibre of `f` over
`y`. -/
@[stacks 02OD "the schemes Xₙ"]
abbrev infinitesimalNeighbourhood (f : X ⟶ Y) (y : Y) (n : ℕ) : Scheme.{u} :=
  pullback f (infinitesimalBase y n)

/-- The projection `Xₙ ⟶ X`. -/
abbrev infinitesimalι (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalNeighbourhood f y n ⟶ X :=
  pullback.fst f (infinitesimalBase y n)

/-- The projection `Xₙ ⟶ Spec (𝒪_{Y,y} / 𝔪ⁿ)`. -/
abbrev infinitesimalStructure (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalNeighbourhood f y n ⟶ Spec (stalkQuotient y n) :=
  pullback.snd f (infinitesimalBase y n)

/-- The cartesian square of `Xₙ` commutes. -/
theorem infinitesimalι_comp (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalι f y n ≫ f = infinitesimalStructure f y n ≫ infinitesimalBase y n :=
  pullback.condition

/-! ### The morphisms between the neighbourhoods -/

/-- The morphism `Xₙ ⟶ Xₘ` for `n ≤ m`. -/
def infinitesimalTransition (f : X ⟶ Y) (y : Y) {n m : ℕ} (h : n ≤ m) :
    infinitesimalNeighbourhood f y n ⟶ infinitesimalNeighbourhood f y m :=
  pullback.lift (infinitesimalι f y n) (infinitesimalStructure f y n ≫ baseTransition y h)
    (by rw [infinitesimalι_comp, Category.assoc, baseTransition_comp_infinitesimalBase])

/-- The morphism `Xₙ ⟶ Xₘ` is a morphism over `X`. -/
@[reassoc (attr := simp)]
theorem infinitesimalTransition_ι (f : X ⟶ Y) (y : Y) {n m : ℕ} (h : n ≤ m) :
    infinitesimalTransition f y h ≫ infinitesimalι f y m = infinitesimalι f y n :=
  pullback.lift_fst _ _ _

/-- The morphism `Xₙ ⟶ Xₘ` lies over `Spec (𝒪_{Y,y} / 𝔪ⁿ) ⟶ Spec (𝒪_{Y,y} / 𝔪ᵐ)`. -/
@[reassoc (attr := simp)]
theorem infinitesimalTransition_structure (f : X ⟶ Y) (y : Y) {n m : ℕ} (h : n ≤ m) :
    infinitesimalTransition f y h ≫ infinitesimalStructure f y m =
      infinitesimalStructure f y n ≫ baseTransition y h :=
  pullback.lift_snd _ _ _

/-- The morphism `Xₙ ⟶ Xₙ` is the identity. -/
@[simp]
theorem infinitesimalTransition_refl (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalTransition f y (le_refl n) = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · simp
  · simp

/-- The morphisms `Xₙ ⟶ Xₘ` compose for `n ≤ m ≤ k`. -/
@[simp]
theorem infinitesimalTransition_comp (f : X ⟶ Y) (y : Y) {n m k : ℕ} (h₁ : n ≤ m)
    (h₂ : m ≤ k) :
    infinitesimalTransition f y h₁ ≫ infinitesimalTransition f y h₂ =
      infinitesimalTransition f y (h₁.trans h₂) := by
  refine pullback.hom_ext ?_ ?_
  · simp
  · rw [Category.assoc, infinitesimalTransition_structure, infinitesimalTransition_structure_assoc,
      baseTransition_comp, infinitesimalTransition_structure]

/-- Let the outer rectangle over `f` and `b ≫ g` be cartesian.  Then so is the square over `b` and
the base change of `f` along `g`. -/
private theorem isPullback_of_lift_pullback {B B' P : Scheme.{u}} (f : X ⟶ Y) (g : B ⟶ Y)
    (b : B' ⟶ B) (i : P ⟶ X) (s : P ⟶ B') (hP : IsPullback i s f (b ≫ g))
    (t : P ⟶ pullback f g) (ht₁ : t ≫ pullback.fst f g = i) (ht₂ : t ≫ pullback.snd f g = s ≫ b) :
    IsPullback t s (pullback.snd f g) b :=
  IsPullback.of_right (by rwa [ht₁]) ht₂ (IsPullback.of_hasPullback f g)

/-- The scheme `Xₙ` is the base change of `Xₘ` to `Spec (𝒪_{Y,y} / 𝔪ⁿ)`. -/
theorem isPullback_infinitesimalTransition (f : X ⟶ Y) (y : Y) {n m : ℕ} (h : n ≤ m) :
    IsPullback (infinitesimalTransition f y h) (infinitesimalStructure f y n)
      (infinitesimalStructure f y m) (baseTransition y h) := by
  refine isPullback_of_lift_pullback f _ _ _ _ ?_ _ (infinitesimalTransition_ι f y h)
    (infinitesimalTransition_structure f y h)
  rw [baseTransition_comp_infinitesimalBase]
  exact IsPullback.of_hasPullback _ _

/-- The morphism `Xₙ ⟶ Xₘ` is a closed immersion. -/
instance isClosedImmersion_infinitesimalTransition (f : X ⟶ Y) (y : Y) {n m : ℕ}
    (h : n ≤ m) : IsClosedImmersion (infinitesimalTransition f y h) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_infinitesimalTransition f y h).flip inferInstance

/-! ### The first neighbourhood is the fibre -/

/-- The ring `𝒪_{Y,y} / 𝔪¹` is the residue field of `y`. -/
def stalkQuotientOneIso (y : Y) : stalkQuotient y 1 ≅ Y.residueField y :=
  (Ideal.quotEquivOfEq (pow_one (stalkMaximalIdeal y))).toCommRingCatIso

/-- The projection to `𝒪_{Y,y} / 𝔪¹` is the residue map. -/
@[simp]
theorem toStalkQuotient_comp_stalkQuotientOneIso (y : Y) :
    toStalkQuotient y 1 ≫ (stalkQuotientOneIso y).hom = Y.residue y := by
  ext x
  exact Ideal.quotEquivOfEq_mk (pow_one (stalkMaximalIdeal y)) x

/-- The morphism `Spec (𝒪_{Y,y} / 𝔪¹) ⟶ Y` is `Spec κ(y) ⟶ Y`. -/
@[simp]
theorem specMap_stalkQuotientOneIso_comp_infinitesimalBase (y : Y) :
    Spec.map (stalkQuotientOneIso y).hom ≫ infinitesimalBase y 1 = Y.fromSpecResidueField y := by
  rw [infinitesimalBase, ← Category.assoc, ← Spec.map_comp,
    toStalkQuotient_comp_stalkQuotientOneIso, Scheme.fromSpecResidueField]

/-- The morphism `X_y ⟶ X₁` from the fibre. -/
def fiberToInfinitesimalNeighbourhoodOne (f : X ⟶ Y) (y : Y) :
    f.fiber y ⟶ infinitesimalNeighbourhood f y 1 :=
  pullback.lift (f.fiberι y)
    (f.fiberToSpecResidueField y ≫ Spec.map (stalkQuotientOneIso y).hom)
    (by rw [Category.assoc, specMap_stalkQuotientOneIso_comp_infinitesimalBase,
      Scheme.Hom.fiber_fac])

/-- The fibre `X_y` is the base change of `X₁` along `Spec κ(y) ≅ Spec (𝒪_{Y,y} / 𝔪¹)`. -/
theorem isPullback_fiberToInfinitesimalNeighbourhoodOne (f : X ⟶ Y) (y : Y) :
    IsPullback (fiberToInfinitesimalNeighbourhoodOne f y) (f.fiberToSpecResidueField y)
      (infinitesimalStructure f y 1) (Spec.map (stalkQuotientOneIso y).hom) := by
  refine isPullback_of_lift_pullback f _ _ _ _ ?_ _ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  rw [specMap_stalkQuotientOneIso_comp_infinitesimalBase]
  exact IsPullback.of_hasPullback _ _

/-- The morphism `X_y ⟶ X₁` is an isomorphism. -/
instance isIso_fiberToInfinitesimalNeighbourhoodOne (f : X ⟶ Y) (y : Y) :
    IsIso (fiberToInfinitesimalNeighbourhoodOne f y) :=
  (isPullback_fiberToInfinitesimalNeighbourhoodOne f y).isIso_fst_of_isIso

/-- The isomorphism `X_y ≅ X₁`. -/
def fiberIsoInfinitesimalNeighbourhoodOne (f : X ⟶ Y) (y : Y) :
    f.fiber y ≅ infinitesimalNeighbourhood f y 1 :=
  asIso (fiberToInfinitesimalNeighbourhoodOne f y)

end DCAG.FormalFunctions

end
