/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.GenericStalkCriterion
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Locality
public import SchemeTheory.CohomologyOfSchemes.StalkBridge.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Divisors.ReflexiveExtensionGate.Basic
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry

/-!
# A criterion for the coherence of higher direct images

Let `f : X ⟶ S` be proper over an affine locally Noetherian scheme.  Coherence of all `Rᵖ f_* F`
passes from two terms of a short exact sequence to the third.  Hence it holds for all coherent `F`,
if every integral closed subscheme `Z` carries one coherent `G` with support `Z`, whose stalk at the
generic point is simple, such that all `Rᵖ f_* G` are coherent.

## Main results

* `AlgebraicGeometry.ProperCoherenceWitness.forall_isCoherent_higherDirectImage_twoOutOfThree`: two
  out of three.
* `AlgebraicGeometry.ProperCoherenceWitness.isCoherent_higherDirectImage_of_genericWitness`: the
  criterion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YI, 02O5
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProperCoherenceWitness

open AlgebraicGeometry.ProperCoherentImage

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Short exact sequences -/

/-- If all higher direct images of `T.X₁` and `T.X₂` in a short exact sequence `T` are coherent,
then so are those of `T.X₃`. -/
theorem isCoherent_higherDirectImage_X₃_of_shortExact {X S : Scheme.{u}} (f : X ⟶ S)
    {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (h₁ : ∀ p : ℕ,
      (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₁).IsCoherent)
    (h₂ : ∀ p : ℕ,
      (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₂).IsCoherent)
    (p : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₃).IsCoherent :=
  isCoherent_of_exact₄
    (f₀ := ((higherDirectImageDeltaFunctor f).functor p).map T.f)
    (f₁ := ((higherDirectImageDeltaFunctor f).functor p).map T.g)
    (f₂ := (higherDirectImageDeltaFunctor f).δ hT p)
    (f₃ := ((higherDirectImageDeltaFunctor f).functor (p + 1)).map T.f)
    ((higherDirectImageDeltaFunctor f).map_f_comp_map_g (S := T) p)
    ((higherDirectImageDeltaFunctor f).map_g_δ hT p)
    ((higherDirectImageDeltaFunctor f).δ_map_f hT p)
    ((higherDirectImageDeltaFunctor f).exact_map hT p)
    ((higherDirectImageDeltaFunctor f).exact_δ₁ hT p)
    ((higherDirectImageDeltaFunctor f).exact_δ₂ hT p)
    (h₁ p) (h₂ p) (h₁ (p + 1)) (h₂ (p + 1))

/-- If all higher direct images of `T.X₂` and `T.X₃` in a short exact sequence `T` are coherent,
then so are those of `T.X₁`. -/
theorem isCoherent_higherDirectImage_X₁_of_shortExact {X S : Scheme.{u}} (f : X ⟶ S)
    {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (h₂ : ∀ p : ℕ,
      (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₂).IsCoherent)
    (h₃ : ∀ p : ℕ,
      (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₃).IsCoherent)
    (p : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj T.X₁).IsCoherent := by
  match p with
  | 0 =>
      have hZ : IsZero (⊤_ S.Modules) :=
        (isZero_zero S.Modules).of_iso (HasZeroObject.zeroIsoTerminal (C := S.Modules)).symm
      have hzc := ObjectProperty.prop_of_isZero
        (P := fun M : SheafOfModules.{u} S.ringCatSheaf ↦ M.IsCoherent) hZ
      exact isCoherent_of_exact₄
        (f₀ := (0 : (⊤_ S.Modules) ⟶ (⊤_ S.Modules)))
        (f₁ := (0 : (⊤_ S.Modules) ⟶ ((higherDirectImageDeltaFunctor f).functor 0).obj T.X₁))
        (f₂ := ((higherDirectImageDeltaFunctor f).functor 0).map T.f)
        (f₃ := ((higherDirectImageDeltaFunctor f).functor 0).map T.g)
        zero_comp zero_comp
        ((higherDirectImageDeltaFunctor f).map_f_comp_map_g (S := T) 0)
        (ShortComplex.exact_of_isZero_X₂ _ hZ)
        ((ShortComplex.exact_iff_mono _ rfl).2 ((higherDirectImageDeltaFunctor f).mono_map_f hT))
        ((higherDirectImageDeltaFunctor f).exact_map hT 0)
        hzc hzc (h₂ 0) (h₃ 0)
  | (q + 1) =>
      exact isCoherent_of_exact₄
        (f₀ := ((higherDirectImageDeltaFunctor f).functor q).map T.g)
        (f₁ := (higherDirectImageDeltaFunctor f).δ hT q)
        (f₂ := ((higherDirectImageDeltaFunctor f).functor (q + 1)).map T.f)
        (f₃ := ((higherDirectImageDeltaFunctor f).functor (q + 1)).map T.g)
        ((higherDirectImageDeltaFunctor f).map_g_δ hT q)
        ((higherDirectImageDeltaFunctor f).δ_map_f hT q)
        ((higherDirectImageDeltaFunctor f).map_f_comp_map_g (S := T) (q + 1))
        ((higherDirectImageDeltaFunctor f).exact_δ₁ hT q)
        ((higherDirectImageDeltaFunctor f).exact_δ₂ hT q)
        ((higherDirectImageDeltaFunctor f).exact_map hT (q + 1))
        (h₂ q) (h₃ q) (h₂ (q + 1)) (h₃ (q + 1))

/-- If all higher direct images of two terms of a short exact sequence are coherent, then so are
those of the third. -/
theorem forall_isCoherent_higherDirectImage_twoOutOfThree {X S : Scheme.{u}} (f : X ⟶ S)
    (T : ShortComplex X.Modules) (hT : T.ShortExact) :
    ((∀ q : ℕ, (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₁).IsCoherent) ∧
        (∀ q : ℕ,
          (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₂).IsCoherent) →
        ∀ q : ℕ, (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₃).IsCoherent)
      ∧ ((∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₁).IsCoherent) ∧
          (∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₃).IsCoherent) →
          ∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₂).IsCoherent)
      ∧ ((∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₂).IsCoherent) ∧
          (∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₃).IsCoherent) →
          ∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj T.X₁).IsCoherent) :=
  ⟨fun h q ↦ isCoherent_higherDirectImage_X₃_of_shortExact f hT h.1 h.2 q,
    fun h q ↦ isCoherent_higherDirectImage_X₂_of_shortExact f hT h.1 h.2 q,
    fun h q ↦ isCoherent_higherDirectImage_X₁_of_shortExact f hT h.1 h.2 q⟩

/-! ### The criterion -/

/-- Let `f : X ⟶ S` be proper over an affine locally Noetherian scheme.  Suppose that for every
integral closed subscheme `Z` of `X` with generic point `ξ` there is a coherent `G` with support
`Z`, whose stalk at `ξ` is annihilated by the maximal ideal and has length one, such that all
`Rᵖ f_* G` are coherent.  Then all `Rᵖ f_* F` are coherent, for every coherent `F`. -/
theorem isCoherent_higherDirectImage_of_genericWitness {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] [IsLocallyNoetherian S] [IsProper f]
    (hgeneric : ∀ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i → IsIntegral Z →
      ∀ ξ : X, IsGenericPoint ξ (Set.range i.base) →
        ∃ G : X.Modules, SheafOfModules.IsCoherent G ∧
          SheafOfModules.supp G = Set.range i.base ∧
          DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
          (letI : Module (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
            PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
              (R := X.presheaf) G.val ξ
           Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) ∧
          ∀ q : ℕ,
            (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj G).IsCoherent)
    (F : X.Modules) (hF : F.IsCoherent) (p : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj F).IsCoherent :=
  have : IsNoetherian X := isNoetherian_of_isProper_of_isAffine f
  DCAG.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_generic_stalk X
    (fun G ↦ ∀ q : ℕ,
      (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj G).IsCoherent)
    (isCoherent_higherDirectImage_terminal f)
    (fun T hT _ _ _ ↦ forall_isCoherent_higherDirectImage_twoOutOfThree f T hT)
    hgeneric F hF p

end AlgebraicGeometry.ProperCoherenceWitness
