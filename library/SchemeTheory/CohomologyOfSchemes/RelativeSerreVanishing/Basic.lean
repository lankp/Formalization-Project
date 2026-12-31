/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSerreVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import SchemeTheory.CohomologyOfSchemes.LerayAffineBase.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.RelativeAmpleTwistVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.Divisors.ReflexiveExtensionGate.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.PropertiesOfSchemes.AmpleCohomologicalCriterion.Twist
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion

/-!
# Serre vanishing for coherent modules from the powers of an ample module

Let `T` be proper over an affine locally Noetherian scheme `W` and `M` an ample invertible
`𝒪_T`-module. If the higher cohomology of `M^{⊗ m}` vanishes for large `m`, then so does that of
`G ⊗ M^{⊗ m}` for every coherent `G`: a finite sum of powers `M^{⊗ -d}` maps onto `G`, and the
degree descends.  Moreover `T` is closed in a projective space over `W` with `𝒪(1)|_T` a power of
`M`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeSerreVanishing.twistFunctor`: the functor `- ⊗ M^{⊗ d}`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeSerreVanishing.exists_isZero_hgroup_of_isQuasicoherent`: the
  cohomology of quasi-coherent modules on `T` vanishes in large degrees.
* `DCAG.AlgebraicGeometry.RelativeSerreVanishing.exists_isZero_hgroup_tensorPowTwist`: the vanishing
  for `G`.
* `exists_isClosedImmersion_projectiveSpaceOver_of_isAmple`:
  the closed immersion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01Q3, 01VS, 01XJ, 01XZ, 01YS, 0B5T
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Ample DCAG.RelativeVeryAmple DCAG.AmpleProjectiveImmersion
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)

universe u

namespace DCAG.AlgebraicGeometry.RelativeSerreVanishing

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Coherence -/

/-- The powers of an invertible module on a locally Noetherian scheme are coherent. -/
theorem isCoherent_tensorPowModule {X : Scheme.{u}} [IsLocallyNoetherian X] (L : X.Modules)
    [IsInvertibleModule X L] (n : ℤ) : (tensorPowModule X L n).IsCoherent := by
  have h : DCAG.SheafOfModules.IsInvertible X.presheaf
      (isSheaf_structureRingPresheaf X) (tensorPowModule X L n) :=
    isInvertibleModule_tensorPowModule X L n
  exact @DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
    (tensorPowModule X L n) h

/-! ### The twist functor -/

/-- The functor `- ⊗ L^{⊗ d}` on modules, for an invertible module `L`. -/
def twistFunctor {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L] (d : ℤ) :
    SheafOfModules.{u} X.ringCatSheaf ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj
    (tensorPowModule X L d)

/-- The functor `- ⊗ L^{⊗ d}` preserves zero morphisms. -/
instance preservesZeroMorphisms_twistFunctor {X : Scheme.{u}} (L : X.Modules)
    [IsInvertibleModule X L] (d : ℤ) : (twistFunctor L d).PreservesZeroMorphisms :=
  DCAG.AmpleCohomologicalCriterion.preservesZeroMorphisms_tensorRight X _

/-- The functor `- ⊗ L^{⊗ d}` is additive. -/
instance additive_twistFunctor {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]
    (d : ℤ) : (twistFunctor L d).Additive :=
  DCAG.AmpleCohomologicalCriterion.additive_tensorRight X _

/-- The cohomology `Hⁿ(U, -)` of modules on a scheme is additive. -/
instance additive_hfunctor_scheme {X : Scheme.{u}} (U : X.Opens) (n : ℕ) :
    (Hfunctor X.ringCatSheaf U n).Additive :=
  (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
      (secF X.ringCatSheaf U)).additive n

/-- A finite direct sum of coherent modules is coherent. -/
theorem isCoherent_bicone {X : Scheme.{u}} [IsLocallyNoetherian X] {ι : Type} [Finite ι]
    {f : ι → X.Modules} {b : Bicone f} (hb : b.IsBilimit) (hf : ∀ i, (f i).IsCoherent) :
    b.pt.IsCoherent := by
  have : HasBiproduct f := HasBiproduct.mk ⟨b, hb⟩
  have hsig : SheafOfModules.IsCoherent (∐ f) :=
    DCAG.SheafOfModules.isCoherent_sigma f hf
  exact (DCAG.SheafOfModules.coherentModules X.ringCatSheaf).prop_of_iso
    ((biproduct.isoCoproduct f).symm.trans (biproduct.uniqueUpToIso f hb).symm) hsig

/-- The kernel in a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₂` and `X₃` coherent is
coherent. -/
theorem isCoherent_X₁ {X : Scheme.{u}} [IsLocallyNoetherian X] {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) : S.X₁.IsCoherent := by
  have e : S.X₁ ≅ kernel S.g := IsLimit.conePointUniqueUpToIso hS.fIsKernel (limit.isLimit _)
  have hk : (kernel S.g).IsCoherent := by
    have := h₂
    have := h₃
    exact AlgebraicGeometry.isCoherent_kernel S.g
  exact ReflexiveExtensionGate.isCoherent_of_iso e.symm hk

/-! ### Vanishing in large degrees -/

/-- Let `g : T ⟶ W` be proper over an affine base.  Then there is an `e` with `Hᵖ(T, F) = 0` for all
`p > e` and all quasi-coherent `F`. -/
theorem exists_isZero_hgroup_of_isQuasicoherent {T W : Scheme.{u}} (g : T ⟶ W) [IsAffine W]
    [IsProper g] : ∃ e : ℕ, ∀ p : ℕ, e < p → ∀ F : T.Modules, F.IsQuasicoherent →
      IsZero (Hgroup T.ringCatSheaf ⊤ p F) := by
  obtain ⟨N, hN⟩ :=
    DCAG.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerivedPlus_pushforward g
  exact ⟨N.toNat, fun p hp F hF ↦
    DCAG.AlgebraicGeometry.LerayAffineBase.isZero_hgroup_of_isZero_rightDerivedPlus g N.toNat F
      (fun q hq ↦ hN (q : ℤ) (by lia) F hF) p (by lia) (by lia)⟩

/-! ### The dévissage -/

/-- Let the higher cohomology of `M^{⊗ m}` vanish for large `m`.  Then every coherent `F` is the
quotient of a module by a coherent one, such that the sequence stays exact after every twist and the
higher cohomology of large twists of the middle term vanishes. -/
theorem step_of_twistAcyclicity {T : Scheme.{u}} [IsLocallyNoetherian T] (M : T.Modules)
    [IsInvertibleModule T M] (hM : IsAmple T M)
    (htw : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ p : ℕ, 0 < p →
      IsZero (Hgroup T.ringCatSheaf ⊤ p (tensorPowModule T M (m : ℤ))))
    (F : SheafOfModules.{u} T.ringCatSheaf) (hF : F.IsCoherent) :
    ∃ S : ShortComplex (SheafOfModules.{u} T.ringCatSheaf), S.X₃ = F ∧ S.X₁.IsCoherent ∧
      (∀ d : ℤ, (S.map (twistFunctor M d)).ShortExact) ∧
      ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → ∀ m : ℕ, 0 < m →
        IsZero (Hgroup T.ringCatSheaf ⊤ m ((twistFunctor M d).obj S.X₂)) := by
  classical
  obtain ⟨m₀, hm₀⟩ := htw
  have hqc : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨S, r, dj, b, hb, e, hse, hX₃, -, hdj⟩ :=
    DCAG.AmpleGlobalGeneration.isQuotientOfNegativeTwists_of_isEventuallyGloballyGenerated
      (DCAG.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple M hM)
      0 F hqc hF.isFiniteType
  have hptc : b.pt.IsCoherent :=
    isCoherent_bicone hb fun j ↦ isCoherent_tensorPowModule M (-dj j)
  have hX₂ : S.X₂.IsCoherent := ReflexiveExtensionGate.isCoherent_of_iso e.symm hptc
  have hX₃c : S.X₃.IsCoherent := hX₃ ▸ hF
  refine ⟨S, hX₃, isCoherent_X₁ hse hX₂ hX₃c, fun d ↦ ?_, ?_⟩
  · exact DCAG.AmpleCohomologicalCriterion.shortExact_map_tensorRight T _ hse
  refine ⟨(m₀ : ℤ) + (Finset.univ.sup fun j : Fin r ↦ (dj j).toNat : ℕ), fun d hd m hm ↦ ?_⟩
  refine IsZero.of_iso ?_ ((twistFunctor M d ⋙ Hfunctor T.ringCatSheaf ⊤ m).mapIso e)
  refine DCAG.HighTwistDevissage.isZero_obj_of_isBilimit
    (twistFunctor M d ⋙ Hfunctor T.ringCatSheaf ⊤ m) hb inferInstance fun j ↦ ?_
  have hsup : (dj j).toNat ≤ (Finset.univ.sup fun k : Fin r ↦ (dj k).toNat) :=
    Finset.le_sup (f := fun k : Fin r ↦ (dj k).toNat) (Finset.mem_univ j)
  have hdj0 : 0 ≤ dj j := hdj j
  have hnat : -dj j + d = ((d - dj j).toNat : ℤ) := by lia
  have key : IsZero (Hgroup T.ringCatSheaf ⊤ m (tensorPowModule T M (-dj j + d))) := by
    rw [hnat]
    exact hm₀ (d - dj j).toNat (by lia) m hm
  exact key.of_iso ((Hfunctor T.ringCatSheaf ⊤ m).mapIso (tensorPowModuleAddIso T M (-dj j) d))

/-- Let `T` be proper over an affine locally Noetherian scheme and `M` ample on `T`, such that the
higher cohomology of `M^{⊗ m}` vanishes for large `m`.  Then, for every coherent `G` and `p > 0`,
one has `Hᵖ(T, G ⊗ M^{⊗ n}) = 0` for large `n`. -/
theorem exists_isZero_hgroup_tensorPowTwist {T W : Scheme.{u}} (g : T ⟶ W) [IsAffine W]
    [IsLocallyNoetherian W] [IsProper g] (M : T.Modules) [IsInvertibleModule T M]
    (hM : IsAmple T M)
    (htw : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ p : ℕ, 0 < p →
      IsZero (Hgroup T.ringCatSheaf ⊤ p (tensorPowModule T M (m : ℤ))))
    (G : T.Modules) (hG : G.IsCoherent) (p : ℕ) (hp : 0 < p) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsZero (Hgroup T.ringCatSheaf ⊤ p (tensorModules T G (tensorPowModule T M (n : ℤ)))) := by
  have hTnoeth : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨e, he⟩ := exists_isZero_hgroup_of_isQuasicoherent g
  have hbound (p : ℕ) (hp : e < p) (F : SheafOfModules.{u} T.ringCatSheaf) (hF : F.IsCoherent)
      (d : ℤ) : IsZero (Hgroup T.ringCatSheaf ⊤ p ((twistFunctor M d).obj F)) :=
    he p hp _ (RelativeAmpleTwistVanishing.isQuasicoherent_tensorPowTwist F M d)
  obtain ⟨d₀, hd₀⟩ :=
    DCAG.HighTwistDevissage.exists_isZero_hgroup_twist_of_descending_devissage
      T.ringCatSheaf ⊤
      (fun d ↦ twistFunctor M d)
      (fun F ↦ F.IsCoherent) e
      hbound
      (step_of_twistAcyclicity M hM htw) p hp G hG
  exact ⟨d₀.toNat, fun n hn ↦ hd₀ (n : ℤ) (Int.toNat_le.mp hn)⟩

/-! ### A closed immersion in projective space -/

/-- Let `g : T ⟶ W` be proper and `M` ample on `T`.  For all large `d` there is a closed immersion
`i` of `T` in a projective space over `W` with `M^{⊗ d} ≅ i^* 𝒪(1)`. -/
theorem exists_isClosedImmersion_projectiveSpaceOver_of_isAmple {T W : Scheme.{u}} (g : T ⟶ W)
    [IsProper g] (M : T.Modules) [IsInvertibleModule T M] (hM : IsAmple T M) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (n : ℕ) (i : T ⟶ projectiveSpaceOver n W), IsClosedImmersion i ∧
        i ≫ (projectiveSpaceOver n W ↘ W) = g ∧
        Nonempty (tensorPowModule T M (d : ℤ) ≅
          (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n W)) := by
  obtain ⟨d₀, hd₀, h⟩ :=
    DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple g M hM
  refine ⟨d₀, hd₀, fun d hd ↦ ?_⟩
  obtain ⟨n, i, hi, hcomm, hiso⟩ := h d hd
  have _hi : IsImmersion i := hi
  have _hp : IsProper (i ≫ (projectiveSpaceOver n W ↘ W)) := by
    rw [DCAG.HProjective.over_projectiveSpaceOver, hcomm]
    infer_instance
  have : IsProper i := IsProper.of_comp i (projectiveSpaceOver n W ↘ W)
  exact ⟨n, i, AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper i,
    (DCAG.HProjective.over_projectiveSpaceOver n W).symm ▸ hcomm, hiso⟩

end DCAG.AlgebraicGeometry.RelativeSerreVanishing
