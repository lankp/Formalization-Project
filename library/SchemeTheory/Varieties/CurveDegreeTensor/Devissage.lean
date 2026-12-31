/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveDegreeTensor/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.Varieties.ComponentDegreeReduction.Basic
public import SchemeTheory.Varieties.CurveDegreeTensor.Cohomological
public import SchemeTheory.Varieties.EulerChar.AdditivityUnconditional
public import SchemeTheory.Varieties.IrreducibleComponentSubscheme.Basic

/-!
# The degree of a tensor product on a proper scheme of dimension at most one

Let `ℰ` and `𝒱` be finite locally free modules of constant ranks `n` and `m` on a scheme `X` proper
of dimension at most one over a field. Then

`deg(ℰ ⊗ 𝒱) = m · deg(ℰ) + n · deg(𝒱)`.

More generally, every coherent `𝒪_X`-module `ℱ` satisfies the tensor Euler identity

`χ((ℰ ⊗ 𝒱) ⊗ ℱ) + nm · χ(ℱ) = m · χ(ℰ ⊗ ℱ) + n · χ(𝒱 ⊗ ℱ)`.

## Main results

* `AlgebraicGeometry.isCurve_of_topologicalKrullDim_eq_one`: a proper integral scheme of dimension
  one over a field is a curve.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper`: additivity of
  `χ(X, 𝒲 ⊗ -)` for `𝒲` finite locally free of constant rank.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCurve`: the tensor Euler
  identity on a proper curve.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_supp_le_zero`: the tensor
  Euler identity for a module with support of dimension at most zero on a proper scheme.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_pushforward`: the tensor
  Euler identity for the direct image of a coherent module on an integral closed subscheme.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent`: the tensor
  Euler identity for every coherent module.
* `AlgebraicGeometry.curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one`: the degree of a
  tensor product.

## References

* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-- The tensor product of two sheaves of modules on the scheme `X`. -/
local macro:70 E:term:70 " ⊗ₘ[" X:term "] " F:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨(AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.presheaf,
      (AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.IsSheaf⟩).obj $E).obj $F)

namespace AlgebraicGeometry

/-! ### Integral curves, and additivity of `χ(X, 𝒲 ⊗ −)` -/

/-- A proper integral scheme of dimension one over a field is a curve over that field. -/
theorem isCurve_of_topologicalKrullDim_eq_one (k : Type u) [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsProper g] (h : topologicalKrullDim Z = 1) : IsCurve k g :=
  (isCurve_iff k g).2
    ⟨{ toIsIntegral := ‹_›
       toIsSeparated := inferInstance
       toLocallyOfFiniteType := inferInstance
       toQuasiCompact := inferInstance }, h⟩

/-- Let `𝒲` be a finite locally free module of constant rank on a proper scheme `X` over a field,
and let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of coherent modules. Then `χ(X, 𝒲 ⊗ ℱ₂) =
χ(X, 𝒲 ⊗ ℱ₁) + χ(X, 𝒲 ⊗ ℱ₃)`. -/
theorem eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (W : X.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} W r]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : SheafOfModules.IsCoherent S.X₁) (h₂ : SheafOfModules.IsCoherent S.X₂)
    (h₃ : SheafOfModules.IsCoherent S.X₃)
    (c₁ : SheafOfModules.IsCoherent (W ⊗ₘ[X] S.X₁))
    (c₂ : SheafOfModules.IsCoherent (W ⊗ₘ[X] S.X₂))
    (c₃ : SheafOfModules.IsCoherent (W ⊗ₘ[X] S.X₃)) :
    @eulerCharacteristic k _ X f _ (W ⊗ₘ[X] S.X₂) c₂ =
      @eulerCharacteristic k _ X f _ (W ⊗ₘ[X] S.X₁) c₁ +
        @eulerCharacteristic k _ X f _ (W ⊗ₘ[X] S.X₃) c₃ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hW : SheafOfModules.IsCoherent W := isCoherent_of_isFiniteLocallyFreeOfRank W r
  have hfl :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      (R := X.ringCatSheaf) W r
  have hflat : SheafOfModules.IsFlat
      (C := TopologicalSpace.Opens X.toTopCat)
      (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) W :=
    @Scheme.Modules.isFlat_of_isFiniteLocallyFree X W hfl
  obtain ⟨hz, hse⟩ :=
    DCAG.SheafOfModules.sheafTensorRight_shortExact_of_flat_factor S W hS hflat
  have hχ := @eulerCharacteristic_add_of_shortExact k _ X f _ _ hse
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace S.X₁ W h₁ hW)
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace S.X₂ W h₂ hW)
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace S.X₃ W h₃ hW)
  exact (eulerCharacteristic_tensorSheaf_comm k f S.X₂ W).symm.trans <| hχ.trans <|
    congrArg₂ (· + ·) (eulerCharacteristic_tensorSheaf_comm k f S.X₁ W)
      (eulerCharacteristic_tensorSheaf_comm k f S.X₃ W)

/-! ### The tensor Euler identity in dimension one and in dimension zero -/

/-- On a proper curve over a field, `χ(ℰ ⊗ 𝒢) = r · deg(ℰ) + n · χ(𝒢)` for `ℰ` finite locally free
of constant rank `n` and `𝒢` coherent of rank `r` at the generic point. -/
private theorem eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (E G : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    (hG : SheafOfModules.IsCoherent G) (hEG : SheafOfModules.IsCoherent (E ⊗ₘ[X] G)) :
    @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] G) hEG =
      (Scheme.Modules.fiberRank G (genericPoint X) : ℤ) * curveDegree k f hdim E n +
        (n : ℤ) * eulerCharacteristic k f G :=
  (exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add
    k f E n
    G).choose_spec

/-- The tensor Euler identity on a proper curve over a field. For `ℰ` and `𝒱` finite locally free of
constant ranks `n` and `m` and `𝒢` coherent, `χ((ℰ ⊗ 𝒱) ⊗ 𝒢) + nm · χ(𝒢) = m · χ(ℰ ⊗ 𝒢) + n · χ(𝒱 ⊗
𝒢)`. -/
theorem eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCurve (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsCurve k f] [IsProper f] (E V G : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m]
    (hG : SheafOfModules.IsCoherent G)
    (hEG : SheafOfModules.IsCoherent (E ⊗ₘ[X] G))
    (hVG : SheafOfModules.IsCoherent (V ⊗ₘ[X] G))
    (hEVG : SheafOfModules.IsCoherent ((E ⊗ₘ[X] V) ⊗ₘ[X] G)) :
    @eulerCharacteristic k _ X f _ ((E ⊗ₘ[X] V) ⊗ₘ[X] G) hEVG +
        ((n * m : ℕ) : ℤ) * @eulerCharacteristic k _ X f _ G hG =
      (m : ℤ) * @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] G) hEG +
        (n : ℤ) * @eulerCharacteristic k _ X f _ (V ⊗ₘ[X] G) hVG := by
  have hdim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  have hEV : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (E ⊗ₘ[X] V) (n * m) :=
    SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m
  rw [@eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add k _ X f _ _ hdim
      (E ⊗ₘ[X] V) G (n * m) hEV hG hEVG,
    eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add k f hdim E G n hG hEG,
    eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add k f hdim V G m hG hVG,
    curveDegree_tensorSheaf_eq_add k f hdim E V n m]
  push_cast
  ring

/-- The tensor Euler identity for a coherent module `𝒢` with support of dimension at most zero on a
proper scheme over a field. For `ℰ` and `𝒱` finite locally free of constant ranks `n` and `m`, `χ((ℰ
⊗ 𝒱) ⊗ 𝒢) + nm · χ(𝒢) = m · χ(ℰ ⊗ 𝒢) + n · χ(𝒱 ⊗ 𝒢)`. -/
theorem eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_supp_le_zero (k : Type u)
    [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (E V G : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m]
    (hG : SheafOfModules.IsCoherent G)
    (hsupp : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0)
    (hEG : SheafOfModules.IsCoherent (E ⊗ₘ[X] G))
    (hVG : SheafOfModules.IsCoherent (V ⊗ₘ[X] G))
    (hEVG : SheafOfModules.IsCoherent ((E ⊗ₘ[X] V) ⊗ₘ[X] G)) :
    @eulerCharacteristic k _ X f _ ((E ⊗ₘ[X] V) ⊗ₘ[X] G) hEVG +
        ((n * m : ℕ) : ℤ) * @eulerCharacteristic k _ X f _ G hG =
      (m : ℤ) * @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] G) hEG +
        (n : ℤ) * @eulerCharacteristic k _ X f _ (V ⊗ₘ[X] G) hVG := by
  have h (W : X.Modules) (r : ℕ) (hW : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} W r)
      (hWG : SheafOfModules.IsCoherent (W ⊗ₘ[X] G)) :
      @eulerCharacteristic k _ X f _ (W ⊗ₘ[X] G) hWG =
        (r : ℤ) * @eulerCharacteristic k _ X f _ G hG :=
    (exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank
      k f W G r hsupp).choose_spec
  rw [h _ _ (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m) hEVG,
    h E n ‹_› hEG, h V m ‹_› hVG]
  push_cast
  ring

/-! ### The tensor Euler identity for coherent modules -/

/-- Finite locally free modules `ℰ`, `𝒱` on a locally Noetherian scheme, and `ℰ ⊗ 𝒱`, are
coherent. -/
private theorem isCoherent_and_isCoherent_and_isCoherent_tensorSheaf (X : Scheme.{u})
    [IsLocallyNoetherian X] (E V : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m] :
    SheafOfModules.IsCoherent E ∧ SheafOfModules.IsCoherent V ∧
      SheafOfModules.IsCoherent (E ⊗ₘ[X] V) :=
  ⟨isCoherent_of_isFiniteLocallyFreeOfRank E n, isCoherent_of_isFiniteLocallyFreeOfRank V m,
    @isCoherent_of_isFiniteLocallyFreeOfRank X _ _ (n * m)
      (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m)⟩

/-- The tensor Euler identity on a scheme proper over a field, integral and of dimension at most
one. -/
private theorem eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isIntegral (k : Type u)
    [Field k] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [IsProper g] [IsIntegral Z]
    (hdim : topologicalKrullDim Z ≤ 1) (E V G : Z.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m]
    (hG : SheafOfModules.IsCoherent G)
    (hEG : SheafOfModules.IsCoherent (E ⊗ₘ[Z] G))
    (hVG : SheafOfModules.IsCoherent (V ⊗ₘ[Z] G))
    (hEVG : SheafOfModules.IsCoherent ((E ⊗ₘ[Z] V) ⊗ₘ[Z] G)) :
    @eulerCharacteristic k _ Z g _ ((E ⊗ₘ[Z] V) ⊗ₘ[Z] G) hEVG +
        ((n * m : ℕ) : ℤ) * @eulerCharacteristic k _ Z g _ G hG =
      (m : ℤ) * @eulerCharacteristic k _ Z g _ (E ⊗ₘ[Z] G) hEG +
        (n : ℤ) * @eulerCharacteristic k _ Z g _ (V ⊗ₘ[Z] G) hVG := by
  by_cases hc : topologicalKrullDim Z = 1
  · have := isCurve_of_topologicalKrullDim_eq_one k g hc
    exact eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCurve k g E V G n m hG hEG hVG hEVG
  · have h0 : topologicalKrullDim Z ≤ 0 :=
      DCAG.ComponentIntersection.le_zero_of_lt_one (lt_of_le_of_ne hdim hc)
    exact eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_supp_le_zero k g E V
      G n m hG
      (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans h0) hEG hVG hEVG

/-- The projection formula for Euler characteristics: `χ(X, ℰ ⊗ i_* 𝒢) = χ(Z, i^* ℰ ⊗ 𝒢)` for a
closed immersion `i : Z ⟶ X` and coherent `ℰ` and `𝒢`. -/
private theorem eulerCharacteristic_tensorSheaf_pushforward (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsLocallyNoetherian X] (i : Z ⟶ X)
    [IsClosedImmersion i] (E : X.Modules) (G : Z.Modules)
    (hG : SheafOfModules.IsCoherent G) (hE : SheafOfModules.IsCoherent E)
    (hF : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G))
    (hEp : SheafOfModules.IsCoherent ((Scheme.Modules.pullback i).obj E))
    (hEF : SheafOfModules.IsCoherent (E ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)))
    (hEG : SheafOfModules.IsCoherent (((Scheme.Modules.pullback i).obj E) ⊗ₘ[Z] G)) :
    @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)) hEF =
      @eulerCharacteristic k _ Z (i ≫ f) _ (((Scheme.Modules.pullback i).obj E) ⊗ₘ[Z] G) hEG :=
  (eulerCharacteristic_tensorSheaf_comm k f E ((Scheme.Modules.pushforward i).obj G)).trans
    ((eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion k i f G E hG hE hF
        hEp).trans
      (eulerCharacteristic_tensorSheaf_comm k (i ≫ f) G ((Scheme.Modules.pullback i).obj E)))

/-- The tensor Euler identity for a direct image. Let `X` be a proper scheme of dimension at most
one over a field, let `i : Z ⟶ X` be a closed immersion with `Z` integral, let `𝒢` be a coherent
`𝒪_Z`-module and put `ℱ = i_*𝒢`. For `ℰ` and `𝒱` finite locally free on `X` of constant ranks `n`
and `m`, `χ((ℰ ⊗ 𝒱) ⊗ ℱ) + nm · χ(ℱ) = m · χ(ℰ ⊗ ℱ) + n · χ(𝒱 ⊗ ℱ)`. -/
theorem eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_pushforward (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdimX : topologicalKrullDim X ≤ 1) (E V : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m]
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (G : Z.Modules) (hG : SheafOfModules.IsCoherent G)
    (hF : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G))
    (hEF : SheafOfModules.IsCoherent (E ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)))
    (hVF : SheafOfModules.IsCoherent (V ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)))
    (hEVF : SheafOfModules.IsCoherent
      ((E ⊗ₘ[X] V) ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G))) :
    @eulerCharacteristic k _ X f _
          ((E ⊗ₘ[X] V) ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)) hEVF +
        ((n * m : ℕ) : ℤ) * @eulerCharacteristic k _ X f _
          ((Scheme.Modules.pushforward i).obj G) hF =
      (m : ℤ) * @eulerCharacteristic k _ X f _
          (E ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)) hEF +
        (n : ℤ) * @eulerCharacteristic k _ X f _
          (V ⊗ₘ[X] ((Scheme.Modules.pushforward i).obj G)) hVF := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Z := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian i
  have hdimZ : topologicalKrullDim Z ≤ 1 :=
    i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdimX
  have := isFiniteLocallyFreeOfRank_pullback i E n
  have := isFiniteLocallyFreeOfRank_pullback i V m
  let e := DCAG.ExternalTensorPullback.schemePullbackTensorIso i E V
  obtain ⟨hEp, hVp, hEVp⟩ := isCoherent_and_isCoherent_and_isCoherent_tensorSheaf Z
    ((Scheme.Modules.pullback i).obj E) ((Scheme.Modules.pullback i).obj V) n m
  obtain ⟨hE, hV, hEV⟩ := isCoherent_and_isCoherent_and_isCoherent_tensorSheaf X E V n m
  have hEVp' : SheafOfModules.IsCoherent ((Scheme.Modules.pullback i).obj (E ⊗ₘ[X] V)) :=
    @isCoherent_of_isFiniteLocallyFreeOfRank Z _ _ (n * m)
      (@isFiniteLocallyFreeOfRank_pullback Z X i _ (n * m)
        (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m))
  have hc {F : Z.Modules} (h : SheafOfModules.IsCoherent F) :
      SheafOfModules.IsCoherent (F ⊗ₘ[Z] G) :=
    @SheafOfModules.tensorSheaf_isCoherent Z.toRingedSpace F G h hG
  rw [eulerCharacteristic_tensorSheaf_pushforward k f i E G hG hE hF hEp hEF (hc hEp),
    eulerCharacteristic_tensorSheaf_pushforward k f i V G hG hV hF hVp hVF (hc hVp),
    eulerCharacteristic_tensorSheaf_pushforward k f i _ G hG hEV hF hEVp' hEVF (hc hEVp'),
    eulerCharacteristic_pushforward_of_isClosedImmersion k i f G hG hF,
    @eulerCharacteristic_eq_of_iso k _ Z (i ≫ f) _ _ _ (hc hEVp') (hc hEVp)
      (DCAG.ExternalTensorPullback.tensorSheafMapIso e (Iso.refl G))]
  exact eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isIntegral k (i ≫ f) hdimZ _ _ G n m
    hG _ _ _

/-- The tensor Euler identity at the module `F`, whenever the modules in it are coherent. -/
private def TensorEulerIdentity (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (E V : X.Modules) (n m : ℕ) (F : X.Modules) : Prop :=
  ∀ (hF : SheafOfModules.IsCoherent F) (hEF : SheafOfModules.IsCoherent (E ⊗ₘ[X] F))
    (hVF : SheafOfModules.IsCoherent (V ⊗ₘ[X] F))
    (hEVF : SheafOfModules.IsCoherent ((E ⊗ₘ[X] V) ⊗ₘ[X] F)),
    @eulerCharacteristic k _ X f _ ((E ⊗ₘ[X] V) ⊗ₘ[X] F) hEVF +
        ((n * m : ℕ) : ℤ) * @eulerCharacteristic k _ X f _ F hF =
      (m : ℤ) * @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] F) hEF +
        (n : ℤ) * @eulerCharacteristic k _ X f _ (V ⊗ₘ[X] F) hVF

private theorem tensorEulerIdentity_of_isZero (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (E V : X.Modules) (n m : ℕ) {F : X.Modules}
    (hz : IsZero F) : TensorEulerIdentity k f E V n m F := by
  intro hF hEF hVF hEVF
  have hzero (W : X.Modules) (hW : SheafOfModules.IsCoherent (W ⊗ₘ[X] F)) :
      @eulerCharacteristic k _ X f _ (W ⊗ₘ[X] F) hW = 0 := by
    refine eulerCharacteristic_eq_zero_of_isZero k f _ hW (IsZero.of_iso ?_
      (DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap X.toRingedSpace W F))
    have := DCAG.SheafOfModules.TensorLocalProperties.preservesZeroMorphisms_tensorSheafLeft
      (Opens.grothendieckTopology ↥X) X.sheaf W
    exact (DCAG.SheafOfModules.TensorLocalProperties.tensorSheafLeft
      (Opens.grothendieckTopology ↥X) X.sheaf W).map_isZero hz
  rw [hzero _ hEF, hzero _ hVF, hzero _ hEVF, eulerCharacteristic_eq_zero_of_isZero k f _ hF hz]
  ring

private theorem tensorEulerIdentity_of_shortExact (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (E V : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : SheafOfModules.IsCoherent S.X₁) (h₃ : SheafOfModules.IsCoherent S.X₃)
    (H₁ : TensorEulerIdentity k f E V n m S.X₁) (H₃ : TensorEulerIdentity k f E V n m S.X₃) :
    TensorEulerIdentity k f E V n m S.X₂ := by
  intro h₂ hE₂ hV₂ hEV₂
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨hE, hV, hEV⟩ := isCoherent_and_isCoherent_and_isCoherent_tensorSheaf X E V n m
  have hc {W F : X.Modules} (hW : SheafOfModules.IsCoherent W) (hF : SheafOfModules.IsCoherent F) :
      SheafOfModules.IsCoherent (W ⊗ₘ[X] F) :=
    @SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace W F hW hF
  have e₁ := H₁ h₁ (hc hE h₁) (hc hV h₁) (hc hEV h₁)
  have e₃ := H₃ h₃ (hc hE h₃) (hc hV h₃) (hc hEV h₃)
  rw [@eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper k _ X f _ (E ⊗ₘ[X] V) (n * m)
      (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m) S hS h₁ h₂ h₃
      (hc hEV h₁) hEV₂ (hc hEV h₃),
    eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper k f E n S hS h₁ h₂ h₃
      (hc hE h₁) hE₂ (hc hE h₃),
    eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper k f V m S hS h₁ h₂ h₃
      (hc hV h₁) hV₂ (hc hV h₃),
    eulerCharacteristic_add_of_shortExact k f hS]
  linarith [e₁, e₃]

/-- The tensor Euler identity for a coherent module `ℱ` on a proper scheme of dimension at most one
over a field. For `ℰ` and `𝒱` finite locally free of constant ranks `n` and `m`, `χ((ℰ ⊗ 𝒱) ⊗ ℱ) +
nm · χ(ℱ) = m · χ(ℰ ⊗ ℱ) + n · χ(𝒱 ⊗ ℱ)`. -/
theorem eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdimX : topologicalKrullDim X ≤ 1) (E V : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m]
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F)
    (hEF : SheafOfModules.IsCoherent (E ⊗ₘ[X] F))
    (hVF : SheafOfModules.IsCoherent (V ⊗ₘ[X] F))
    (hEVF : SheafOfModules.IsCoherent ((E ⊗ₘ[X] V) ⊗ₘ[X] F)) :
    @eulerCharacteristic k _ X f _ ((E ⊗ₘ[X] V) ⊗ₘ[X] F) hEVF +
        ((n * m : ℕ) : ℤ) * @eulerCharacteristic k _ X f _ F hF =
      (m : ℤ) * @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] F) hEF +
        (n : ℤ) * @eulerCharacteristic k _ X f _ (V ⊗ₘ[X] F) hVF := by
  have : IsNoetherian X :=
    DCAG.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field k f
  refine DCAG.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent X
    (TensorEulerIdentity k f E V n m)
    (tensorEulerIdentity_of_isZero k f E V n m (IsTerminal.isZero terminalIsTerminal))
    (fun S hS h₁ _ h₃ ↦ tensorEulerIdentity_of_shortExact k f E V n m S hS h₁ h₃)
    (fun {Z} i _ _ I hI ↦ ?_) F hF hF hEF hVF hEVF
  have : IsLocallyNoetherian Z := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian i
  have hmono : Mono I.ι := SheafOfModules.Submodule.instMonoι I
  exact eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_pushforward k f hdimX E V n m i
    I.toSheafOfModules (@DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono Z _
      (SheafOfModules.unit Z.ringCatSheaf) I.toSheafOfModules
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z) hI I.ι hmono)

/-! ### The degree of a tensor product of finite locally free modules -/

/-- **[Stacks, Tag 0AYX]** Let `ℰ` and `𝒱` be finite locally free modules of constant ranks `n` and
`m` on a scheme proper of dimension at most one over a field. Then `deg(ℰ ⊗ 𝒱) = m · deg(ℰ) + n ·
deg(𝒱)`. -/
@[stacks 0AYX]
theorem curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (E V : X.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V m] :
    @curveDegree k _ X f _ hdim
        (E ⊗ₘ[X] V) (n * m)
        (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m) =
      (m : ℤ) * curveDegree k f hdim E n + (n : ℤ) * curveDegree k f hdim V m := by
  let hEV : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (E ⊗ₘ[X] V) (n * m) :=
    SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X E V n m
  have hXLN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hO : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  obtain ⟨hEc, hVc, hEVc⟩ := isCoherent_and_isCoherent_and_isCoherent_tensorSheaf X E V n m
  have key := eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent k f hdim E V n m
    (SheafOfModules.unit X.ringCatSheaf) hO
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace E _ hEc hO)
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace V _ hVc hO)
    (@SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace _ _ hEVc hO)
  rw [@eulerCharacteristic_tensor_unit k _ X f _ E hEc hO,
    @eulerCharacteristic_tensor_unit k _ X f _ V hVc hO,
    @eulerCharacteristic_tensor_unit k _ X f _ _ hEVc hO] at key
  rw [@curveDegree_eq_eulerCharacteristic_sub k _ X f _ hdim _ (n * m) hEV hEVc hO,
    @curveDegree_eq_eulerCharacteristic_sub k _ X f _ hdim E n ‹_› hEc hO,
    @curveDegree_eq_eulerCharacteristic_sub k _ X f _ hdim V m ‹_› hVc hO]
  push_cast at key ⊢
  linarith [key]

end AlgebraicGeometry
