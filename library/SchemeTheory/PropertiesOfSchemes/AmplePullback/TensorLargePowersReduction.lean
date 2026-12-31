/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Ampleness of a relatively ample module twisted by large powers

Let `f : X ⟶ S` be a morphism of schemes, and let `L` and `M` be invertible modules on `X` and `S`.

## Main definitions

* `DCAG.AmplePullbackPart1.tensorPullbackPowModule`: the module `L ⊗ f^* (M ^⊗ a)`.
* `DCAG.AmplePullbackPart1.tensorPullbackPowIso`:
  `(L ⊗ f^* (M ^⊗ a)) ^⊗ k ≅ L ^⊗ k ⊗ (f^* M) ^⊗ (a k)`.
* `DCAG.AmplePullbackPart1.EventualAffineDatum`: every point has an affine open neighbourhood that,
  for every large `a`, is the nonvanishing open of a section of some `L ^⊗ k ⊗ (f^* M) ^⊗ (a k)`.

## Main results

* `DCAG.AmplePullbackPart1.exists_threshold_isAmple`: if `X` is quasi-compact and this holds, then
  `L ⊗ f^* (M ^⊗ a)` is ample for every large `a`.
* `DCAG.AmplePullbackPart1.exists_isAmple_preimage_of_isRelativelyAmple`: if `M` is ample and `L` is
  ample relative to `f`, then every point of `X` lies in some `X_{f^* t} = f⁻¹(S_t)` with `S_t`
  affine, on which `L` is ample.
* `DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple`: a scheme with an ample module is
  quasi-separated.

## References

* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory
open DCAG.NonvanishingOpen (nonvanishingOpen coe_nonvanishingOpen)

universe u

namespace DCAG.AmplePullbackPart1

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

section Transport

variable {X : Scheme.{u}}

/-- Isomorphic invertible modules have the same affine nonvanishing opens through a point. -/
theorem exists_affine_nonvanishingOpen_congr {A B : X.Modules} [IsInvertibleModule X A]
    [IsInvertibleModule X B] (e : A ≅ B) (x : X) :
    (∃ s : Γ(A, ⊤), IsAffineOpen (nonvanishingOpen X A s) ∧ x ∈ nonvanishingOpen X A s) ↔
      ∃ s : Γ(B, ⊤), IsAffineOpen (nonvanishingOpen X B s) ∧ x ∈ nonvanishingOpen X B s := by
  have dir : ∀ (A B : X.Modules) (_ : IsInvertibleModule X A) (_ : IsInvertibleModule X B)
      (g : A ≅ B), (∃ s : Γ(A, ⊤), IsAffineOpen (nonvanishingOpen X A s) ∧
          x ∈ nonvanishingOpen X A s) →
        ∃ s : Γ(B, ⊤), IsAffineOpen (nonvanishingOpen X B s) ∧ x ∈ nonvanishingOpen X B s := by
    rintro A B _ _ g ⟨s, haff, hx⟩
    have key : nonvanishingOpen X B (ConcreteCategory.hom (Scheme.Modules.Hom.app g.hom ⊤) s) =
        nonvanishingOpen X A s := Opens.ext (nonvanishingLocus_congr g s)
    exact ⟨_, by rwa [key], by rwa [key]⟩
  exact ⟨dir A B ‹_› ‹_› e, dir B A ‹_› ‹_› e.symm⟩

end Transport

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) (M : S.Modules)
  [IsInvertibleModule X L] [IsInvertibleModule S M]

/-- The module `L ⊗ f^* (M ^⊗ a)`. It is an abbreviation, so that instance search sees that it is
invertible. -/
abbrev tensorPullbackPowModule (a : ℕ) : X.Modules :=
  DCAG.RelativeVeryAmple.tensorModules X L
    (DCAG.AmpleLocallyClosed.pullbackModule f (tensorPowModule S M (a : ℤ)))

/-- The module `L ^⊗ k ⊗ (f^* M) ^⊗ (a k)`. It is an abbreviation, so that instance search sees that
it is invertible. -/
abbrev tensorPullbackSplitModule (a k : ℕ) : X.Modules :=
  DCAG.RelativeVeryAmple.tensorModules X (tensorPowModule X L (k : ℤ))
    (tensorPowModule X (DCAG.AmpleLocallyClosed.pullbackModule f M) ((a : ℤ) * (k : ℤ)))

/-- The isomorphism `(L ⊗ f^* (M ^⊗ a)) ^⊗ k ≅ L ^⊗ k ⊗ (f^* M) ^⊗ (a k)`. -/
def tensorPullbackPowIso (a k : ℕ) :
    tensorPowModule X (tensorPullbackPowModule f L M a) (k : ℤ) ≅
      tensorPullbackSplitModule f L M a k :=
  letI : IsInvertibleModule X
      (tensorPowModule X (DCAG.AmpleLocallyClosed.pullbackModule f M) (a : ℤ)) :=
    isInvertibleModule_tensorPowModule X
      (DCAG.AmpleLocallyClosed.pullbackModule f M) (a : ℤ)
  tensorPowModuleTensorIso X L
      (DCAG.AmpleLocallyClosed.pullbackModule f (tensorPowModule S M (a : ℤ))) k ≪≫
    DCAG.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl (tensorPowModule X L (k : ℤ)))
      (DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso X _ _
          (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso f M a) k ≪≫
        DCAG.RelativeVeryAmple.tensorPowModulePowIso X
          (DCAG.AmpleLocallyClosed.pullbackModule f M) (a : ℤ) k)

/-- The module `L ⊗ f^* (M ^⊗ a)` is ample if and only if `X` is quasi-compact and every point lies
in an affine nonvanishing open of a section of `L ^⊗ k ⊗ (f^* M) ^⊗ (a k)` for some `k ≥ 1`. -/
theorem isAmple_tensorPullbackPowModule_iff (a : ℕ) :
    IsAmple X (tensorPullbackPowModule f L M a) ↔ CompactSpace X ∧ ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧
      ∃ s : Γ(tensorPullbackSplitModule f L M a k, ⊤),
        IsAffineOpen (nonvanishingOpen X (tensorPullbackSplitModule f L M a k) s) ∧
          x ∈ nonvanishingOpen X (tensorPullbackSplitModule f L M a k) s := by
  rw [isAmple_iff_forall_affine_nonvanishingOpen]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ exists_congr fun k ↦
    and_congr_right fun _ ↦ exists_affine_nonvanishingOpen_congr (tensorPullbackPowIso f L M a k) x

/-- For every point `x` there are an exponent `e` and an affine open neighbourhood `V` of `x` such
that for every `a ≥ e` the open `V` is the nonvanishing open of a section of
`L ^⊗ k ⊗ (f^* M) ^⊗ (a k)` for some `k ≥ 1`. -/
def EventualAffineDatum : Prop :=
  ∀ x : X, ∃ (e : ℕ) (V : X.Opens), x ∈ V ∧ IsAffineOpen V ∧
    ∀ a : ℕ, e ≤ a → ∃ k : ℕ, 1 ≤ k ∧
      ∃ s : Γ(tensorPullbackSplitModule f L M a k, ⊤),
        nonvanishingOpen X (tensorPullbackSplitModule f L M a k) s = V

/-- If `X` is quasi-compact and `EventualAffineDatum f L M` holds, then `L ⊗ f^* (M ^⊗ a)` is ample
for every sufficiently large `a`. -/
theorem exists_threshold_isAmple (hX : CompactSpace X) (h : EventualAffineDatum f L M) :
    ∃ n : ℕ, ∀ a : ℕ, n ≤ a → IsAmple X (tensorPullbackPowModule f L M a) := by
  choose e V hmem haff hsec using h
  obtain ⟨T, hT⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x : X ↦ (V x : Set X)) (fun x ↦ (V x).isOpen) fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hmem y⟩
  refine ⟨T.sup e, fun a ha ↦ (isAmple_tensorPullbackPowModule_iff f L M a).mpr ⟨hX, fun y ↦ ?_⟩⟩
  obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
  obtain ⟨k, hk, s, hs⟩ := hsec x a ((Finset.le_sup hxT).trans ha)
  exact ⟨k, hk, s, by rw [hs]; exact haff x, by rw [hs]; exact hyx⟩

/-- A scheme with an ample invertible module is quasi-separated. -/
theorem quasiSeparatedSpace_of_isAmple {Y : Scheme.{u}} (N : Y.Modules) [IsInvertibleModule Y N]
    (hN : IsAmple Y N) : QuasiSeparatedSpace Y := by
  have hb : TopologicalSpace.IsTopologicalBasis
      (((↑) : Y.Opens → Set Y) '' affineNonvanishingOpens Y N) :=
    (isBasis_affineNonvanishingOpens_iff Y N).mpr
      (DCAG.SectionExtension.isBasisAffineNonvanishing_of_isAmple Y N hN)
  rw [Set.image_eq_range] at hb
  refine QuasiSeparatedSpace.of_isTopologicalBasis hb ?_
  rintro ⟨-, n, -, s, haffs, rfl⟩ ⟨-, m, -, t, -, rfl⟩
  have h := (DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen
    (tensorPowModule Y N (m : ℤ)) t haffs).isCompact
  rwa [Opens.coe_inf] at h

/-- If `M` is ample and `L` is ample relative to `f`, then `X` is quasi-compact. -/
theorem compactSpace_of_isAmple (hL : DCAG.RelativeAmple.IsRelativelyAmple f L)
    (hM : IsAmple S M) : CompactSpace X :=
  have : CompactSpace S := DCAG.Ample.IsAmple.compactSpace S M hM
  have : QuasiCompact f := hL.quasiCompact
  QuasiCompact.compactSpace_of_compactSpace f

/-- Let `M` be ample and `L` ample relative to `f`. For every point `x` of `X` there is a section
`t` of a positive power of `M` such that `S_t` is affine and contains `f x`, the nonvanishing open
of `f^* t` is `f⁻¹(S_t)`, and `L` is ample on `f⁻¹(S_t)`. -/
theorem exists_isAmple_preimage_of_isRelativelyAmple
    (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) (hM : IsAmple S M) (x : X) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ t : Γ(tensorPowModule S M (m : ℤ), ⊤),
      IsAffineOpen (powNonvanishingOpen S M m t) ∧
        f.base x ∈ powNonvanishingOpen S M m t ∧
        powNonvanishingOpen X (DCAG.AmpleLocallyClosed.pullbackModule f M) m
            (DCAG.NonvanishingPullback.pullbackPowSection f M m t) =
          f ⁻¹ᵁ powNonvanishingOpen S M m t ∧
        IsAmple (f ⁻¹ᵁ powNonvanishingOpen S M m t).toScheme
          ((modulePullback (f ⁻¹ᵁ powNonvanishingOpen S M m t).ι.toLRSHom.toShHom).obj L) := by
  obtain ⟨m, hm, t, haff, hfx⟩ := IsAmple.exists_affine_nonvanishingOpen S M hM (f.base x)
  exact ⟨m, hm, t, haff, hfx,
    DCAG.AmplePullback.powNonvanishingOpen_pullbackPowSection f M m t,
    hL.2 _ haff⟩

end DCAG.AmplePullbackPart1
