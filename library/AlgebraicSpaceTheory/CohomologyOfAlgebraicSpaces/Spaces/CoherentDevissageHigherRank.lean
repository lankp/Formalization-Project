/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDevissageHigherRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentIdealMeet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Dévissage of coherent modules with a witness on each integral closed subspace

Let `P` be a property of coherent modules on a Noetherian algebraic space `X` that satisfies two out
of three on short exact sequences and passes from a direct sum of copies of a module to the module.
If every reduced closed subspace `Z` with irreducible `|Z|` is the scheme-theoretic support of a
coherent module with `P`, then every coherent module has `P`.

## Main definitions

* `AlgebraicGeometry.Space.ClosedUnderDirectSumDescent`: `P` passes from a direct sum of `r ≥ 1`
  copies of a module to the module.
* `AlgebraicGeometry.Space.HasCoherentWitnessOnIntegralSubspaces`: every integral closed subspace is
  the scheme-theoretic support of a coherent module with `P`.

## Main results

* `AlgebraicGeometry.Space.property_idealPushforward_of_ne_bot`: the comparison of two sheaves of
  ideals through their intersection.
* `AlgebraicGeometry.Space.property_of_isCoherent_of_devissage`: the dévissage.

## Implementation notes

The dévissage has the hypothesis that `P` holds for zero modules. It follows from the others if `X`
is not empty; on the empty space the others hold for the property that is always false.

## References

* [Stacks Project, Tag 08AN](https://stacks.math.columbia.edu/tag/08AN)
* [Stacks Project, Tag 07UR](https://stacks.math.columbia.edu/tag/07UR)
* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
* [Stacks Project, Tag 07US](https://stacks.math.columbia.edu/tag/07US)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of the zero sheaf of ideals on a closed subspace is a zero module. -/
theorem isZero_modulePushforward_of_eq_bot (X : AlgebraicSpaces B S hS) {Z : Subfunctor X.1}
    (hZ : IsClosedSubspace B S hS Z)
    (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ)) (hI : I.1 = ⊥) :
    IsZero ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj
      I.1.toSheafOfModules) := by
  rw [hI]
  have := modulePushforward_additive B S hS (closedSubfunctorι B S hS hZ)
  exact Functor.map_isZero _ (SheafOfModules.Submodule.isZero_toSheafOfModules_bot _)

/-! ### The hypotheses of the dévissage -/

/-- A property with two out of three on short exact sequences of coherent modules is closed under
extensions of coherent modules. -/
theorem closedUnderCoherentExtensions_of_twoOutOfThreeCoherent (X : AlgebraicSpaces B S hS)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop) (h : TwoOutOfThreeCoherent B S hS X P) :
    ClosedUnderCoherentExtensions B S hS X P :=
  fun E hE h1 h2 h3 hP1 hP3 ↦ (h E hE h1 h2 h3).1 hP1 hP3

/-- If `P` holds for the direct sum of `r ≥ 1` copies of a module, then it holds for the module. -/
def ClosedUnderDirectSumDescent (X : AlgebraicSpaces B S hS)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop) : Prop :=
  ∀ (F : Modules.{u, u} B S hS X.1 X.2) (r : ℕ), 1 ≤ r → P (⨁ fun _ : Fin r ↦ F) → P F

/-- Every reduced closed subspace `Z` of `X` with irreducible `|Z|` is the scheme-theoretic support
of a coherent module with the property `P`. -/
def HasCoherentWitnessOnIntegralSubspaces (X : AlgebraicSpaces B S hS)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop) : Prop :=
  ∀ Z : Subfunctor X.1, IsClosedSubspace B S hS Z → IsReducedIrreducible B S hS Z →
    ∃ G : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 G ∧
      schemeTheoreticSupport B S hS X G = Z ∧ P G

/-! ### The support of the direct image of a sheaf of ideals -/

/-- A closed subspace of a locally Noetherian algebraic space is locally Noetherian. -/
theorem hasEtaleLocalProperty_isLocallyNoetherian_closedSubfunctor
    (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) :
    HasEtaleLocalProperty B S hS Z.toFunctor (fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
  isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hZ.1 X.2 Z.ι
    (isLocallyOfFiniteType_of_isClosedImmersion B S hS Z.ι hZ.2) hN

/-- Let `Z` be a reduced closed subspace of a locally Noetherian algebraic space with irreducible
`|Z|`. The support of the direct image of a nonzero quasi-coherent sheaf of ideals of `𝒪_Z` is the
image of `|Z|`. -/
theorem moduleSupportSet_idealPushforward_eq_image
    (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ)) (hI : I.1 ≠ ⊥) :
    moduleSupportSet B S hS X ((modulePushforward B S hS
        (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) =
      pointsMap B S hS Z.toFunctor (closedSubfunctorι B S hS hZ).hom '' Set.univ := by
  have hsupp : supportOfSheaf B S hS Z.toFunctor
      ((SheafOfModules.toSheaf _).obj I.1.toSheafOfModules) = Set.univ :=
    supportOfSheaf_quasicoherentIdeal_closedSubspace_eq_univ B S hS hZ hint
      (hasEtaleLocalProperty_isLocallyNoetherian_closedSubfunctor B S hS X hN hZ) I hI
  refine (supportOfSheaf_modulePushforward_eq_image_of_isClosedImmersion B S hS
    (closedSubfunctorι B S hS hZ) hZ.2 I.1.toSheafOfModules ?_).trans (congrArg _ hsupp)
  change IsClosed (supportOfSheaf B S hS Z.toFunctor
    ((SheafOfModules.toSheaf
      (structureRingSheaf B S hS (closedSubfunctorSpace B S hS hZ))).obj I.1.toSheafOfModules))
  rw [hsupp]
  exact isClosed_univ

/-- A quasi-coherent sheaf of ideals on a locally Noetherian algebraic space is coherent. -/
theorem isCoherent_quasicoherentIdeal (W : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS W.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (I : QuasicoherentIdeals B S hS W) :
    IsCoherent B S hS W.1 W.2 I.1.toSheafOfModules :=
  @isCoherent_of_mono_of_isQuasicoherentOnSite B S hS W.1 W.2 ⟨hN⟩ _ _ I.1.ι
    (SheafOfModules.Submodule.instMonoι I.1) I.2 (@isCoherent_structureSheaf B S hS W.1 W.2
        ⟨hN⟩)

/-- Over a chart on which `J` is the unit ideal, every section of `I` is a section of `I ⊓ J`. -/
theorem surjective_submoduleInfFst_app (W : AlgebraicSpaces B S hS)
    (I J : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule)
    (V : SmallEtale B S hS W.1) (hV : J.obj (op V) = ⊤)
    (s : I.toSheafOfModules.val.obj (op V)) :
    ∃ y : (I ⊓ J).toSheafOfModules.val.obj (op V),
      (DCAG.SheafOfModules.submoduleInfFst I J).val.app (op V) y = s := by
  refine ⟨⟨s.1, ?_⟩, ?_⟩
  · change (s.1 : _) ∈ I.obj (op V) ⊓ J.obj (op V)
    exact Submodule.mem_inf.2 ⟨s.2, by rw [hV]; exact Submodule.mem_top⟩
  · rfl

/-- Over a chart on which `I` is the unit ideal, every section of `J` is a section of `I ⊓ J`. -/
theorem surjective_submoduleInfSnd_app (W : AlgebraicSpaces B S hS)
    (I J : (SheafOfModules.unit (structureRingSheaf B S hS W)).Submodule)
    (V : SmallEtale B S hS W.1) (hV : I.obj (op V) = ⊤)
    (s : J.toSheafOfModules.val.obj (op V)) :
    ∃ y : (I ⊓ J).toSheafOfModules.val.obj (op V),
      (DCAG.SheafOfModules.submoduleInfSnd I J).val.app (op V) y = s := by
  refine ⟨⟨s.1, ?_⟩, ?_⟩
  · change (s.1 : _) ∈ I.obj (op V) ⊓ J.obj (op V)
    exact Submodule.mem_inf.2 ⟨by rw [hV]; exact Submodule.mem_top, s.2⟩
  · rfl

/-- The image in `|X|` of the zero locus of a nonzero sheaf of ideals on a reduced closed subspace
`Z` with irreducible `|Z|` is strictly smaller than the image of `|Z|`. -/
theorem image_idealZeroLocus_ssubset {X : AlgebraicSpaces B S hS}
    {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z)
    (hint : IsReducedIrreducible B S hS Z)
    (K : (SheafOfModules.unit (structureRingSheaf B S hS
      (closedSubfunctorSpace B S hS hZ))).Submodule) (hK : K ≠ ⊥) :
    pointsMap B S hS Z.toFunctor (closedSubfunctorι B S hS hZ).hom ''
        idealZeroLocus B S hS (closedSubfunctorSpace B S hS hZ) K ⊂
      pointsMap B S hS Z.toFunctor (closedSubfunctorι B S hS hZ).hom '' Set.univ := by
  obtain ⟨x, hx⟩ := idealUnitLocus_nonempty_of_ne_bot B S hS
    (closedSubfunctorSpace B S hS hZ) hint.1 K hK
  exact (pointsMap_hom_injective_of_isClosedImmersion B S hS (closedSubfunctorι B S hS hZ)
    hZ.2).image_strictMono (Set.ssubset_univ_iff.2 fun h ↦ h.symm.subset (Set.mem_univ x) hx)

/-- Let `φ : A ⟶ C` be a monomorphism of modules on `W` and `i : W ⟶ X` a morphism. The sequence
`0 → i_* A → i_* C → coker(i_* φ) → 0` is short exact. -/
theorem shortExact_cokernelSequence_modulePushforward (X W : AlgebraicSpaces B S hS) (i : W ⟶ X)
    {A C : Modules.{u, u} B S hS W.1 W.2} (φ : A ⟶ C) (hφ : Mono φ) :
    (ShortComplex.mk ((modulePushforward B S hS i).map φ)
      (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2)
        ((modulePushforward B S hS i).map φ))
      (cokernel.condition (C := Modules.{u, u} B S hS X.1 X.2)
        ((modulePushforward B S hS i).map φ))).ShortExact := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (mono_modulePushforward_map B S hS i φ hφ)
    (coequalizer.π_epi (C := Modules.{u, u} B S hS X.1 X.2))

/-- Let `i` be a closed immersion and `φ` a morphism of modules with coherent cokernel. The support
of the cokernel of `i_* φ` is the image of the support of the cokernel of `φ`. -/
theorem moduleSupportSet_cokernel_modulePushforward (X W : AlgebraicSpaces B S hS) (i : W ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    {A C : Modules.{u, u} B S hS W.1 W.2} (φ : A ⟶ C)
    (hcoker : IsCoherent B S hS W.1 W.2 (cokernel φ)) :
    moduleSupportSet B S hS X (cokernel ((modulePushforward B S hS i).map φ)) =
      pointsMap B S hS W.1 i.hom '' moduleSupportSet B S hS W (cokernel φ) :=
  (supportOfSheaf_eq_of_iso B S hS X (modulePushforwardCokernelIso B S hS i hi φ)).trans
    (supportOfSheaf_modulePushforward_eq_image_of_isClosedImmersion B S hS i hi (cokernel φ)
      (isClosed_moduleSupportSet B S hS W (cokernel φ) hcoker))

/-- Let `X` be locally Noetherian and `f : K ⟶ A` an inclusion of quasi-coherent sheaves of ideals
on a reduced closed subspace `Z` with irreducible `|Z|` that is surjective on the charts on which a
nonzero sheaf of ideals `C` is the unit ideal. If `P` satisfies two out of three and holds for the
coherent modules with support strictly smaller than `|Z|`, then `i_* K` has `P` if and only if `i_*
A` has. -/
theorem property_idealPushforward_iff_of_comp_ι_eq (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop) (h1 : TwoOutOfThreeCoherent B S hS X P)
    {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (K A : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ))
    (C : (SheafOfModules.unit (structureRingSheaf B S hS
      (closedSubfunctorSpace B S hS hZ))).Submodule) (hC : C ≠ ⊥)
    (f : K.1.toSheafOfModules ⟶ A.1.toSheafOfModules) (hf : f ≫ A.1.ι = K.1.ι)
    (hsurj : ∀ V : SmallEtale B S hS (closedSubfunctorSpace B S hS hZ).1, C.obj (op V) = ⊤ →
      ∀ s, ∃ y, f.val.app (op V) y = s)
    (hsmall : ∀ N : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 N →
      moduleSupportSet B S hS X N ⊂
        pointsMap B S hS Z.toFunctor (closedSubfunctorι B S hS hZ).hom '' Set.univ → P N) :
    P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj K.1.toSheafOfModules) ↔
      P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj A.1.toSheafOfModules) := by
  have hNZ := hasEtaleLocalProperty_isLocallyNoetherian_closedSubfunctor B S hS X hN hZ
  have hKX := isCoherent_modulePushforward_quasicoherentIdeal B S hS hN
    (closedSubfunctorι B S hS hZ) hZ.2 K
  have hAX := isCoherent_modulePushforward_quasicoherentIdeal B S hS hN
    (closedSubfunctorι B S hS hZ) hZ.2 A
  have : Mono K.1.ι := SheafOfModules.Submodule.instMonoι _
  have hmf : Mono f := mono_of_mono_fac hf
  have hcokZ := isCoherent_cokernel B S hS _ _
    (isCoherent_quasicoherentIdeal B S hS (closedSubfunctorSpace B S hS hZ) hNZ K)
    (isCoherent_quasicoherentIdeal B S hS (closedSubfunctorSpace B S hS hZ) hNZ A) f
  have hcokX := isCoherent_cokernel B S hS X.1 X.2 hKX hAX
    ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).map f)
  have hP := hsmall _ hcokX (by
    rw [moduleSupportSet_cokernel_modulePushforward B S hS X
      (closedSubfunctorSpace B S hS hZ) (closedSubfunctorι B S hS hZ) hZ.2 _ hcokZ]
    exact (Set.image_mono (supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective B S hS
      (closedSubfunctorSpace B S hS hZ) C f hsurj)).trans_ssubset
        (image_idealZeroLocus_ssubset B S hS hZ hint C hC))
  have hse := h1 _ (shortExact_cokernelSequence_modulePushforward B S hS X
    (closedSubfunctorSpace B S hS hZ) (closedSubfunctorι B S hS hZ) f hmf) hKX hAX hcokX
  exact ⟨fun h ↦ hse.1 h hP, fun h ↦ hse.2.1 h hP⟩

/-- Let `X` be locally Noetherian, `Z` a reduced closed subspace with irreducible `|Z|`, and let `P`
satisfy two out of three and hold for zero modules and for the coherent modules with support
strictly smaller than `|Z|`. If `P` holds for `i_* I` for one nonzero quasi-coherent sheaf of ideals
`I` of `𝒪_Z`, then it holds for `i_* J` for every quasi-coherent sheaf of ideals `J`. -/
theorem property_idealPushforward_of_ne_bot (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (h1 : TwoOutOfThreeCoherent B S hS X P)
    {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (I J : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ)) (hI : I.1 ≠ ⊥)
    (hsmall : ∀ N : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 N →
      moduleSupportSet B S hS X N ⊂
        pointsMap B S hS Z.toFunctor (closedSubfunctorι B S hS hZ).hom '' Set.univ → P N)
    (hPI : P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules)) :
    P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj J.1.toSheafOfModules) := by
  by_cases hJ : J.1 = ⊥
  · exact hzero _ (isZero_modulePushforward_of_eq_bot B S hS X hZ J hJ)
  let W := closedSubfunctorSpace B S hS hZ
  let K : QuasicoherentIdeals B S hS W :=
    ⟨I.1 ⊓ J.1, isQuasicoherentOnSite_idealInf B S hS W I.1 J.1 I.2 J.2⟩
  exact (property_idealPushforward_iff_of_comp_ι_eq B S hS X hN P h1 hZ hint K J I.1 hI
    (DCAG.SheafOfModules.submoduleInfSnd I.1 J.1) (DCAG.SheafOfModules.submoduleInfSnd_ι I.1 J.1)
    (surjective_submoduleInfSnd_app B S hS W I.1 J.1) hsmall).1
      ((property_idealPushforward_iff_of_comp_ι_eq B S hS X hN P h1 hZ hint K I J.1 hJ
        (DCAG.SheafOfModules.submoduleInfFst I.1 J.1)
        (DCAG.SheafOfModules.submoduleInfFst_ι I.1 J.1)
        (surjective_submoduleInfFst_app B S hS W I.1 J.1) hsmall).2 hPI)

/-! ### The Noetherian induction -/

/-- Let `X` be Noetherian. Let `P` hold for zero modules, be closed under extensions of coherent
modules, and hold for the direct images `i_* I` with support in `W`, for the quasi-coherent sheaves
of ideals `I` on the reduced closed subspaces `Z` with irreducible `|Z|`. Then `P` holds for every
coherent module with support in `W`. -/
theorem property_of_moduleSupportSet_subset (X : AlgebraicSpaces B S hS)
    (hX : IsNoetherian B S hS X.1)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (hext : ClosedUnderCoherentExtensions B S hS X P) (W : Set (points B S hS X.1))
    (hW : ∀ (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z),
      IsReducedIrreducible B S hS Z →
      ∀ I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ),
        moduleSupportSet B S hS X ((modulePushforward B S hS
            (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) ⊆ W →
          P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M)
    (hMW : moduleSupportSet B S hS X M ⊆ W) : P M := by
  refine property_of_forall_hasIdealDevissage B S hS X
    (hasIdealDevissage_of_isCoherent B S hS X hX)
    (fun N ↦ moduleSupportSet B S hS X N ⊆ W → P N) (fun N hN _ ↦ hzero N hN) ?_
    (fun Z hZ hint I ↦ hW Z hZ hint I) M hM hMW
  intro E hE h1 h2 h3 hP1 hP3 hsub
  have hs1 : moduleSupportSet B S hS X E.X₁ ⊆ moduleSupportSet B S hS X E.X₂ :=
    have := hE.mono_f
    supportOfSheaf_toSheaf_subset_of_mono B S hS X E.f
  have hs3 : moduleSupportSet B S hS X E.X₃ ⊆ moduleSupportSet B S hS X E.X₂ :=
    have := hE.epi_g
    supportOfSheaf_toSheaf_subset_of_epi B S hS X E.g
  exact hext E hE h1 h2 h3 (hP1 (hs1.trans hsub)) (hP3 (hs3.trans hsub))

section Induction

attribute [local instance 5000] SheafOfModules.instAbelian

/-- Let `F` be a coherent module on a Noetherian algebraic space whose scheme-theoretic support `Z`
is reduced with irreducible `|Z|`. There are `r > 0`, a nonzero quasi-coherent sheaf of ideals `I`
of `𝒪_Z` and an injection of the direct sum of `r` copies of `i_* I` into `F` whose cokernel has
support strictly smaller than `|Z|`. -/
theorem exists_mono_biproduct_idealPushforward
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (hsupp : schemeTheoreticSupport B S hS X F = Z) :
    ∃ (r : ℕ) (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ)),
      0 < r ∧ I.1 ≠ ⊥ ∧
      IsCoherent B S hS X.1 X.2 (⨁ fun _ : Fin r ↦
        (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) ∧
      ∃ (φ : (⨁ fun _ : Fin r ↦
          (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj
            I.1.toSheafOfModules) ⟶ F) (_ : Mono φ) (Q : Modules.{u, u} B S hS X.1 X.2)
        (q : F ⟶ Q) (hq : φ ≫ q = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ q hq)) ∧ moduleSupportSet B S hS X Q ⊂
          pointsMap B S hS Z.toFunctor (closedSubfunctorι B S hS hZ).hom '' Set.univ := by
  subst hsupp
  obtain ⟨hZ', r, I, hIq, hr, hIb, hcoh, φ, hφ, Q, q, w, ⟨hcol⟩, T, hTc, hTne, hQ⟩ :=
    exists_mono_modulePushforward_idealSum_of_schemeTheoreticSupport B S hS X hX F hF hint
  obtain rfl : hZ' = hZ := rfl
  let i := closedSubfunctorι B S hS hZ'
  let e : (⨁ fun _ : Fin r ↦ (modulePushforward B S hS i).obj I.toSheafOfModules) ≅
      (modulePushforward B S hS i).obj (⨁ fun _ : Fin r ↦ I.toSheafOfModules) :=
    modulePushforwardBiproductConstIso B S hS X i r I.toSheafOfModules ≪≫
      (modulePushforward B S hS i).mapIso (biproduct.isoProduct _).symm
  have hiff : ∀ ⦃W : Modules.{u, u} B S hS X.1 X.2⦄ (ξ : F ⟶ W),
      φ ≫ ξ = 0 ↔ (e.hom ≫ φ) ≫ ξ = 0 := by
    intro W ξ
    rw [Category.assoc]
    refine ⟨fun h ↦ by rw [h, comp_zero], fun h ↦ (e.cancel_iso_hom_left _ _).1 ?_⟩
    rw [h, comp_zero]
  have hme : Mono e.hom := IsIso.mono_of_iso _
  have hw : (e.hom ≫ φ) ≫ q = 0 := by rw [Category.assoc, w, comp_zero]
  refine ⟨r, ⟨I, hIq⟩, hr, hIb, isCoherent_of_iso B S hS X.2 e.symm hcoh, e.hom ≫ φ,
    @mono_comp _ _ _ _ _ e.hom hme φ hφ, Q, q, hw,
    ⟨CokernelCofork.isColimitOfIsColimitOfIff' hcol _ hiff⟩, ?_⟩
  exact hQ.trans_ssubset ((pointsMap_hom_injective_of_isClosedImmersion B S hS i
    hZ'.2).image_strictMono (Set.ssubset_univ_iff.2 hTne))

/-- Let `P` satisfy the hypotheses of the dévissage, `Z` be a reduced closed subspace with
irreducible `|Z|` and `I` a quasi-coherent sheaf of ideals of `𝒪_Z`. If `P` holds for the coherent
modules with support strictly smaller than that of `i_* I`, then it holds for `i_* I`. -/
theorem property_idealPushforward_of_property_of_lt (X : AlgebraicSpaces B S hS)
    (hX : IsNoetherian B S hS X.1)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (h1 : TwoOutOfThreeCoherent B S hS X P) (h2 : ClosedUnderDirectSumDescent B S hS X P)
    (h3 : HasCoherentWitnessOnIntegralSubspaces B S hS X P)
    (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ))
    (hsmall : ∀ N : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 N →
      moduleSupportSet B S hS X N ⊂ moduleSupportSet B S hS X
        ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) →
      P N) :
    P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := spaceModulesAbelian B S hS X
  by_cases hI : I.1 = ⊥
  · exact hzero _ (isZero_modulePushforward_of_eq_bot B S hS X hZ I hI)
  obtain ⟨G, hGcoh, hGsupp, hGP⟩ := h3 Z hZ hint
  obtain ⟨r, I₀, hr, hI₀, hsumcoh, φ, hφ, Q, q, hq, ⟨hcol⟩, hQsupp⟩ :=
    exists_mono_biproduct_idealPushforward B S hS X hX G hGcoh Z hZ hint hGsupp
  have heq := moduleSupportSet_idealPushforward_eq_image B S hS X hX.2.2 hZ hint I hI
  have hQcoh : IsCoherent B S hS X.1 X.2 Q :=
    isCoherent_of_iso B S hS X.2
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel φ) hcol)
      (isCoherent_cokernel B S hS X.1 X.2 hsumcoh hGcoh φ)
  have hSE : (ShortComplex.mk φ q hq).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hcol) hφ
      (epi_of_isColimit_cofork hcol)
  have hsumP : P (⨁ fun _ : Fin r ↦ (modulePushforward B S hS
      (closedSubfunctorι B S hS hZ)).obj I₀.1.toSheafOfModules) :=
    (h1 (ShortComplex.mk φ q hq) hSE hsumcoh hGcoh hQcoh).2.1 hGP
      (hsmall Q hQcoh (hQsupp.trans_eq heq.symm))
  exact property_idealPushforward_of_ne_bot B S hS X hX.2.2 P hzero h1 hZ hint I₀ I hI₀
    (fun N hNc hNlt ↦ hsmall N hNc (hNlt.trans_eq heq.symm)) (h2 _ r hr hsumP)

/-- Let `P` satisfy the hypotheses of the dévissage. Then `P` holds for `i_* I` for every
quasi-coherent sheaf of ideals `I` on every reduced closed subspace `Z` with irreducible `|Z|`. -/
theorem forall_property_idealPushforward_of_coherentWitness
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (h1 : TwoOutOfThreeCoherent B S hS X P) (h2 : ClosedUnderDirectSumDescent B S hS X P)
    (h3 : HasCoherentWitnessOnIntegralSubspaces B S hS X P)
    (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z) (hint : IsReducedIrreducible B S hS Z)
    (I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ)) :
    P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) := by
  have _ : TopologicalSpace.NoetherianSpace (points B S hS X.1) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  have hext : ClosedUnderCoherentExtensions B S hS X P :=
    closedUnderCoherentExtensions_of_twoOutOfThreeCoherent B S hS X P h1
  have key : ∀ T : TopologicalSpace.Closeds (points B S hS X.1),
      ∀ (Z' : Subfunctor X.1) (hZ' : IsClosedSubspace B S hS Z'),
      IsReducedIrreducible B S hS Z' →
      ∀ I' : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ'),
      moduleSupportSet B S hS X ((modulePushforward B S hS
          (closedSubfunctorι B S hS hZ')).obj I'.1.toSheafOfModules) ⊆
        (T : Set (points B S hS X.1)) →
      P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ')).obj
        I'.1.toSheafOfModules) := by
    intro T
    induction T using WellFoundedLT.induction with
    | _ T IH =>
      intro Z' hZ' hint' I' hsub
      refine property_idealPushforward_of_property_of_lt B S hS X hX P hzero h1 h2 h3 Z'
        hZ' hint' I' ?_
      intro N hN hNlt
      have hNT : moduleSupportSet B S hS X N ⊂ (T : Set (points B S hS X.1)) :=
        hNlt.trans_le hsub
      exact property_of_moduleSupportSet_subset B S hS X hX P hzero hext
        (moduleSupportSet B S hS X N)
        (IH ⟨moduleSupportSet B S hS X N, isClosed_moduleSupportSet B S hS X N hN⟩
          (SetLike.coe_ssubset_coe.mp hNT))
        N hN Set.Subset.rfl
  exact key ⊤ Z hZ hint I (Set.subset_univ _)

/-- Let `X` be a Noetherian algebraic space and `P` a property of modules on `X` that holds for zero
modules, satisfies two out of three on short exact sequences of coherent modules, and passes from a
direct sum of `r ≥ 1` copies of a module to the module. If every reduced closed subspace `Z` with
irreducible `|Z|` is the scheme-theoretic support of a coherent module with `P`, then every coherent
module has `P`. -/
theorem property_of_isCoherent_of_devissage
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (h1 : TwoOutOfThreeCoherent B S hS X P) (h2 : ClosedUnderDirectSumDescent B S hS X P)
    (h3 : HasCoherentWitnessOnIntegralSubspaces B S hS X P)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M) : P M := by
  exact property_of_forall_hasIdealDevissage B S hS X
    (hasIdealDevissage_of_isCoherent B S hS X hX) P hzero
    (closedUnderCoherentExtensions_of_twoOutOfThreeCoherent B S hS X P h1)
    (forall_property_idealPushforward_of_coherentWitness B S hS X hX P hzero h1 h2 h3) M hM

end Induction

end AlgebraicGeometry.Space

end
