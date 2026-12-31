/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/FreeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.MoreOnFlatness.Flat.CompleteDevissageStep
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Bounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.LocallyPrincipal
public import SchemeTheory.MorphismsOfSchemes.Support.Functoriality

/-!
# A map from a free module to the direct image in a one-step dévissage

Let $(Z, Y, i, π, G)$ be a one-step dévissage of $F/X/S$ over $s$ and let $ξ$ be a point of the
fibre of $g : Y → S$ over $s$. There is a map from a free $\mathcal O_Y$-module of finite positive
rank to $π_*G$ that is an isomorphism over the residue field of the image of $ξ$ in $Y$. The support
of the cokernel of every such map has smaller dimension on the fibre over $s$ than the support of
$F$.

## Main results

* `AlgebraicGeometry.exists_freeMap_isIso_residueField`: on an affine scheme, a map from a finite
  free module to a quasi-coherent module of finite type that is an isomorphism over the residue
  field at a point
* `AlgebraicGeometry.exists_freeMap_isIso_genericFiber`: the map to $π_*G$, with positive rank
* `AlgebraicGeometry.dim_support_cokernel_fiber_lt`: the dimension of the support of the cokernel
* `AlgebraicGeometry.supp_tilde`: the support of $\widetilde M$ is the support of $M$
* `AlgebraicGeometry.topologicalKrullDim_supp_eq_supportDim`: on an affine scheme, the dimension of
  the support of a quasi-coherent module with finite global sections is the support dimension of
  these
* `AlgebraicGeometry.isIso_pullback_map_tilde`: a map of modules that is bijective after base change
  to a field is an isomorphism of sheaves after pullback to the spectrum of the field

## References

* [Stacks Project, Tag 05HF](https://stacks.math.columbia.edu/tag/05HF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Order TopologicalSpace

universe u

namespace AlgebraicGeometry

open scoped TensorProduct

/-! ### Dimension of a proper closed subset of an irreducible space -/

/-- A closed proper subset of an irreducible set of finite dimension has smaller dimension. -/
private theorem topologicalKrullDim_lt_of_isClosed_ssubset {T : Type*} [TopologicalSpace T]
    {V C : Set T} (hV : IsClosed V) (hC : IsIrreducible C) (hVC : V ⊂ C)
    (hfin : topologicalKrullDim (↥C) ≠ ⊤) :
    topologicalKrullDim (↥V) < topologicalKrullDim (↥C) := by
  obtain ⟨c, hc⟩ := hC.nonempty
  have hCne : Nonempty (IrreducibleCloseds (↥C)) :=
    ⟨⟨closure {(⟨c, hc⟩ : ↥C)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim (↥C) = (n : WithBot ℕ∞) := by
    have hbot : topologicalKrullDim (↥C) ≠ ⊥ := by
      rw [topologicalKrullDim, Ne, Order.krullDim_eq_bot_iff]
      simp
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hmt : m ≠ ⊤ := fun h ↦ hfin (by rw [← hm, h]; rfl)
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hmt
    exact ⟨k, hm.symm⟩
  rcases isEmpty_or_nonempty (IrreducibleCloseds (↥V)) with hE | hne
  · have hbot : topologicalKrullDim (↥V) = ⊥ := by
      rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
      exact hE
    rw [hbot, hn]
    exact bot_lt_iff_ne_bot.mpr (by simp)
  · obtain ⟨q⟩ := hne
    have h1 : 1 ≤ n := by
      have hq := succ_le_topologicalKrullDim_of_ssubset hV hC hVC (RelSeries.singleton _ q)
      rw [hn] at hq
      simp only [RelSeries.singleton_length, Nat.zero_add] at hq
      exact_mod_cast hq
    rw [hn]
    refine lt_of_le_of_lt (topologicalKrullDim_le_pred_of_ssubset hV hC hVC (le_of_eq hn)) ?_
    have hlt : (n - 1 : ℕ) < n := by lia
    exact_mod_cast hlt

/-- A closed proper subset of an irreducible space of finite dimension has smaller dimension. -/
private theorem topologicalKrullDim_lt_of_isClosed_of_ne_univ {T : Type*} [TopologicalSpace T]
    [IrreducibleSpace T] {V : Set T} (hV : IsClosed V) (hne : V ≠ Set.univ)
    (hfin : topologicalKrullDim T ≠ ⊤) :
    topologicalKrullDim (↥V) < topologicalKrullDim T := by
  have huniv : topologicalKrullDim (↥(Set.univ : Set T)) = topologicalKrullDim T :=
    (Homeomorph.Set.univ T).isHomeomorph.topologicalKrullDim_eq
  rw [← huniv] at hfin ⊢
  exact topologicalKrullDim_lt_of_isClosed_ssubset hV (IrreducibleSpace.isIrreducible_univ T)
    (lt_of_le_of_ne (Set.subset_univ V) hne) hfin

/-- If a point of an irreducible scheme of finite dimension is not in the support of a module of
finite type, then the support has smaller dimension than the scheme. -/
theorem topologicalKrullDim_supp_lt_of_notMem {X : Scheme.{u}} [IrreducibleSpace X]
    (hfin : topologicalKrullDim X ≠ ⊤) (M : X.Modules) [M.IsFiniteType] {x : X}
    (hx : x ∉ SheafOfModules.supp M) :
    topologicalKrullDim (SheafOfModules.supp M) < topologicalKrullDim X :=
  topologicalKrullDim_lt_of_isClosed_of_ne_univ (SheafOfModules.isClosed_supp M)
    (fun h ↦ hx (h ▸ Set.mem_univ x)) hfin

/-- The fibres of a morphism locally of finite type of affine schemes have finite dimension. -/
private theorem topologicalKrullDim_fiber_ne_top {Y S : Scheme.{u}} (g : Y ⟶ S) [IsAffine Y]
    [IsAffine S] [LocallyOfFiniteType g] (s : S) :
    topologicalKrullDim (g.fiber s) ≠ ⊤ := by
  have : IsAffineHom g := isAffineHom_of_isAffine g
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_fiber_le g
  refine ne_top_of_le_ne_top ?_ (hn s)
  change ((n : ℕ∞) : WithBot ℕ∞) ≠ ((⊤ : ℕ∞) : WithBot ℕ∞)
  exact fun he ↦ ENat.natCast_ne_top n (WithBot.coe_eq_coe.mp he)

/-! ### Elementary properties of the support -/

/-- A point is not in the support of a module of finite type if the inverse image of the module on
the spectrum of the residue field is zero. -/
private theorem notMem_supp_of_isZero_pullback {Y : Scheme.{u}} (M : Y.Modules) [M.IsFiniteType]
    (y : Y) (h : IsZero ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).obj M)) :
    y ∉ SheafOfModules.supp M := by
  intro hy
  obtain ⟨t⟩ : Nonempty (Spec (Y.residueField y)) :=
    ⟨IsLocalRing.closedPoint (Y.residueField y)⟩
  have hmem : t ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).obj M) := by
    rw [DCAG.Modules.supp_pullback]
    change Y.fromSpecResidueField y t ∈ SheafOfModules.supp M
    rw [Scheme.fromSpecResidueField_apply]
    exact hy
  rw [SheafOfModules.supp_eq_empty_of_isZero h] at hmem
  exact hmem

/-- The inverse image of modules commutes with cokernels. -/
private noncomputable def pullbackCokernelIso {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules}
    (α : M ⟶ N) :
    (Scheme.Modules.pullback f).obj (cokernel α) ≅
      cokernel ((Scheme.Modules.pullback f).map α) :=
  haveI : PreservesColimitsOfSize.{u, u} (Scheme.Modules.pullback f) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  PreservesCokernel.iso (Scheme.Modules.pullback f) α

/-- If a map of `𝒪_Y`-modules is an isomorphism over the residue field of `y`, then `y` is not in
the support of its cokernel. -/
theorem notMem_supp_cokernel_of_isIso {Y : Scheme.{u}} {M N : Y.Modules} (α : M ⟶ N)
    [(cokernel α).IsFiniteType] (y : Y)
    (hα : IsIso ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).map α)) :
    y ∉ SheafOfModules.supp (cokernel α) := by
  have := hα
  refine notMem_supp_of_isZero_pullback (cokernel α) y ?_
  exact IsZero.of_iso
    (isZero_cokernel_of_epi ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).map α))
    (pullbackCokernelIso (Y.fromSpecResidueField y) α)

/-! ### Dimension of the support on an affine scheme -/

/-- Let `B` be an integral `A`-algebra. A `B`-module finite over `A` has the same support dimension
over `A` and over `B`. -/
theorem _root_.Module.supportDim_eq_of_isIntegral (A B M : Type*) [CommRing A] [CommRing B]
    [AddCommGroup M] [Algebra A B] [Module B M] [Module A M] [IsScalarTower A B M]
    [Module.Finite A M] [Module.Finite B M] [Algebra.IsIntegral A B] :
    Module.supportDim A M = Module.supportDim B M := by
  set J := Module.annihilator B M with hJ
  have hIJ : Module.annihilator A M = J.comap (algebraMap A B) := by
    ext a
    simp [hJ, Module.mem_annihilator]
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator, hIJ]
  have : FaithfulSMul (A ⧸ J.comap (algebraMap A B)) (B ⧸ J) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    rintro ⟨a⟩ ⟨b⟩ h
    refine Quotient.eq.mpr ((J.comap (algebraMap A B)).quotientRel_def.mpr ?_)
    have hab : algebraMap A B a - algebraMap A B b ∈ J :=
      J.quotientRel_def.mp (Quotient.eq.mp h)
    change algebraMap A B (a - b) ∈ J
    rw [map_sub]
    exact hab
  exact Algebra.IsIntegral.ringKrullDim_eq (A ⧸ J.comap (algebraMap A B)) (B ⧸ J)

/-- The support of a finite module, as a subspace of the prime spectrum, has the support dimension
of the module. -/
theorem _root_.Module.topologicalKrullDim_support (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    topologicalKrullDim (Module.support R M) = Module.supportDim R M := by
  set I := Module.annihilator R M with hI
  set f : R →+* R ⧸ I := Ideal.Quotient.mk I with hf
  have hclosed := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I) f
    Ideal.Quotient.mk_surjective
  have hrange : Set.range (PrimeSpectrum.comap f) = Module.support R M := by
    rw [Module.support_eq_zeroLocus,
      range_comap_of_surjective (R ⧸ I) f Ideal.Quotient.mk_surjective]
    simp [hf, hI]
  calc
    topologicalKrullDim (Module.support R M)
        = topologicalKrullDim (Set.range (PrimeSpectrum.comap f)) :=
      congrArg (fun Z : Set (PrimeSpectrum R) => topologicalKrullDim Z) hrange.symm
    _ = topologicalKrullDim (PrimeSpectrum (R ⧸ I)) :=
      (hclosed.toHomeomorph.isHomeomorph.topologicalKrullDim_eq).symm
    _ = ringKrullDim (R ⧸ I) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ = Module.supportDim R M := (Module.supportDim_eq_ringKrullDim_quotient_annihilator R M).symm

/-- The support of the sheaf associated with a module is the support of the module. -/
theorem supp_tilde (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    SheafOfModules.supp (tilde M) = (Module.support R M : Set (Spec R)) := by
  ext p
  let x : PrimeSpectrum.Top R := p
  have : x.asIdeal.IsPrime := x.isPrime
  change (∃ a : (tilde M).presheaf.stalk x, a ≠ 0) ↔
    (⟨x.asIdeal, x.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R M
  rw [Module.mem_support_iff]
  have e : LocalizedModule x.asIdeal.primeCompl M ≃ₗ[R] (tilde M).presheaf.stalk x :=
    IsLocalizedModule.linearEquiv x.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M) (tilde.toStalk M x).hom
  exact ⟨fun ⟨a, ha⟩ ↦ (Equiv.nontrivial_congr e.toEquiv).mpr (nontrivial_of_ne a 0 ha),
    fun hn ↦ have := (Equiv.nontrivial_congr e.toEquiv).mp hn; exists_ne 0⟩

/-- On an affine scheme, the support of a quasi-coherent module with finite global sections has the
support dimension of the global sections. -/
theorem topologicalKrullDim_supp_eq_supportDim (R : CommRingCat.{u})
    (M : (Spec R).Modules) [M.IsQuasicoherent]
    [Module.Finite R (moduleSpecΓFunctor.obj M)] :
    topologicalKrullDim (SheafOfModules.supp M) =
      Module.supportDim R (moduleSpecΓFunctor.obj M) := by
  have : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  rw [← SheafOfModules.supp_eq_of_iso (asIso M.fromTildeΓ), supp_tilde]
  exact Module.topologicalKrullDim_support R (moduleSpecΓFunctor.obj M)

/-! ### Dimension of the support of a direct image -/

/-- The direct image along an isomorphism has a support of the same dimension. -/
private theorem topologicalKrullDim_supp_pushforward_of_isIso {X Y : Scheme.{u}} (e : X ≅ Y)
    (M : X.Modules) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pushforward e.hom).obj M)) =
      topologicalKrullDim (SheafOfModules.supp M) := by
  set N := (Scheme.Modules.pushforward e.hom).obj M with hN
  have hs (x : X) : e.hom x ∈ SheafOfModules.supp N ↔ x ∈ SheafOfModules.supp M := by
    have hiso : IsIso (TopCat.Presheaf.stalkPushforward Ab.{u} e.hom.base M.presheaf x) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        Ab.{u} e.hom.homeomorph.isInducing M.presheaf x
    have ht := ConcreteCategory.bijective_of_isIso
      (TopCat.Presheaf.stalkPushforward Ab.{u} e.hom.base M.presheaf x)
    change (∃ a : N.presheaf.stalk (e.hom x), a ≠ 0) ↔ ∃ a : M.presheaf.stalk x, a ≠ 0
    rw [← nontrivial_iff_exists_ne 0, ← nontrivial_iff_exists_ne 0]
    exact (Equiv.ofBijective _ ht).nontrivial_congr
  have ehomeo : SheafOfModules.supp M ≃ₜ SheafOfModules.supp N :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e.hom x.1, (hs x.1).mpr x.2⟩
          invFun := fun y ↦ ⟨e.inv y.1, (hs (e.inv y.1)).mp (by simp)⟩
          left_inv := fun x ↦ Subtype.ext (by simp)
          right_inv := fun y ↦ Subtype.ext (by simp) }
      continuous_toFun := (e.hom.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.inv.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ehomeo.isHomeomorph.topologicalKrullDim_eq.symm

/-- The direct image along a finite morphism of spectra has a support of the same dimension. -/
private theorem topologicalKrullDim_supp_pushforward_specMap (R S : CommRingCat.{u}) (f : R ⟶ S)
    (M : (Spec S).Modules) [IsFinite (Spec.map f)] [M.IsQuasicoherent] [M.IsFiniteType] :
    topologicalKrullDim (SheafOfModules.supp
        ((Scheme.Modules.pushforward (Spec.map f)).obj M)) =
      topologicalKrullDim (SheafOfModules.supp M) := by
  have hfin : f.hom.Finite := (IsFinite.SpecMap_iff f).mp inferInstance
  let : Algebra R S := f.hom.toAlgebra
  have : Module.Finite R S := hfin
  set N := moduleSpecΓFunctor.obj M with hNdef
  have : Module.Finite S N := DCAG.AlgebraicGeometry.CoherentTFAE.finite_moduleSpecΓ M
  let : Module R N := Module.compHom N f.hom
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite R N := Module.Finite.trans S N
  set P := (Scheme.Modules.pushforward (Spec.map f)).obj M with hP
  have : P.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_specMap f M
  have : P.IsFiniteType :=
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isFiniteType_pushforward_of_isFinite
      (Spec.map f) M
  have : Module.Finite R (moduleSpecΓFunctor.obj P) :=
    DCAG.AlgebraicGeometry.CoherentTFAE.finite_moduleSpecΓ P
  rw [topologicalKrullDim_supp_eq_supportDim R P, topologicalKrullDim_supp_eq_supportDim S M]
  calc
    Module.supportDim R (moduleSpecΓFunctor.obj P)
        = Module.supportDim R N :=
      Module.supportDim_eq_of_equiv ((pushforwardΓIso R S f).app M).toLinearEquiv
    _ = Module.supportDim S N := Module.supportDim_eq_of_isIntegral R S N

/-- The direct image along a finite morphism of affine schemes has a support of the same dimension.
-/
private theorem topologicalKrullDim_supp_pushforward_of_isFinite {X Y : Scheme.{u}} [IsAffine X]
    [IsAffine Y] (f : X ⟶ Y) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pushforward f).obj M)) =
      topologicalKrullDim (SheafOfModules.supp M) := by
  set P := (Scheme.Modules.pushforward X.isoSpec.hom).obj M with hP
  have : P.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso X.isoSpec M
  have : P.IsFiniteType :=
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isFiniteType_pushforward_of_isFinite
      X.isoSpec.hom M
  have : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff f.appTop).mpr f.finite_appTop
  have e : (Scheme.Modules.pushforward Y.isoSpec.hom).obj
      ((Scheme.Modules.pushforward f).obj M) ≅
      (Scheme.Modules.pushforward (Spec.map f.appTop)).obj P :=
    (Scheme.Modules.pushforwardComp f Y.isoSpec.hom).app M ≪≫
      (Scheme.Modules.pushforwardCongr (Scheme.isoSpec_hom_naturality f).symm).app M ≪≫
      ((Scheme.Modules.pushforwardComp X.isoSpec.hom (Spec.map f.appTop)).app M).symm
  calc
    _ = topologicalKrullDim (SheafOfModules.supp
        ((Scheme.Modules.pushforward Y.isoSpec.hom).obj
          ((Scheme.Modules.pushforward f).obj M))) :=
      (topologicalKrullDim_supp_pushforward_of_isIso Y.isoSpec _).symm
    _ = topologicalKrullDim (SheafOfModules.supp
        ((Scheme.Modules.pushforward (Spec.map f.appTop)).obj P)) := by
      rw [SheafOfModules.supp_eq_of_iso e]
    _ = topologicalKrullDim (SheafOfModules.supp P) :=
      topologicalKrullDim_supp_pushforward_specMap _ _ _ P
    _ = _ := topologicalKrullDim_supp_pushforward_of_isIso X.isoSpec M

/-- Let `i : Z ⟶ X` be finite over `S` and let `W` be the fibre of `Z` over `s`, all schemes affine.
The support of `i_* G` on the fibre of `X` over `s` has the dimension of the support of the inverse
image of `G` on `W`. -/
private theorem topologicalKrullDim_supp_pullback_fiberι_pushforward {X S Z W : Scheme.{u}}
    [IsAffine X] [IsAffine S] [IsAffine Z] [IsAffine W] (f : X ⟶ S) (i : Z ⟶ X) [IsFinite i]
    (G : Z.Modules) [G.IsQuasicoherent] [G.IsFiniteType] (s : S) (a : W ⟶ Z)
    (b : W ⟶ Spec (S.residueField s)) (hW : IsPullback a b (i ≫ f) (S.fromSpecResidueField s)) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj
        ((Scheme.Modules.pushforward i).obj G))) =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback a).obj G)) := by
  have hf : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have hi' : IsPullback a (hf.lift (a ≫ i) b (by simpa [Category.assoc] using hW.w)) i
      (f.fiberι s) := hW.of_bot' hf
  have : IsFinite (hf.lift (a ≫ i) b (by simpa [Category.assoc] using hW.w)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hi' inferInstance
  have : IsAffineHom f := isAffineHom_of_isAffine f
  have : IsAffineHom i := isAffineHom_of_isAffine i
  have : IsAffine (f.fiber s) := isAffine_of_isAffineHom (f.fiberToSpecResidueField s)
  have : ((Scheme.Modules.pullback a).obj G).IsQuasicoherent :=
    @SheafOfModules.modulePullback_isQuasicoherent _ _ a.toLRSHom.toShHom G ‹G.IsQuasicoherent›
  have : ((Scheme.Modules.pullback a).obj G).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType a.toLRSHom.toShHom G
  have := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    hi' G
  have ei : (Scheme.Modules.pullback (f.fiberι s)).obj ((Scheme.Modules.pushforward i).obj G) ≅
      (Scheme.Modules.pushforward
          (hf.lift (a ≫ i) b (by simpa [Category.assoc] using hW.w))).obj
        ((Scheme.Modules.pullback a).obj G) :=
    asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hi'.w).app G)
  rw [SheafOfModules.supp_eq_of_iso ei]
  exact topologicalKrullDim_supp_pushforward_of_isFinite _ _

/-- Let `Z` be finite over two affine schemes `X` and `Y` over an affine scheme `S`. The supports of
the two direct images of `G` on the fibres over `s` have the same dimension. -/
private theorem topologicalKrullDim_supp_pullback_fiberι_eq {X S Y Z : Scheme.{u}} [IsAffine X]
    [IsAffine Y] [IsAffine Z] [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S) (i : Z ⟶ X) (π : Z ⟶ Y)
    [IsFinite i] [IsFinite π] (hc : i ≫ f = π ≫ g) (G : Z.Modules) [G.IsQuasicoherent]
    [G.IsFiniteType] (s : S) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj
        ((Scheme.Modules.pushforward i).obj G))) =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (g.fiberι s)).obj
        ((Scheme.Modules.pushforward π).obj G))) := by
  have hW : IsPullback ((i ≫ f).fiberι s) ((i ≫ f).fiberToSpecResidueField s) (i ≫ f)
      (S.fromSpecResidueField s) := IsPullback.of_hasPullback _ _
  have : IsAffineHom (i ≫ f) := by
    have : IsAffineHom i := isAffineHom_of_isAffine i
    have : IsAffineHom f := isAffineHom_of_isAffine f
    infer_instance
  have : IsAffine ((i ≫ f).fiber s) := isAffine_of_isAffineHom ((i ≫ f).fiberToSpecResidueField s)
  have hW' : IsPullback ((i ≫ f).fiberι s) ((i ≫ f).fiberToSpecResidueField s) (π ≫ g)
      (S.fromSpecResidueField s) := by
    rw [← hc]
    exact hW
  exact (topologicalKrullDim_supp_pullback_fiberι_pushforward f i G s _ _ hW).trans
    (topologicalKrullDim_supp_pullback_fiberι_pushforward g π G s _ _ hW').symm

/-! ### Construction of the free map -/

/-- The free sheaf of modules on a type lifted to the universe of the scheme is the coproduct of
copies of the unit indexed by the type. -/
private noncomputable def freeULiftIso {X : Scheme.{u}} (ι : Type) :
    SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} ι) ≅
      ∐ fun _ : ι => SheafOfModules.unit X.ringCatSheaf :=
  Sigma.whiskerEquiv (J := ULift.{u} ι) (K := ι)
    (f := fun _ ↦ SheafOfModules.unit X.ringCatSheaf)
    (g := fun _ ↦ SheafOfModules.unit X.ringCatSheaf) Equiv.ulift fun _ ↦ Iso.refl _

/-- The coproduct of `r` copies of the unit on an affine scheme is the sheaf associated with the
free module of rank `r`. -/
noncomputable def freeTildeIso (R : CommRingCat.{u}) (r : ℕ) :
    (∐ fun _ : Fin r => SheafOfModules.unit (Spec R).ringCatSheaf) ≅
      tilde (ModuleCat.of R (Fin r → R)) :=
  let q : Fin r → ModuleCat.{u} R := fun _ ↦ ModuleCat.of R R
  (Sigma.mapIso fun _ : Fin r => (tildeSelf (R := R)).symm) ≪≫
    (PreservesCoproduct.iso (tilde.functor R) q).symm ≪≫
    (tilde.functor R).mapIso ((biproduct.isoCoproduct q).symm ≪≫ ModuleCat.biproductIsoPi q)

/-- If the base change of a map of modules to a field is bijective, then the map of associated
sheaves is an isomorphism after pullback to the spectrum of the field. -/
theorem isIso_pullback_map_tilde (R K : Type u) [CommRing R] [Field K] (f : R →+* K)
    (M N : ModuleCat.{u} R) (g : M ⟶ N)
    (hg : letI : Algebra R K := f.toAlgebra; Function.Bijective (g.hom.rTensor K)) :
    IsIso ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).map
      ((tilde.functor (CommRingCat.of R)).map g)) := by
  let : Algebra R K := f.toAlgebra
  set f' : R →+* K := (CommRingCat.ofHom f).hom with hf'
  set η := pullbackTildeIso (CommRingCat.of R) (CommRingCat.of K) (CommRingCat.ofHom f') with hη
  have : IsIso ((ModuleCat.extendScalars f').map g) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (g.hom.baseChange K)
    rw [LinearMap.baseChange_eq_lTensor]
    exact (LinearMap.lTensor_bij_iff_rTensor_bij K g.hom).2 hg
  have hT : IsIso ((ModuleCat.extendScalars (CommRingCat.Hom.hom (CommRingCat.ofHom f')) ⋙
      tilde.functor (CommRingCat.of K)).map g) := by
    change IsIso ((tilde.functor (CommRingCat.of K)).map ((ModuleCat.extendScalars f').map g))
    infer_instance
  have hcomp : IsIso (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f'))).map
      ((tilde.functor (CommRingCat.of R)).map g)) ≫ η.hom.app N) := by
    change IsIso (((tilde.functor (CommRingCat.of R) ⋙
      Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f'))).map g) ≫ η.hom.app N)
    rw [η.hom.naturality g]
    exact IsIso.comp_isIso' (by infer_instance) hT
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f'))).map
      ((tilde.functor (CommRingCat.of R)).map g)) (η.hom.app N)

/-- If the inverse image of `α` along `g` is an isomorphism, then so is that along `f ≫ g`. -/
private theorem isIso_pullback_map_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M N : Z.Modules} (α : M ⟶ N) (hα : IsIso ((Scheme.Modules.pullback g).map α)) :
    IsIso ((Scheme.Modules.pullback (f ≫ g)).map α) := by
  have := hα
  exact (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp f g) α).mp
    (Functor.map_isIso (Scheme.Modules.pullback f) _)

/-- On the spectrum of a ring, a quasi-coherent module of finite type receives a map from a finite
free module that is an isomorphism over the residue field at a given point. -/
private theorem exists_freeMap_isIso_residueField_spec (R : CommRingCat.{u})
    (M : (Spec R).Modules) [M.IsQuasicoherent] [M.IsFiniteType] (p : Spec R) :
    ∃ (r : ℕ) (α : (∐ fun _ : Fin r => SheafOfModules.unit (Spec R).ringCatSheaf) ⟶ M),
      IsIso ((Scheme.Modules.pullback ((Spec R).fromSpecResidueField p)).map α) := by
  have : Module.Finite R (moduleSpecΓFunctor.obj M) :=
    DCAG.AlgebraicGeometry.CoherentTFAE.finite_moduleSpecΓ M
  have : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨r, α, hα⟩ := Module.freeMapAtResidueField R p.asIdeal (moduleSpecΓFunctor.obj M)
  refine ⟨r, (freeTildeIso R r).hom ≫ (tilde.functor R).map (ModuleCat.ofHom α) ≫
    M.fromTildeΓ, ?_⟩
  have : IsIso ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))).map
      ((tilde.functor R).map (ModuleCat.ofHom α))) :=
    isIso_pullback_map_tilde R p.asIdeal.ResidueField
      (algebraMap R p.asIdeal.ResidueField) _ _ _ (by
        dsimp only
        have hm : @Algebra.toModule R p.asIdeal.ResidueField _ _
            (algebraMap R p.asIdeal.ResidueField).toAlgebra =
            (inferInstance : Module R p.asIdeal.ResidueField) :=
          Module.ext' _ _ fun b x ↦ (Algebra.smul_def b x).symm
        rw [hm]
        exact hα)
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  refine isIso_pullback_map_comp _ _ _ ?_
  set T := Scheme.Modules.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) with hT
  have hΓ : IsIso (T.map M.fromTildeΓ) := inferInstance
  have hα' : IsIso (T.map ((tilde.functor R).map (ModuleCat.ofHom α))) := ‹_›
  exact T.isIso_map_comp _ _ (T.mapIso (freeTildeIso R r)).isIso_hom
    (T.isIso_map_comp _ _ hα' hΓ)

/-- On an affine scheme, a quasi-coherent module of finite type receives a map from a finite free
module that is an isomorphism over the residue field at a given point. -/
theorem exists_freeMap_isIso_residueField {Y : Scheme.{u}} [IsAffine Y] (M : Y.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (y : Y) :
    ∃ (r : ℕ) (α : (∐ fun _ : Fin r => SheafOfModules.unit Y.ringCatSheaf) ⟶ M),
      IsIso ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).map α) := by
  set e := Y.isoSpec with he
  set Q := Scheme.Modules.pullback e.inv with hQ
  set P := Scheme.Modules.pullback e.hom with hP
  have : (Q.obj M).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(Y, ⊤)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback e.inv).app M) inferInstance
  have : (Q.obj M).IsFiniteType := SheafOfModules.pullback_isFiniteType e.inv.toLRSHom.toShHom M
  obtain ⟨r, a, ha⟩ := exists_freeMap_isIso_residueField_spec _ (Q.obj M) (e.hom y)
  have eu : P.obj (SheafOfModules.unit (Spec Γ(Y, ⊤)).ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback e.hom).app _).symm ≪≫
      Scheme.Modules.restrictUnitIso e.hom
  have ef : P.obj (∐ fun _ : Fin r => SheafOfModules.unit (Spec Γ(Y, ⊤)).ringCatSheaf) ≅
      ∐ fun _ : Fin r => SheafOfModules.unit Y.ringCatSheaf :=
    PreservesCoproduct.iso P (fun _ : Fin r => SheafOfModules.unit (Spec Γ(Y, ⊤)).ringCatSheaf) ≪≫
      Sigma.mapIso fun _ ↦ eu
  have ec : P.obj (Q.obj M) ≅ M :=
    (Scheme.Modules.pullbackComp e.hom e.inv).app M ≪≫
      (Scheme.Modules.pullbackCongr e.hom_inv_id).app M ≪≫ (Scheme.Modules.pullbackId Y).app M
  refine ⟨r, ef.inv ≫ P.map a ≫ ec.hom, ?_⟩
  set T := Scheme.Modules.pullback (Y.fromSpecResidueField y) with hT
  have hPa : IsIso (T.map (P.map a)) :=
    (NatIso.isIso_map_iff
      (Scheme.Modules.pullbackComp (Y.fromSpecResidueField y) e.hom) a).mpr (by
        rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        exact isIso_pullback_map_comp _ _ a ha)
  have hef : IsIso (T.map ef.inv) := inferInstance
  have hec : IsIso (T.map ec.hom) := inferInstance
  exact T.isIso_map_comp _ _ hef (T.isIso_map_comp _ _ hPa hec)

/-! ### The free map of a one-step dévissage -/

/-- The direct image of the module of a one-step dévissage on the smooth scheme is of finite type.
-/
lemma OneStepDevissage.isFiniteType_pushforward {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    {s : S}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissage f F s) :
    ((Scheme.Modules.pushforward D.π).obj D.G).IsFiniteType :=
  DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isFiniteType_pushforward_of_isFinite D.π D.G

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S) [LocallyOfFiniteType f]
  [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissage f F s) (ξ : D.g.fiber s)

/-- If a point of the fibre of `g` is not in the support of a module of finite type on `Y`, then the
support on the fibre has smaller dimension than the fibre. -/
private theorem topologicalKrullDim_supp_pullback_fiberι_lt (N : D.Y.Modules) [N.IsFiniteType]
    (hmiss : ξ ∉ SheafOfModules.supp ((Scheme.Modules.pullback (D.g.fiberι s)).obj N)) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (D.g.fiberι s)).obj N)) <
      topologicalKrullDim (D.g.fiber s) := by
  have : IsAffine S := D.affine_S
  have : IsAffineHom D.g := isAffineHom_of_isAffine D.g
  have : IsAffine (D.g.fiber s) := isAffine_of_isAffineHom (D.g.fiberToSpecResidueField s)
  have : ((Scheme.Modules.pullback (D.g.fiberι s)).obj N).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (D.g.fiberι s).toLRSHom.toShHom N
  exact topologicalKrullDim_supp_lt_of_notMem (topologicalKrullDim_fiber_ne_top D.g s) _ hmiss

/-- The rank of a free module with a map to `π_* G` that is an isomorphism over the residue field of
the image of `ξ` in `Y` is positive. -/
private lemma pos_of_isIso_residueField {r : ℕ}
    (α : (∐ fun _ : Fin r ↦ SheafOfModules.unit D.Y.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward D.π).obj D.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.Y.fromSpecResidueField (D.g.fiberι s ξ))).map α)) :
    0 < r := by
  have : IsAffine X := D.affine_X
  have : IsAffine S := D.affine_S
  have := D.isFiniteType_pushforward
  refine Nat.pos_of_ne_zero fun hr ↦ ?_
  subst hr
  have h₀ : IsZero (∐ fun _ : Fin 0 ↦ SheafOfModules.unit D.Y.ringCatSheaf) :=
    (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun i ↦ Fin.elim0 i)
  have hy : ξ ∉ SheafOfModules.supp ((Scheme.Modules.pullback (D.g.fiberι s)).obj
      ((Scheme.Modules.pushforward D.π).obj D.G)) := by
    rw [DCAG.Modules.supp_pullback]
    exact notMem_supp_of_isZero_pullback _ _ ((Functor.map_isZero (Scheme.Modules.pullback
      (D.Y.fromSpecResidueField (D.g.fiberι s ξ))) h₀).of_iso (asIso
        ((Scheme.Modules.pullback (D.Y.fromSpecResidueField (D.g.fiberι s ξ))).map α)).symm)
  have h := topologicalKrullDim_supp_pullback_fiberι_lt f F s D ξ _ hy
  rw [D.fiber_dimension s,
    SheafOfModules.supp_eq_of_iso ((Scheme.Modules.pullback (f.fiberι s)).mapIso D.module_iso),
    ← topologicalKrullDim_supp_pullback_fiberι_eq f D.g D.i D.π D.over_base D.G s] at h
  exact h.false

/-- For a point `ξ` of the fibre of `g` over `s` there is a map from a free `𝒪_Y`-module of finite
positive rank to `π_* G` that is an isomorphism over the residue field of the image of `ξ` in `Y`.
-/
@[stacks 05HF "existence of the generically invertible map"]
theorem exists_freeMap_isIso_genericFiber :
    ∃ (r : ℕ) (_ : 0 < r)
      (α : SheafOfModules.free (R := D.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
        (Scheme.Modules.pushforward D.π).obj D.G),
      IsIso ((Scheme.Modules.pullback
        (D.Y.fromSpecResidueField (D.g.fiberι s ξ))).map α) := by
  have := D.isFiniteType_pushforward
  obtain ⟨r, α, hα⟩ := exists_freeMap_isIso_residueField ((Scheme.Modules.pushforward D.π).obj D.G)
    (D.g.fiberι s ξ)
  exact ⟨r, pos_of_isIso_residueField f F s D ξ α hα, (freeULiftIso (X := D.Y) (Fin r)).hom ≫ α,
    Functor.isIso_map_comp _ _ _ ((Scheme.Modules.pullback
      (D.Y.fromSpecResidueField (D.g.fiberι s ξ))).mapIso (freeULiftIso (Fin r))).isIso_hom hα⟩

/-- If a map to `π_* G` is an isomorphism over the residue field of the image in `Y` of a point of
the fibre of `g` over `s`, then the support of its cokernel on the fibre over `s` has smaller
dimension than the support of `F` on the fibre over `s`. -/
@[stacks 05HF "dimension of the cokernel support"]
theorem dim_support_cokernel_fiber_lt {P : D.Y.Modules}
    (α : P ⟶ (Scheme.Modules.pushforward D.π).obj D.G)
    (hα : IsIso ((Scheme.Modules.pullback
      (D.Y.fromSpecResidueField (D.g.fiberι s ξ))).map α)) :
    topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (D.g.fiberι s)).obj (cokernel α))) <
      topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F)) := by
  have := D.isFiniteType_pushforward
  have : Epi (C := SheafOfModules D.Y.ringCatSheaf) (X := (Scheme.Modules.pushforward D.π).obj D.G)
      (Y := cokernel α) (cokernel.π α) := coequalizer.π_epi
  have : (cokernel α).IsFiniteType := DCAG.SheafOfModules.isFiniteType_of_epi'
    (M := (Scheme.Modules.pushforward D.π).obj D.G) (N := cokernel α) (cokernel.π α)
  rw [← D.fiber_dimension s]
  refine topologicalKrullDim_supp_pullback_fiberι_lt f F s D ξ _ ?_
  rw [DCAG.Modules.supp_pullback]
  exact notMem_supp_cokernel_of_isIso α _ hα

end AlgebraicGeometry

end
