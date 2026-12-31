/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FinitePresentationFromDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocus
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
import Preliminaries.MoreOnAlgebra.Flat.Finiteness

/-!
# Finite presentation from a dense open

Let $U$ be a retrocompact and scheme-theoretically dense open of a scheme $S$. A quasi-coherent
module of finite type that is flat over $S$ is of finite presentation if it is so over $U$. A flat
morphism locally of finite type to $S$ is locally of finite presentation if it is so over $U$.

## Main results

*
  `FinitePresentationFromDenseOpen.isFinitePresentation_of_isFlatOver_of_retrocompact_dense_open`
*
  `FinitePresentationFromDenseOpen.locallyOfFinitePresentation_of_flat_of_retrocompact_dense_open`

## References

* [Stacks Project, Tag 081N](https://stacks.math.columbia.edu/tag/081N)
* [Stacks Project, Tag 081P](https://stacks.math.columbia.edu/tag/081P)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.FinitePresentationFromDenseOpen

universe u

attribute [local instance] IsAffineOpen.isOpenImmersion_fromSpec

/-- Let the localizations of `R` at finitely many `a i` be jointly injective and let `L` be a
submodule of the kernel of `f : Sᵏ → M` into which powers of each `a i` carry every element of the
kernel. If the localization of `Sᵏ ⧸ L` away from `g` is flat over `R`, then the localization of
`Sᵏ ⧸ L → M` away from `g` is injective. -/
private theorem localized_liftQ_injective_of_detecting
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
    {ι : Type*} [Finite ι] {k : ℕ} (a : ι → R)
    (ha : Function.Injective fun r : R ↦ fun i : ι ↦ algebraMap R (Localization.Away (a i)) r)
    (f : (Fin k → S) →ₗ[S] M) (L : Submodule S (Fin k → S)) (hL : L ≤ LinearMap.ker f)
    (hden : ∀ i, ∀ x ∈ LinearMap.ker f, ∃ m : ℕ, algebraMap R S (a i) ^ m • x ∈ L)
    (g : S) [Module.Flat R (LocalizedModule.Away g ((Fin k → S) ⧸ L))] :
    Function.Injective (LocalizedModule.map (Submonoid.powers g) (L.liftQ f hL)) := by
  apply Submodule.localized_liftQ_injective (Submonoid.powers g) f L hL
  intro x hx
  apply Module.eq_zero_of_forall_exists_smul_eq_zero_of_flat
    (fun i : ι ↦ Submonoid.powers (a i)) ha
  intro i
  obtain ⟨m, hm⟩ := hden i x hx
  refine ⟨⟨a i ^ m, ⟨m, rfl⟩⟩, ?_⟩
  rw [← algebraMap_smul S (a i ^ m), map_pow, LocalizedModule.smul'_mk, ← map_smul,
    show L.mkQ (algebraMap R S (a i) ^ m • x) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hm]
  exact LocalizedModule.zero_mk _

/-- Let `f : Sᵏ → M` be surjective and suppose that the localizations of `M` at finitely many
submonoids are of finite presentation. There is a finitely generated submodule `L` of the kernel
such that every element of the kernel is carried into `L` by an element of each submonoid. -/
private theorem exists_fg_le_ker_forall_smul_mem {S M ι : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Finite ι] {k : ℕ} (T : ι → Submonoid S) (f : (Fin k → S) →ₗ[S] M)
    (hf : Function.Surjective f)
    (hfp : ∀ i, Module.FinitePresentation (Localization (T i)) (LocalizedModule (T i) M)) :
    ∃ L ≤ LinearMap.ker f, L.FG ∧
      ∀ i, ∀ x ∈ LinearMap.ker f, ∃ t : T i, (t : S) • x ∈ L := by
  obtain ⟨L, hL, hLfg, hLeq⟩ := Submodule.exists_fg_le_forall_localized_eq T (LinearMap.ker f)
    fun i ↦ have := hfp i; Submodule.fg_localized_ker (T i) f hf
  exact ⟨L, hL, hLfg, fun i _ hx ↦
    Submodule.exists_smul_mem_of_localized_le (T i) (le_of_eq (hLeq i).symm) hx⟩

/-- If the localizations of `M` at the powers of `a i` for all `i` and at `q` are of finite
presentation and `M_q` is flat over `R`, then the localization of `M` away from some `g ∉ q` is of
finite presentation. -/
private theorem exists_away_finitePresentation_of_dense_localizations
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M] [Module.Finite S M]
    {ι : Type*} [Finite ι] (a : ι → R)
    (ha : Function.Injective fun r : R ↦ fun i : ι ↦ algebraMap R (Localization.Away (a i)) r)
    (hfp : ∀ i, Module.FinitePresentation (Localization.Away (algebraMap R S (a i)))
      (LocalizedModule.Away (algebraMap R S (a i)) M))
    (q : PrimeSpectrum S)
    (hqfp : Module.FinitePresentation (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal M))
    (hqflat : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    ∃ g ∉ q.asIdeal, Module.FinitePresentation (Localization.Away g)
      (LocalizedModule.Away g M) := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' S M
  let T : Option ι → Submonoid S :=
    fun i ↦ i.elim q.asIdeal.primeCompl fun j ↦ Submonoid.powers (algebraMap R S (a j))
  obtain ⟨L, hL, hLfg, hden⟩ := exists_fg_le_ker_forall_smul_mem T f hf
    (Option.rec hqfp hfp)
  have : Module.FinitePresentation S ((Fin k → S) ⧸ L) :=
    Module.finitePresentation_of_surjective L.mkQ L.mkQ_surjective
      (by simpa only [Submodule.ker_mkQ] using hLfg)
  let f' := L.liftQ f hL
  have hf' : Function.Surjective f' := fun m ↦ (hf m).imp' L.mkQ fun _ h ↦ h
  have hqi : Function.Injective (LocalizedModule.map q.asIdeal.primeCompl f') := by
    refine Submodule.localized_liftQ_injective q.asIdeal.primeCompl f L hL fun x hx ↦ ?_
    obtain ⟨t, ht⟩ := hden none x hx
    exact (IsLocalizedModule.eq_zero_iff q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl ((Fin k → S) ⧸ L))).mpr
      ⟨t, (Submodule.Quotient.mk_eq_zero L).mpr ht⟩
  have hflatq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal ((Fin k → S) ⧸ L)) :=
    Module.Flat.of_linearEquiv ((LinearEquiv.ofBijective
      (LocalizedModule.map q.asIdeal.primeCompl f')
      ⟨hqi, LocalizedModule.map_surjective q.asIdeal.primeCompl f' hf'⟩).restrictScalars R)
  obtain ⟨g, hg, hflatg⟩ := Module.exists_away_flat_of_flat_atPrime (R := R) q hflatq
  have hgi : Function.Injective (LocalizedModule.map (Submonoid.powers g) f') :=
    localized_liftQ_injective_of_detecting a ha f L hL (fun i x hx ↦
      have ⟨⟨_, m, rfl⟩, ht⟩ := hden (some i) x hx
      ⟨m, ht⟩) g
  exact ⟨g, hg, Module.FinitePresentation.of_equiv (LinearEquiv.ofBijective
    (LocalizedModule.map (Submonoid.powers g) f')
    ⟨hgi, LocalizedModule.map_surjective (Submonoid.powers g) f' hf'⟩)⟩

/-- Let `S` be an `R`-algebra of finite presentation and let the localizations of `R` at finitely
many `a i` be jointly injective. A finite `S`-module that is of finite presentation away from each
`a i`, and whose localizations at the primes of `S` are of finite presentation and flat over `R`, is
of finite presentation. -/
private theorem finitePresentation_of_dense_localizations
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M] [Module.Finite S M]
    {ι : Type*} [Finite ι] (a : ι → R)
    (ha : Function.Injective fun r : R ↦ fun i : ι ↦ algebraMap R (Localization.Away (a i)) r)
    (hfp : ∀ i, Module.FinitePresentation (Localization.Away (algebraMap R S (a i)))
      (LocalizedModule.Away (algebraMap R S (a i)) M))
    (hqfp : ∀ q : PrimeSpectrum S,
      Module.FinitePresentation (Localization.AtPrime q.asIdeal)
        (LocalizedModule.AtPrime q.asIdeal M))
    (hqflat : ∀ q : PrimeSpectrum S,
      Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    Module.FinitePresentation S M := by
  let t : Set S := {g | Module.FinitePresentation (Localization.Away g)
    (LocalizedModule.Away g M)}
  have ht : Ideal.span t = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal (Ideal.span t) hne
    obtain ⟨g, hgq, hfg⟩ := exists_away_finitePresentation_of_dense_localizations
      a ha hfp ⟨q, hq.isPrime⟩ (hqfp ⟨q, hq.isPrime⟩) (hqflat ⟨q, hq.isPrime⟩)
    exact hgq (hle (Ideal.subset_span hfg))
  exact Module.FinitePresentation.of_localizationSpan t ht (fun g => g.property)

/-- A quasi-coherent module on `Spec R` is of finite presentation if and only if its module of
global sections is. -/
private theorem isFinitePresentation_iff_globalSections {R : CommRingCat.{u}}
    (F : (Spec R).Modules) [F.IsQuasicoherent] :
    SheafOfModules.IsFinitePresentation.{u, u, u} F ↔ Module.FinitePresentation R Γ(F, ⊤) :=
  have := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  let e := asIso F.fromTildeΓ
  ((SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_iff_of_iso e).symm.trans
      (AlgebraicGeometry.tilde_isFinitePresentation_iff (ModuleCat.of R Γ(F, ⊤)))

/-- The pullback along an open immersion is of finite presentation if and only if the restriction
is. -/
private theorem isFinitePresentation_pullback_iff_restrict
    {X Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] (F : X.Modules) :
    ((Scheme.Modules.pullback i).obj F).IsFinitePresentation ↔
      (F.restrict i).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_iff_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback i).app F).symm

/-- If the pullback of `F` along `i` is of finite presentation, then so is its restriction to an
open that factors through `i`. -/
private theorem finitePresentation_restrict_factor
    {X Y Z T : Scheme.{u}} (F : X.Modules) (i : Y ⟶ X) [IsOpenImmersion i]
    (k : Z ⟶ Y) [IsOpenImmersion k] (j : T ⟶ X) [IsOpenImmersion j]
    (d : Z ⟶ T) [IsOpenImmersion d] (h : k ≫ i = d ≫ j)
    (hfp : ((Scheme.Modules.pullback i).obj F).IsFinitePresentation) :
    ((F.restrict j).restrict d).IsFinitePresentation := by
  have hI := (isFinitePresentation_pullback_iff_restrict i F).1 hfp
  let e : (F.restrict i).restrict k ≅ (F.restrict j).restrict d :=
    ((Scheme.Modules.restrictFunctorComp k i).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr h).app F ≪≫
        (Scheme.Modules.restrictFunctorComp d j).app F
  exact (SheafOfModules.isFinitePresentation Z.ringCatSheaf).prop_of_iso e
    (AlgebraicGeometry.finitePresentation_restrict k (F.restrict i))

/-- If a localization of `M` is of finite presentation over a localization of `P`, then so is
`LocalizedModule T M`. -/
private theorem finitePresentation_localizedModule_of_sections
    {P A M N : Type*} [CommRing P] [CommRing A] [Algebra P A]
    [AddCommGroup M] [Module P M] [AddCommGroup N] [Module P N]
    [Module A N] (hsc : IsScalarTower P A N)
    (T : Submonoid P) [IsLocalization T A]
    (f : M →ₗ[P] N) (hf : IsLocalizedModule T f)
    [Module.FinitePresentation A N] :
    Module.FinitePresentation (Localization T) (LocalizedModule T M) := by
  let e := IsLocalization.algEquiv T (Localization T) A
  let : Algebra (Localization T) A := e.toRingHom.toAlgebra
  let : Module (Localization T) N := Module.compHom N e.toRingHom
  have : IsScalarTower (Localization T) A N :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower P (Localization T) N :=
    IsScalarTower.of_algebraMap_smul fun r m => by
      change e (algebraMap P (Localization T) r) • m = r • m
      rw [e.commutes, algebraMap_smul]
  have : Module.FinitePresentation (Localization T) A :=
    Module.FinitePresentation.of_equiv
      (LinearEquiv.ofBijective (Algebra.linearMap (Localization T) A) e.bijective)
  have : Module.FinitePresentation (Localization T) N :=
    Module.FinitePresentation.trans (Localization T) N A
  exact Module.FinitePresentation.of_equiv
    ((IsLocalizedModule.iso T f).extendScalarsOfIsLocalization T (Localization T)).symm

/-- If the stalk of a quasi-coherent module on `Spec B` at `q` is of finite presentation, then so is
the localization of its global sections at `q`. -/
private theorem finitePresentation_localizedSectionsAtPrime
    {B : CommRingCat.{u}} (F : (Spec B).Modules) [F.IsQuasicoherent]
    (q : Spec B)
    (hfp : letI : q.asIdeal.IsPrime := q.2
      letI : Module ((Spec B).presheaf.stalk q) (F.presheaf.stalk q) :=
        AlgebraicGeometry.Scheme.Modules.moduleStalkPresheaf F q
      Module.FinitePresentation ((Spec B).presheaf.stalk q)
      (F.presheaf.stalk q)) :
    letI : q.asIdeal.IsPrime := q.2
    Module.FinitePresentation (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal
        (AlgebraicGeometry.moduleSpecΓFunctor.obj F)) := by
  let M := moduleSpecΓFunctor.obj F
  let G := tilde M
  have := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  let : Algebra B ((Spec B).presheaf.stalk q) := StructureSheaf.stalkAlgebra B q
  let : IsLocalization.AtPrime ((Spec B).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B q
  let : Module ((Spec B).presheaf.stalk q) (G.presheaf.stalk q) :=
    Scheme.Modules.moduleStalkPresheaf G q
  let : Module ((Spec B).presheaf.stalk q) (F.presheaf.stalk q) :=
    Scheme.Modules.moduleStalkPresheaf F q
  have := hfp
  have : Module.FinitePresentation ((Spec B).presheaf.stalk q) (G.presheaf.stalk q) :=
    Module.FinitePresentation.of_equiv (DCAG.ModuleStalk.equivOfIso (asIso F.fromTildeΓ) q).symm
  let : Module B (G.presheaf.stalk q) := tilde.instModuleCarrierCarrierStalkAbPresheaf M q
  let f : M →ₗ[B] G.presheaf.stalk q := (tilde.toStalk M q).hom
  have : IsScalarTower B ((Spec B).presheaf.stalk q) (G.presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact finitePresentation_localizedModule_of_sections this q.asIdeal.primeCompl f
    (tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
      M q)

/-- The inclusion of a scheme-theoretically dense open is scheme-theoretically dominant. -/
private theorem schemeTheoreticallyDominant_of_dense_open
    {S : Scheme.{u}} (U : S.Opens)
    (hUdense : AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense U) :
    IsSchemeTheoreticallyDominant U.ι := by
  let V : S.Opens := ⊤
  let e : (V.ι ⁻¹ᵁ U).toScheme ≅ U := Scheme.Opens.isoOfLE le_top
  have hcomp : IsSchemeTheoreticallyDominant (e.hom ≫ U.ι) := by
    rw [Scheme.Opens.isoOfLE_hom_ι]
    have : MorphismProperty.IsStableUnderComposition
        (@IsSchemeTheoreticallyDominant) :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : IsIso V.ι := (S.topIso).isIso_hom
    exact MorphismProperty.comp_mem _ _ _ (hUdense V) inferInstance
  have hker := IsSchemeTheoreticallyDominant.ker_eq_bot (e.hom ≫ U.ι)
  rw [Scheme.Hom.ker_comp_of_isIso] at hker
  exact (isSchemeTheoreticallyDominant_iff U.ι).2 hker

/-- If a quasi-coherent module on `Spec B` is of finite presentation on `D(b)`, then so is the
localization of its global sections away from `b`. -/
private theorem finitePresentation_localized_of_restrict
    {B : CommRingCat.{u}} (F : (Spec B).Modules) [F.IsQuasicoherent]
    (b : B)
    (hfp : letI : IsOpenImmersion (IsAffineOpen.Spec_basicOpen b).fromSpec :=
      (IsAffineOpen.Spec_basicOpen b).isOpenImmersion_fromSpec
      (F.restrict (IsAffineOpen.Spec_basicOpen b).fromSpec).IsFinitePresentation) :
    Module.FinitePresentation (Localization.Away b)
      (LocalizedModule.Away b (moduleSpecΓFunctor.obj F)) := by
  let D : (Spec B).affineOpens := ⟨PrimeSpectrum.basicOpen b, IsAffineOpen.Spec_basicOpen b⟩
  let : IsOpenImmersion D.2.fromSpec := D.2.isOpenImmersion_fromSpec
  let G := F.restrict D.2.fromSpec
  have : Module.FinitePresentation Γ(Spec B, D.1) Γ(G, ⊤) :=
    (isFinitePresentation_iff_globalSections G).mp hfp
  have : Module.FinitePresentation Γ(Spec B, D.1) Γ(F, D.1) :=
    Module.FinitePresentation.of_equiv (affineSectionsLinearEquiv F D.2)
  let : Algebra B Γ(Spec B, D.1) := by
    change Algebra B ((Spec.structureSheaf B).obj.obj (.op D.1))
    exact StructureSheaf.openAlgebra B _
  let : IsLocalization.Away b Γ(Spec B, D.1) := by
    change IsLocalization.Away b ((Spec.structureSheaf B).obj.obj (.op (PrimeSpectrum.basicOpen b)))
    exact StructureSheaf.IsLocalization.to_basicOpen B b
  exact finitePresentation_localizedModule_of_sections
    (A := Γ(Spec B, D.1)) (M := Γ(F, ⊤)) (N := Γ(F, D.1))
    (IsScalarTower.of_compHom B Γ(Spec B, D.1) Γ(F, D.1)) (Submonoid.powers b)
    ((modulesSpecToSheaf.obj F).obj.map D.1.leTop.op).hom
    ((isIso_fromTildeΓ_iff_isLocalizing F).mp inferInstance b)

/-- If the opens `D(a i)` cover a quasi-compact and scheme-theoretically dense open of `Spec R`,
then the localizations of `R` at the `a i` are jointly injective. -/
private theorem dense_localizations_injective
    {R : CommRingCat.{u}} (D : (Spec R).Opens)
    [IsSchemeTheoreticallyDominant D.ι] [QuasiCompact D.ι]
    {ι : Type*} (a : ι → R) (ha : D = ⨆ i, PrimeSpectrum.basicOpen (a i)) :
    Function.Injective (fun r : R ↦ fun i : ι ↦
      algebraMap R (Localization.Away (a i)) r) := by
  intro r s hrs
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
  apply D.ι.app_injective ⊤
  apply (Spec R).IsSheaf.section_ext
  intro x hx
  have hxD : x ∈ D := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact z.2
  rw [ha] at hxD
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxD
  have hle : PrimeSpectrum.basicOpen (a i) ≤ D.ι ''ᵁ D.ι ⁻¹ᵁ ⊤ := by
    simpa using (ha ▸ le_iSup (fun i ↦ PrimeSpectrum.basicOpen (a i)) i)
  refine ⟨PrimeSpectrum.basicOpen (a i), hle, hi, ?_⟩
  let : Algebra R Γ(Spec R, PrimeSpectrum.basicOpen (a i)) := by
    change Algebra R ((Spec.structureSheaf R).obj.obj _)
    exact StructureSheaf.openAlgebra R _
  let : IsLocalization.Away (a i) Γ(Spec R, PrimeSpectrum.basicOpen (a i)) :=
    StructureSheaf.IsLocalization.to_basicOpen R (a i)
  have heq : algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen (a i)) r =
      algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen (a i)) s := by
    simpa using congrArg
      (IsLocalization.algEquiv (Submonoid.powers (a i))
        (Localization.Away (a i)) Γ(Spec R, PrimeSpectrum.basicOpen (a i)))
      (congrFun hrs i)
  convert! heq using 1

/-- The inverse image of a retrocompact open along an open immersion is retrocompact. -/
private theorem isRetrocompact_preimage_of_isOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {U : Y.Opens} (h : IsRetrocompact (U : Set Y)) :
    IsRetrocompact ((j ⁻¹ᵁ U : X.Opens) : Set X) :=
  IsRetrocompact.preimage_of_isOpenEmbedding (f := j.base) j.isOpenEmbedding h

/-- The inclusion of a retrocompact open is quasi-compact. -/
private theorem quasiCompact_ι_of_isRetrocompact {X : Scheme.{u}} (U : X.Opens)
    (h : IsRetrocompact (U : Set X)) : QuasiCompact U.ι :=
  quasiCompact_iff_isSpectralMap.mpr (IsRetrocompact_iff_isSpectralMap_subtypeVal.mp h)

/-- The inverse image of a retrocompact and scheme-theoretically dense open of `S` in the spectrum
of the ring of an affine open is a finite union of opens `D(a i)` such that the localizations at the
`a i` are jointly injective. -/
private theorem exists_basicOpen_cover_injective {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense U) :
    ∃ (ι : Type u) (_ : Finite ι) (a : ι → Γ(S, V)),
      hV.fromSpec ⁻¹ᵁ U = ⨆ i, PrimeSpectrum.basicOpen (a i) ∧
        Function.Injective fun r : Γ(S, V) ↦ fun i : ι ↦
          algebraMap Γ(S, V) (Localization.Away (a i)) r := by
  let : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let D := hV.fromSpec ⁻¹ᵁ U
  have hDretro : IsRetrocompact (D : Set (Spec Γ(S, V))) :=
    isRetrocompact_preimage_of_isOpenImmersion hV.fromSpec hUretro
  have hDc : IsCompact (D : Set (Spec Γ(S, V))) := by
    simpa using hDretro isCompact_univ isOpen_univ
  have := quasiCompact_ι_of_isRetrocompact U hUretro
  have := quasiCompact_ι_of_isRetrocompact D hDretro
  have : IsSchemeTheoreticallyDominant U.ι := schemeTheoreticallyDominant_of_dense_open U hUdense
  have : IsSchemeTheoreticallyDominant D.ι :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict hV.fromSpec U)
  obtain ⟨ι, hι, a, ha⟩ := PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact D hDc
  exact ⟨ι, hι, a, ha, dense_localizations_injective D a ha⟩

/-- If the image of `d` lies in the inverse image of `U`, then the image of `d ≫ j` lies in the
inverse image of `U` under `f`. -/
private lemma range_comp_subset_range_ι {X Y Z S : Scheme.{u}} {f : X ⟶ S} {U : S.Opens}
    {j : Y ⟶ X} {d : Z ⟶ Y} (h : Set.range d ⊆ ((j ≫ f) ⁻¹ᵁ U : Set Y)) :
    Set.range (d ≫ j) ⊆ Set.range (f ⁻¹ᵁ U).ι := by
  rintro _ ⟨q, rfl⟩
  exact ⟨⟨(d ≫ j) q, h ⟨q, rfl⟩⟩, rfl⟩

/-- The first main theorem for the spectrum of an algebra of finite presentation over the ring of an
affine open. -/
private theorem finitePresentation_affine_source
    {B : CommRingCat.{u}} {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (φ : Γ(S, V) ⟶ B)
    (hφ : φ.hom.FinitePresentation)
    (F : (Spec B).Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    [LocallyOfFinitePresentation (Spec.map φ ≫ hV.fromSpec)]
    (hflat : AlgebraicGeometry.IsFlatOver (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F)
    (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense U)
    (hfp : ∀ b : B, PrimeSpectrum.basicOpen b ≤ (Spec.map φ ≫ hV.fromSpec) ⁻¹ᵁ U →
      letI : IsOpenImmersion (IsAffineOpen.Spec_basicOpen b).fromSpec :=
        (IsAffineOpen.Spec_basicOpen b).isOpenImmersion_fromSpec
      (F.restrict (IsAffineOpen.Spec_basicOpen b).fromSpec).IsFinitePresentation) :
    F.IsFinitePresentation := by
  obtain ⟨ι, _, a, ha, hinj⟩ := exists_basicOpen_cover_injective hV U hUretro hUdense
  let : Algebra Γ(S, V) B := φ.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(S, V) B := hφ
  let M := moduleSpecΓFunctor.obj F
  let : Module Γ(S, V) M := Module.compHom M φ.hom
  have : IsScalarTower Γ(S, V) B M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite B M := moduleFinite_of_isFiniteType_qc B F
  have hmfp : Module.FinitePresentation B M := by
    apply finitePresentation_of_dense_localizations a hinj
    · intro i
      apply finitePresentation_localized_of_restrict F (φ.hom (a i))
      apply hfp
      intro x hx
      change PrimeSpectrum.comap φ.hom x ∈ hV.fromSpec ⁻¹ᵁ U
      rw [ha]
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx⟩
    · exact fun q ↦ finitePresentation_localizedSectionsAtPrime F q
        (DCAG.Flatness.finitePresentation_stalk_of_isFlatOverAt
          (Spec.map φ ≫ hV.fromSpec) F q (hflat q))
    · exact fun q ↦ (isFlatOverAt_spec_iff_flat_localizedModule hV φ F q).mp (hflat q)
  exact (isFinitePresentation_iff_globalSections F).mpr hmfp

/-- The first main theorem on an affine open of `X` over an affine open of `S`. -/
private theorem finitePresentation_affine_chart
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    [LocallyOfFinitePresentation f] [F.IsFiniteType]
    (hflat : AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F)
    (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense U)
    (hfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (V : S.affineOpens) (W : X.affineOpens) (hle : W.1 ≤ f ⁻¹ᵁ V.1) :
    (letI : IsOpenImmersion W.2.fromSpec := W.2.isOpenImmersion_fromSpec;
      (F.restrict W.2.fromSpec).IsFinitePresentation) := by
  let : IsOpenImmersion W.2.fromSpec := W.2.isOpenImmersion_fromSpec
  let j := W.2.fromSpec
  let G := F.restrict j
  let φ := f.appLE V.1 W.1 hle
  have he : Spec.map φ ≫ V.2.fromSpec = j ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f V.2 W.2 hle
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j F
  have : G.IsFiniteType := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict j F
  have : LocallyOfFinitePresentation (Spec.map φ ≫ V.2.fromSpec) := by
    rw [he]
    infer_instance
  have hflatG : AlgebraicGeometry.IsFlatOver
      (Spec.map φ ≫ V.2.fromSpec).toLRSHom.toShHom G := by
    rw [he]
    exact fun q ↦ (isFlatOverAt_restrict_iff j f F q).mpr (hflat (j q))
  apply finitePresentation_affine_source V.2 φ
    (f.finitePresentation_appLE V.2 W.2 hle) G hflatG U hUretro hUdense
  intro b hb
  let d := (IsAffineOpen.Spec_basicOpen b).fromSpec
  have hrange : Set.range (d ≫ j) ⊆ Set.range (f ⁻¹ᵁ U).ι := range_comp_subset_range_ι
    (he ▸ (le_of_eq (IsAffineOpen.Spec_basicOpen b).range_fromSpec).trans hb)
  let k := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι (d ≫ j) hrange
  let : IsOpenImmersion d := (IsAffineOpen.Spec_basicOpen b).isOpenImmersion_fromSpec
  exact finitePresentation_restrict_factor F (f ⁻¹ᵁ U).ι k j d
    (IsOpenImmersion.lift_fac _ _ hrange) hfp

/-- Let `f : X ⟶ S` be locally of finite presentation, let `F` be a quasi-coherent module of finite
type on `X` that is flat over `S` and let `U` be a retrocompact and scheme-theoretically dense open
of `S`. If `F` is of finite presentation over `U`, then `F` is of finite presentation. -/
@[stacks 081N]
theorem isFinitePresentation_of_isFlatOver_of_retrocompact_dense_open
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    [LocallyOfFinitePresentation f] [F.IsFiniteType]
    (hflat : AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F)
    (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense U)
    (hfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation) :
    F.IsFinitePresentation := by
  classical
  have hcharts (x : X) : ∃ (V : S.affineOpens) (W : X.affineOpens),
      x ∈ W.1 ∧ W.1 ≤ f ⁻¹ᵁ V.1 := by
    obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f x ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ f ⁻¹ᵁ V from hxV)
    exact ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, hWV⟩
  choose V W hxW hWV using hcharts
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X
    (fun x ↦ Spec Γ(X, (W x).1)) (fun x ↦ (W x).2.fromSpec)
    (fun x ↦ ⟨x, show x ∈ Set.range (W x).2.fromSpec by
      rw [(W x).2.range_fromSpec]
      exact hxW x⟩)
    (fun x ↦ (W x).2.isOpenImmersion_fromSpec)
  apply AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover F
    (𝒰.weaken Scheme.zariskiPrecoverage_le_fpqcPrecoverage)
  intro x
  let : IsOpenImmersion (W x).2.fromSpec := (W x).2.isOpenImmersion_fromSpec
  exact (isFinitePresentation_pullback_iff_restrict (W x).2.fromSpec F).2
    (finitePresentation_affine_chart f F hflat U hUretro hUdense hfp (V x) (W x) (hWV x))

section Morphism

open CategoryTheory.Limits RingedSpaceModuleAdjunction

/-- The intersection of a retrocompact and scheme-theoretically dense open with an open subscheme is
scheme-theoretically dense in it. -/
private theorem isSchemeTheoreticallyDense_preimage_ι
    {S : Scheme.{u}} (U V : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : Scheme.Opens.IsSchemeTheoreticallyDense U) :
    Scheme.Opens.IsSchemeTheoreticallyDense (V.ι ⁻¹ᵁ U) := by
  set D : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  have hDretro : IsRetrocompact (D : Set V.toScheme) :=
    isRetrocompact_preimage_of_isOpenImmersion V.ι hUretro
  have := quasiCompact_ι_of_isRetrocompact D hDretro
  have : IsSchemeTheoreticallyDominant D.ι := hUdense V
  intro W
  have hdom : IsSchemeTheoreticallyDominant (D.ι ∣_ W) :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict D.ι W).flip
  let e := Scheme.restrictRestrictComm V.toScheme D W
  have he : e.hom ≫ (W.ι ⁻¹ᵁ D).ι = D.ι ∣_ W := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, morphismRestrict_ι]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have : IsSchemeTheoreticallyDominant (e.hom ≫ (W.ι ⁻¹ᵁ D).ι) := he ▸ hdom
  simpa only [Iso.inv_hom_id_assoc] using
    (inferInstance : IsSchemeTheoreticallyDominant (e.inv ≫ e.hom ≫ (W.ι ⁻¹ᵁ D).ι))

/-- If `f` is locally of finite presentation over `U`, then it is so over `U ∩ W`. -/
private theorem locallyOfFinitePresentation_restrict_inter
    {X S : Scheme.{u}} (f : X ⟶ S) (U W : S.Opens)
    [LocallyOfFinitePresentation (f ∣_ U)] :
    LocallyOfFinitePresentation (f ∣_ W ∣_ (W.ι ⁻¹ᵁ U)) := by
  set D : W.toScheme.Opens := W.ι ⁻¹ᵁ U
  set E : U.toScheme.Opens := U.ι ⁻¹ᵁ W
  have hDE : W.ι ''ᵁ D = U.ι ''ᵁ E := by
    ext x
    constructor
    · rintro ⟨y, hyD, hyx⟩
      change W.ι y ∈ U at hyD
      exact ⟨⟨W.ι y, hyD⟩, y.property, by simpa using hyx⟩
    · rintro ⟨y, hyE, hyx⟩
      change U.ι y ∈ W at hyE
      exact ⟨⟨U.ι y, hyE⟩, y.property, by simpa using hyx⟩
  have hIso : Arrow.mk (f ∣_ W ∣_ D) ≅ Arrow.mk (f ∣_ U ∣_ E) :=
    morphismRestrictRestrict f W D ≪≫
      (morphismRestrictEq f hDE ≪≫ (morphismRestrictRestrict f U E).symm)
  have : MorphismProperty.RespectsIso
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff
    (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) hIso).mpr inferInstance

open DCAG.AlgebraicGeometry.ClosedImmersionTFAE in
/-- A closed immersion is locally of finite presentation if the direct image of the structure sheaf
is of finite presentation. -/
private theorem locallyOfFinitePresentation_of_isFinitePresentation_pushforward_unit
    {X X' : Scheme.{u}} (i : X ⟶ X') [IsClosedImmersion i]
    (h : ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsFinitePresentation) :
    LocallyOfFinitePresentation i := by
  have hI : (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).IsFiniteType := by
    have hGfp : ((SheafOfModules.pushforward
        (structureSheafHom i.toLRSHom.toShHom)).obj
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace))).IsFinitePresentation := h
    have hEpi := epi_unitToPushforwardObjUnit_of_isClosedImmersion i
    exact DCAG.SheafOfModules.LocalKernel.kernel_isFiniteType_of_epi_from_finiteType
      (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toLRSHom.toShHom))
  exact ((AlgebraicGeometry.finitePresentation_iff_isFiniteType_idealSheaf i).2 hI).1

/-- Let `i : X ⟶ X'` be a closed immersion and let `p : X' ⟶ S` be locally of finite presentation.
If `i ≫ p` is locally of finite presentation over an open `U` of `S`, then the direct image of `𝒪_X`
along `i` is of finite presentation over `U`. -/
private theorem isFinitePresentation_pullback_pushforward_unit {X X' S : Scheme.{u}}
    (i : X ⟶ X') [IsClosedImmersion i] (p : X' ⟶ S) [LocallyOfFinitePresentation p] (U : S.Opens)
    [hloc : LocallyOfFinitePresentation ((i ≫ p) ∣_ U)] :
    ((Scheme.Modules.pullback (p ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit X.ringCatSheaf))).IsFinitePresentation := by
  let V : X'.Opens := p ⁻¹ᵁ U
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : LocallyOfFinitePresentation ((i ∣_ V) ≫ (p ∣_ U)) := by
    rwa [morphismRestrict_comp] at hloc
  have hiV : LocallyOfFinitePresentation (i ∣_ V) :=
    AlgebraicGeometry.locallyOfFinitePresentation_of_comp (i ∣_ V) (p ∣_ U)
  let OXV := (Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).obj OX
  have : OXV.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (i ⁻¹ᵁ V).toScheme.ringCatSheaf).prop_of_iso
      (Scheme.Modules.restrictUnitIso (i ⁻¹ᵁ V).ι).symm inferInstance
  have hpush : ((Scheme.Modules.pushforward (i ∣_ V)).obj OXV).IsFinitePresentation :=
    (AlgebraicGeometry.isFinitePresentation_iff_pushforward_isFinitePresentation
      (i ∣_ V) ⟨hiV, inferInstance, inferInstance⟩ OXV).1 inferInstance
  exact (isFinitePresentation_pullback_iff_restrict V.ι _).2
    ((SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
      ((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso i V).app OX).symm hpush)

/-- The second main theorem for affine schemes. -/
private theorem locallyOfFinitePresentation_of_flat_dense_open_affine
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] [IsAffine S]
    [LocallyOfFiniteType f] [Flat f]
    (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : Scheme.Opens.IsSchemeTheoreticallyDense U)
    [LocallyOfFinitePresentation (f ∣_ U)] :
    LocallyOfFinitePresentation f := by
  obtain ⟨X', p, i, hp, hi, rfl⟩ :=
    AlgebraicGeometry.exists_finitePresentation_isClosedImmersion f
  have : IsClosedImmersion i := hi
  have : LocallyOfFinitePresentation p := hp.1
  set OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  set F : X'.Modules := (Scheme.Modules.pushforward i).obj OX
  have : F.IsFiniteType := (isFiniteType_iff_pushforward_isFiniteType i OX).1 inferInstance
  have hflat : AlgebraicGeometry.IsFlatOver p.toLRSHom.toShHom F :=
    (isFlatOver_pushforward_iff i p OX).mp fun x ↦
      (isFlatOverAt_unit_iff_isFlatAt (i ≫ p) x).2 (Flat.stalkMap (i ≫ p) x)
  have : LocallyOfFinitePresentation i :=
    locallyOfFinitePresentation_of_isFinitePresentation_pushforward_unit i
      (isFinitePresentation_of_isFlatOver_of_retrocompact_dense_open p F hflat U hUretro hUdense
        (isFinitePresentation_pullback_pushforward_unit i p U))
  infer_instance

/-- Let `f : X ⟶ S` be flat and locally of finite type and let `U` be a retrocompact and
scheme-theoretically dense open of `S`. If `f` is locally of finite presentation over `U`, then `f`
is locally of finite presentation. -/
@[stacks 081P]
theorem locallyOfFinitePresentation_of_flat_of_retrocompact_dense_open
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [Flat f]
    (U : S.Opens) (hUretro : IsRetrocompact (U : Set S))
    (hUdense : Scheme.Opens.IsSchemeTheoreticallyDense U)
    [LocallyOfFinitePresentation (f ∣_ U)] :
    LocallyOfFinitePresentation f := by
  rw [locallyOfFinitePresentation_iff]
  intro W hW V hV e
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  set D : W.toScheme.Opens := W.ι ⁻¹ᵁ U
  have hDretro : IsRetrocompact (D : Set W.toScheme) :=
    isRetrocompact_preimage_of_isOpenImmersion W.ι hUretro
  have hDdense : Scheme.Opens.IsSchemeTheoreticallyDense D :=
    isSchemeTheoreticallyDense_preimage_ι U W hUretro hUdense
  have hWD : LocallyOfFinitePresentation (f ∣_ W ∣_ D) :=
    locallyOfFinitePresentation_restrict_inter f U W
  have hfpD : LocallyOfFinitePresentation (f.resLE W V e ∣_ D) := by
    change LocallyOfFinitePresentation ((X.homOfLE e ≫ f ∣_ W) ∣_ D)
    rw [morphismRestrict_comp]
    exact MorphismProperty.comp_mem _ _ _
      (inferInstanceAs (LocallyOfFinitePresentation (X.homOfLE e ∣_ ((f ∣_ W) ⁻¹ᵁ D)))) hWD
  have : LocallyOfFinitePresentation (f.resLE W V e) :=
    locallyOfFinitePresentation_of_flat_dense_open_affine (f.resLE W V e) D hDretro hDdense
  exact (RingHom.finitePresentation_respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso f W V e)).mp (f.resLE W V e).finitePresentation_appTop

end Morphism

end AlgebraicGeometry.FinitePresentationFromDenseOpen
