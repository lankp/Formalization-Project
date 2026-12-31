/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StandardOpenSideCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.AffineOpenLocalization
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.SideCondition
public import SchemeTheory.Schemes.Zariski.StandardOpenCover

/-!
# Relative pseudo-coherence on a standard open covering

## Main definitions

* `AlgebraicGeometry.AffineSpace.algEquivMvPolynomial`: the global sections of an affine space over
  an affine scheme `S` as the polynomial algebra over `Γ(S, ⊤)`.
* `AlgebraicGeometry.Scheme.Modules.PushforwardStructureSheafPseudoCoherentOver`: the pushforwards
  of `𝒪_Y` along the closed immersions of `Y` into affine spaces over `S` are pseudo-coherent.

## Main results

* `AlgebraicGeometry.exists_algHom_specMap_of_isAffine`: a closed immersion of an affine scheme into
  an affine space over an affine base is given by a surjection from a polynomial algebra.
* `AlgebraicGeometry.Scheme.Modules.pushforwardStructureSheafPseudoCoherentOver_basicOpen`: the
  property holds for the standard opens of an affine space.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_standardCover`:
  `m`-pseudo-coherence relative to an affine base can be tested on a standard open covering.

## References

* [Stacks Project, Tag 09VE](https://stacks.math.columbia.edu/tag/09VE)
* [Stacks Project, Tag 09VD](https://stacks.math.columbia.edu/tag/09VD)
* [Stacks Project, Tag 09VC](https://stacks.math.columbia.edu/tag/09VC)
* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
* [Stacks Project, Tag 0679](https://stacks.math.columbia.edu/tag/0679)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect MvPolynomial
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace AffineSpace

/-- The global sections of an affine space over an affine scheme `S` form the polynomial algebra
over `Γ(S, ⊤)`. -/
public def algEquivMvPolynomial (n : Type u) (S : Scheme.{u}) [IsAffine S]
    [Algebra Γ(S, ⊤) Γ(AffineSpace n S, ⊤)]
    (halg : algebraMap Γ(S, ⊤) Γ(AffineSpace n S, ⊤) =
      ((AffineSpace.over n S).hom.appTop).hom) :
    MvPolynomial n Γ(S, ⊤) ≃ₐ[Γ(S, ⊤)] Γ(AffineSpace n S, ⊤) :=
  have h2 : IsIso ((AffineSpace.isoOfIsAffine n S).hom.appTop) := by
    rw [← Scheme.Γ_map_op]
    exact Functor.map_isIso Scheme.Γ _
  have hiso : IsIso (CommRingCat.ofHom
      (eval₂Hom ((AffineSpace.over n S).hom.appTop).hom (AffineSpace.coord S))) := by
    rw [AffineSpace.isoOfIsAffine_hom_appTop (n := n) (S := S)] at h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h2
  { (asIso (CommRingCat.ofHom
      (eval₂Hom ((AffineSpace.over n S).hom.appTop).hom
        (AffineSpace.coord S)))).commRingCatIsoToRingEquiv with
    commutes' := fun r ↦ by
      change eval₂Hom ((AffineSpace.over n S).hom.appTop).hom (AffineSpace.coord S)
        (algebraMap Γ(S, ⊤) (MvPolynomial n Γ(S, ⊤)) r) = _
      rw [MvPolynomial.algebraMap_eq, eval₂Hom_C, halg] }

/-- The global sections of affine `M`-space over an affine scheme `S` form the polynomial algebra
over `Γ(S, ⊤)` in `M` variables. -/
public def algEquivMvPolynomialFin (M : ℕ) (S : Scheme.{u}) [IsAffine S]
    [Algebra Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)]
    (halg : algebraMap Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) =
      ((AffineSpace.over (ULift.{u} (Fin M)) S).hom.appTop).hom) :
    MvPolynomial (Fin M) Γ(S, ⊤) ≃ₐ[Γ(S, ⊤)] Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) :=
  (MvPolynomial.renameEquiv (σ := Fin M) (τ := ULift.{u} (Fin M)) Γ(S, ⊤)
    Equiv.ulift.symm).trans (algEquivMvPolynomial _ S halg)

/-- The global sections of affine `M`-space over an affine scheme `S` form a `Γ(S, ⊤)`-algebra of
finite type. -/
public theorem algebraFiniteType_appTop (M : ℕ) (S : Scheme.{u}) [IsAffine S]
    [Algebra Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)]
    (halg : algebraMap Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) =
      ((AffineSpace.over (ULift.{u} (Fin M)) S).hom.appTop).hom) :
    Algebra.FiniteType Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) :=
  Algebra.FiniteType.of_surjective (algEquivMvPolynomialFin M S halg).toAlgHom
    (algEquivMvPolynomialFin M S halg).surjective

/-- The global sections of affine `M`-space over an affine scheme `S` are pseudo-coherent relative
to `Γ(S, ⊤)`, as a module over themselves. -/
public theorem isModuleRelativelyPseudoCoherent_appTop (M : ℕ) (S : Scheme.{u}) [IsAffine S]
    [Algebra Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)]
    [Algebra.FiniteType Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)]
    (halg : algebraMap Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) =
      ((AffineSpace.over (ULift.{u} (Fin M)) S).hom.appTop).hom) :
    PseudoCoherence.IsModuleRelativelyPseudoCoherent (R := Γ(S, ⊤))
      (A := Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) :=
  PseudoCoherence.isModuleRelativelyPseudoCoherent_of_algEquiv
    (algEquivMvPolynomialFin M S halg)
    (PseudoCoherence.isModuleRelativelyPseudoCoherent_mvPolynomial_self Γ(S, ⊤) M)

end AffineSpace

/-- A homomorphism of rings whose morphism of spectra is a closed immersion is surjective. -/
private theorem surjective_of_isClosedImmersion_specMap {A B : CommRingCat.{u}} (φ : A ⟶ B)
    [IsClosedImmersion (Spec.map φ)] : Function.Surjective φ.hom := by
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
  refine Function.Surjective.of_comp (g := (Scheme.ΓSpecIso A).hom.hom) ?_
  rw [← RingHom.coe_comp, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_naturality,
    CommRingCat.hom_comp, RingHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2.comp h

/-- Let `S` and `Y` be affine.  A closed immersion `Y ⟶ 𝔸ᴺ_S` over `S` is given by a surjection of
`Γ(S, ⊤)`-algebras `Γ(S, ⊤)[x₁, …, x_N] → Γ(Y, ⊤)`. -/
public theorem exists_algHom_specMap_of_isAffine {S Y : Scheme.{u}} [IsAffine S] [IsAffine Y]
    {N : ℕ} (p : Y ⟶ AffineSpace (ULift.{u} (Fin N)) S) [IsClosedImmersion p] (g : Y ⟶ S)
    (hp : p ≫ (AffineSpace.over (ULift.{u} (Fin N)) S).hom = g)
    [Algebra Γ(S, ⊤) Γ(Y, ⊤)] (halg : algebraMap Γ(S, ⊤) Γ(Y, ⊤) = g.appTop.hom) :
    ∃ α : MvPolynomial (Fin N) Γ(S, ⊤) →ₐ[Γ(S, ⊤)] Γ(Y, ⊤),
      Function.Surjective α ∧
        Spec.map (CommRingCat.ofHom α.toRingHom) =
          Y.isoSpec.inv ≫ p ≫ (AffineSpace.isoSpecFin N S).hom := by
  have hfac : Y.isoSpec.inv ≫ g ≫ S.isoSpec.hom = Spec.map g.appTop := by
    rw [← Scheme.isoSpec_hom_naturality g, Iso.inv_hom_id_assoc]
  have hmap := Spec.map_preimage (Y.isoSpec.inv ≫ p ≫ (AffineSpace.isoSpecFin N S).hom)
  have key : (Y.isoSpec.inv ≫ p ≫ (AffineSpace.isoSpecFin N S).hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin N) (R := Γ(S, ⊤)))) =
      Spec.map g.appTop := by
    rw [← cancel_mono S.isoSpec.inv, ← hfac]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← AffineSpace.isoSpecFin_inv_over N S, Iso.hom_inv_id_assoc, hp]
  have hcomm : CommRingCat.ofHom (MvPolynomial.C (σ := Fin N) (R := Γ(S, ⊤))) ≫
      Spec.preimage (Y.isoSpec.inv ≫ p ≫ (AffineSpace.isoSpecFin N S).hom) = g.appTop :=
    Spec.map_injective (by rwa [Spec.map_comp, hmap])
  have : IsClosedImmersion
      (Spec.map (Spec.preimage (Y.isoSpec.inv ≫ p ≫ (AffineSpace.isoSpecFin N S).hom))) := by
    rw [hmap]
    infer_instance
  refine ⟨{ CommRingCat.Hom.hom
      (Spec.preimage (Y.isoSpec.inv ≫ p ≫ (AffineSpace.isoSpecFin N S).hom)) with
      commutes' := fun r ↦ ?_ }, surjective_of_isClosedImmersion_specMap _,
        by rwa [CommRingCat.ofHom_hom]⟩
  rw [MvPolynomial.algebraMap_eq, halg]
  exact congrArg (fun f ↦ (CommRingCat.Hom.hom f) r) hcomm

namespace Scheme.Modules

/-- For each closed immersion `p` of `Y` into an affine space over `S`, the module `p_* 𝒪_Y` is
pseudo-coherent. -/
public abbrev PushforwardStructureSheafPseudoCoherentOver (S Y : Scheme.{u}) (g : Y ⟶ S) : Prop :=
  ∀ (N : ℕ) (p : Y ⟶ AffineSpace (ULift.{u} (Fin N)) S), IsClosedImmersion p →
    p ≫ (AffineSpace.over (ULift.{u} (Fin N)) S).hom = g →
      RingedSpace.IsPseudoCoherent (X := (AffineSpace (ULift.{u} (Fin N)) S).toRingedSpace)
        ((DerivedCategory.singleFunctor (AffineSpace (ULift.{u} (Fin N)) S).Modules 0).obj
          ((pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf)))

/-- Let `S` and `Y` be affine, with `Γ(Y, ⊤)` pseudo-coherent relative to `Γ(S, ⊤)` as a module over
itself.  Then `p_* 𝒪_Y` is pseudo-coherent for each closed immersion `p` of `Y` into an affine space
over `S`. -/
public theorem pushforwardStructureSheafPseudoCoherentOver_of_relative {S Y : Scheme.{u}}
    [IsAffine S] [IsAffine Y] (g : Y ⟶ S)
    [Algebra Γ(S, ⊤) Γ(Y, ⊤)] (halg : algebraMap Γ(S, ⊤) Γ(Y, ⊤) = g.appTop.hom)
    [Algebra.FiniteType Γ(S, ⊤) Γ(Y, ⊤)]
    (h : PseudoCoherence.IsModuleRelativelyPseudoCoherent (R := Γ(S, ⊤)) (A := Γ(Y, ⊤))
      Γ(Y, ⊤)) :
    PushforwardStructureSheafPseudoCoherentOver S Y g := by
  intro N p hp hover
  have := hp
  obtain ⟨α, hα, hspec⟩ := exists_algHom_specMap_of_isAffine p g hover halg
  have hmod := fun m : ℤ ↦ DCAG.PseudoCoherence.IsPseudoCoherentFrom.of_iso (h m N α hα)
    (((ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of Γ(Y, ⊤) Γ(Y, ⊤)))
  have hside := isPseudoCoherent_singleFunctor_pushforward_unit_specMap
    (CommRingCat.ofHom α.toRingHom) hmod
  have e := (Functor.mapDerivedCategorySingleFunctor
        (pushforward (AffineSpace.isoSpecFin N S).inv) 0).app
      ((pushforward (Spec.map (CommRingCat.ofHom α.toRingHom))).obj
        (SheafOfModules.unit (Spec Γ(Y, ⊤)).ringCatSheaf))
      ≪≫ (DerivedCategory.singleFunctor
        (AffineSpace (ULift.{u} (Fin N)) S).Modules 0).mapIso
      (pushforwardUnitCongrIso p (Spec.map (CommRingCat.ofHom α.toRingHom))
        Y.isoSpec (AffineSpace.isoSpecFin N S) hspec.symm)
  exact ((isPseudoCoherent_pushforward_isIso_iff (AffineSpace.isoSpecFin N S).inv _).mpr
    hside).of_iso e

/-- Let `Y` be a standard open of an affine space over an affine scheme `S`.  Then `p_* 𝒪_Y` is
pseudo-coherent for each closed immersion `p` of `Y` into an affine space over `S`. -/
public theorem pushforwardStructureSheafPseudoCoherentOver_basicOpen (M : ℕ) (S : Scheme.{u})
    [IsAffine S] (a : Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)) :
    PushforwardStructureSheafPseudoCoherentOver S
      ((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).toScheme
      (((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).ι ≫
        (AffineSpace.over (ULift.{u} (Fin M)) S).hom) := by
  have hUaff : IsAffine ((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).toScheme :=
    (isAffineOpen_top _).basicOpen a
  let algX : Algebra Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) :=
    ((AffineSpace.over (ULift.{u} (Fin M)) S).hom.appTop).hom.toAlgebra
  have halgX : algebraMap Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤) =
      ((AffineSpace.over (ULift.{u} (Fin M)) S).hom.appTop).hom := rfl
  have hFTX := AffineSpace.algebraFiniteType_appTop M S halgX
  have hloc : IsLocalization.Away a
      Γ(((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).toScheme, ⊤) :=
    Γ_restrict_isLocalization (AffineSpace (ULift.{u} (Fin M)) S) a
  let algU : Algebra Γ(S, ⊤)
      Γ(((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).toScheme, ⊤) :=
    ((((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).ι ≫
      (AffineSpace.over (ULift.{u} (Fin M)) S).hom).appTop).hom.toAlgebra
  have htow : IsScalarTower Γ(S, ⊤) Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤)
      Γ(((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).toScheme, ⊤) :=
    IsScalarTower.of_algebraMap_eq' <| congrArg CommRingCat.Hom.hom <| Scheme.Hom.comp_appTop
      ((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).ι
      (AffineSpace.over (ULift.{u} (Fin M)) S).hom
  have hFTU : Algebra.FiniteType Γ(S, ⊤)
      Γ(((AffineSpace (ULift.{u} (Fin M)) S).basicOpen a).toScheme, ⊤) :=
    Algebra.FiniteType.trans hFTX (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers a) _)
  exact pushforwardStructureSheafPseudoCoherentOver_of_relative _ rfl
    (PseudoCoherence.isModuleRelativelyPseudoCoherent_localizationAway a
      (AffineSpace.isModuleRelativelyPseudoCoherent_appTop M S halgX))

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-! ### Relative pseudo-coherence on a standard open covering -/

/-- Let `i : X ⟶ Y` be a closed immersion of affine schemes over `S` with `i_* E`
`m`-pseudo-coherent, and let `p_* 𝒪_Y` be pseudo-coherent for the closed immersions `p` of `Y` into
affine spaces over `S`.  Then `j_* E` is `m`-pseudo-coherent for some closed immersion `j` of `X`
into an affine space over `S`. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_of_comp_over {X Y S : Scheme.{u}}
    [IsAffine Y] [IsAffine S] (i : X ⟶ Y) [IsClosedImmersion i] (g : Y ⟶ S)
    [LocallyOfFiniteType g] (hO : PushforwardStructureSheafPseudoCoherentOver S Y g)
    (E : DerivedCategory X.Modules) (m : ℤ) (h : IsPseudoCoherentFromAfterPushforward i E m) :
    ∃ (N : ℕ) (j : X ⟶ AffineSpace (ULift.{u} (Fin N)) S),
      IsClosedImmersion j ∧
        j ≫ (AffineSpace.over (ULift.{u} (Fin N)) S).hom = i ≫ g ∧
          IsPseudoCoherentFromAfterPushforward j E m := by
  obtain ⟨N, p, hp, hpo⟩ := exists_isClosedImmersion_affineSpace g
  have := hp
  exact ⟨N, i ≫ p, inferInstance, by rw [Category.assoc, hpo],
    IsPseudoCoherentFromAfterPushforward.comp i p (hO N p hp hpo) h⟩

/-- The structure morphism of affine `N`-space is locally of finite type. -/
private theorem locallyOfFiniteType_affineSpace_over_hom (N : ℕ) (S : Scheme.{u}) :
    LocallyOfFiniteType (AffineSpace.over (ULift.{u} (Fin N)) S).hom := by
  rw [AffineSpace.over_hom_eq]
  infer_instance

/-- A standard open of affine `N`-space over `S` is locally of finite type over `S`. -/
private theorem locallyOfFiniteType_basicOpen_ι_comp_over (N : ℕ) (S : Scheme.{u})
    (a : Γ(AffineSpace (ULift.{u} (Fin N)) S, ⊤)) :
    LocallyOfFiniteType (((AffineSpace (ULift.{u} (Fin N)) S).basicOpen a).ι ≫
      (AffineSpace.over (ULift.{u} (Fin N)) S).hom) :=
  MorphismProperty.comp_mem _ _ _ inferInstance (locallyOfFiniteType_affineSpace_over_hom N S)

/-- If the pushforward of `E` along some closed immersion of `X` into an affine space over `S` is
`m`-pseudo-coherent, so is that of the restriction of `E` to a basic open of `X`. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_basicOpen_over {X S : Scheme.{u}}
    [IsAffine S] (f : X ⟶ S) (E : DerivedCategory X.Modules) (m : ℤ) (g : Γ(X, ⊤))
    (h : ∃ (N : ℕ) (j : X ⟶ AffineSpace (ULift.{u} (Fin N)) S),
      IsClosedImmersion j ∧
        j ≫ (AffineSpace.over (ULift.{u} (Fin N)) S).hom = f ∧
          IsPseudoCoherentFromAfterPushforward j E m) :
    ∃ (N' : ℕ) (l : (X.basicOpen g).toScheme ⟶ AffineSpace (ULift.{u} (Fin N')) S),
      IsClosedImmersion l ∧
        l ≫ (AffineSpace.over (ULift.{u} (Fin N')) S).hom = (X.basicOpen g).ι ≫ f ∧
          IsPseudoCoherentFromAfterPushforward l
            ((restrictFunctor (X.basicOpen g).ι).mapDerivedCategory.obj E) m := by
  obtain ⟨N, j, hj, hjo, hpc⟩ := h
  have := hj
  obtain ⟨g', hg'⟩ := j.app_surjective ⊤ (isAffineOpen_top _) g
  have hpre : j ⁻¹ᵁ ((AffineSpace (ULift.{u} (Fin N)) S).basicOpen g') = X.basicOpen g := by
    rw [Scheme.preimage_basicOpen_top]
    exact congrArg X.basicOpen hg'
  rw [← hpre]
  have hWa : IsAffineOpen ((AffineSpace (ULift.{u} (Fin N)) S).basicOpen g') :=
    (isAffineOpen_top _).basicOpen g'
  have hWaff : IsAffine ((AffineSpace (ULift.{u} (Fin N)) S).basicOpen g').toScheme := hWa
  have hgft := locallyOfFiniteType_basicOpen_ι_comp_over N S g'
  obtain ⟨N', l, hl, hlo, hlpc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_of_comp_over
      (j ∣_ ((AffineSpace (ULift.{u} (Fin N)) S).basicOpen g'))
      (((AffineSpace (ULift.{u} (Fin N)) S).basicOpen g').ι ≫
        (AffineSpace.over (ULift.{u} (Fin N)) S).hom)
      (pushforwardStructureSheafPseudoCoherentOver_basicOpen N S g') _ m
      (IsPseudoCoherentFromAfterPushforward.morphismRestrict j
        ((AffineSpace (ULift.{u} (Fin N)) S).basicOpen g') E m hpc)
  refine ⟨N', l, hl, ?_, hlpc⟩
  rw [hlo, ← Category.assoc, morphismRestrict_ι, Category.assoc, hjo]

/-- Let `i : X ⟶ 𝔸ᴹ_S` be a closed immersion and `W` a standard open of `𝔸ᴹ_S`.  If the pushforward
of `E` on `i⁻¹ W` along some closed immersion into an affine space over `S` is `m`-pseudo-coherent,
so is that along `i⁻¹ W ⟶ W`. -/
public theorem isPseudoCoherentFromAfterPushforward_morphismRestrict_basicOpen_over
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] {M : ℕ}
    (i : X ⟶ AffineSpace (ULift.{u} (Fin M)) S) [IsClosedImmersion i] (f : X ⟶ S)
    [LocallyOfFiniteType f]
    (hover : i ≫ (AffineSpace.over (ULift.{u} (Fin M)) S).hom = f)
    (y : Γ(AffineSpace (ULift.{u} (Fin M)) S, ⊤))
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : ∃ (k : ℕ) (l : (i ⁻¹ᵁ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).toScheme ⟶
        AffineSpace (ULift.{u} (Fin k)) S),
      IsClosedImmersion l ∧
        l ≫ (AffineSpace.over (ULift.{u} (Fin k)) S).hom =
          (i ⁻¹ᵁ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).ι ≫ f ∧
          IsPseudoCoherentFromAfterPushforward l
            ((restrictFunctor
              (i ⁻¹ᵁ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).ι).mapDerivedCategory.obj E)
            m) :
    IsPseudoCoherentFromAfterPushforward (i ∣_ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y)
      ((restrictFunctor
        (i ⁻¹ᵁ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).ι).mapDerivedCategory.obj E) m := by
  have hWa : IsAffineOpen ((AffineSpace (ULift.{u} (Fin M)) S).basicOpen y) :=
    (isAffineOpen_top _).basicOpen y
  have hWaff : IsAffine ((AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).toScheme := hWa
  have hUaff : IsAffine (i ⁻¹ᵁ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).toScheme := by
    rw [Scheme.preimage_basicOpen_top]
    exact (isAffineOpen_top X).basicOpen _
  have hWft := locallyOfFiniteType_basicOpen_ι_comp_over M S y
  obtain ⟨N, q, hq, hqo⟩ := exists_isClosedImmersion_affineSpace
    (((AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).ι ≫
      (AffineSpace.over (ULift.{u} (Fin M)) S).hom)
  have := hq
  have key : IsPseudoCoherentFromAfterPushforward
      ((i ∣_ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y) ≫ q) _ m :=
    (isPseudoCoherentFrom_some_iff_forall_fin
      ((i ⁻¹ᵁ (AffineSpace (ULift.{u} (Fin M)) S).basicOpen y).ι ≫ f) _ m).mp h N _
      inferInstance (by rw [Category.assoc, hqo, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hover])
  rw [isPseudoCoherentFromAfterPushforward_comp_iff] at key
  rw [isPseudoCoherentFromAfterPushforward_iff]
  exact isPseudoCoherentFrom_of_pushforward_mapDerivedCategory q
    (pushforwardStructureSheafPseudoCoherentOver_basicOpen M S y N q hq hqo) m _ key

/-- Let `i : X ⟶ Y` be a closed immersion.  A point outside its image has an open neighbourhood on
which `i_* E` is pseudo-coherent. -/
private theorem exists_isPseudoCoherentFrom_derivedRestrict_of_notMem_range {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (E : DerivedCategory X.Modules) (m : ℤ) {x : Y}
    (hx : x ∉ Set.range i.toLRSHom.toShHom.hom.base) :
    ∃ W : Opens Y, x ∈ W ∧ RingedSpace.IsPseudoCoherentFrom
      ((RingedSpace.derivedRestrictModules (X := Y.toRingedSpace) W).obj
        ((pushforward i).mapDerivedCategory.obj E)) m := by
  have hi := DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i
  let W : Opens Y := ⟨(Set.range i.toLRSHom.toShHom.hom.base)ᶜ, hi.isClosed_range.isOpen_compl⟩
  have hbot : (Opens.map i.toLRSHom.toShHom.hom.base).obj W = ⊥ := by
    ext w
    simp [W]
  exact ⟨W, hx, (RingedSpace.isPseudoCoherent_of_isZero
    (RingedSpace.isZero_derivedRestrict_derivedPushforward_of_preimage_eq_bot
      i.toLRSHom.toShHom W hi hbot E)).isPseudoCoherentFrom m⟩

/-- If for the members of a standard open covering of `X` the pushforward of `E` along some closed
immersion into an affine space over `S` is `m`-pseudo-coherent, then this holds for `X`. -/
public theorem exists_isPseudoCoherentFromAfterPushforward_of_forall_basicOpen_over
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) {n : ℕ} (g : Fin n → Γ(X, ⊤))
    (hg : PrimeSpectrum.IsStandardOpenCoverOfSpectrum g)
    (h : ∀ j : Fin n, ∃ (k : ℕ) (l : (X.basicOpen (g j)).toScheme ⟶
        AffineSpace (ULift.{u} (Fin k)) S),
      IsClosedImmersion l ∧
        l ≫ (AffineSpace.over (ULift.{u} (Fin k)) S).hom = (X.basicOpen (g j)).ι ≫ f ∧
          IsPseudoCoherentFromAfterPushforward l
            ((restrictFunctor (X.basicOpen (g j)).ι).mapDerivedCategory.obj E) m) :
    ∃ (K : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin K)) S),
      IsClosedImmersion i ∧
        i ≫ (AffineSpace.over (ULift.{u} (Fin K)) S).hom = f ∧
          IsPseudoCoherentFromAfterPushforward i E m := by
  obtain ⟨M, i, hi, hiover⟩ := exists_isClosedImmersion_affineSpace f
  have := hi
  choose y hy using fun j ↦ i.app_surjective ⊤ (isAffineOpen_top _) (g j)
  have hpre : ∀ j, i ⁻¹ᵁ ((AffineSpace (ULift.{u} (Fin M)) S).basicOpen (y j)) =
      X.basicOpen (g j) := by
    intro j
    rw [Scheme.preimage_basicOpen_top]
    exact congrArg X.basicOpen (hy j)
  have hcov : (⨆ j, X.basicOpen (g j)) = ⊤ :=
    (Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top g).mp hg
  refine ⟨M, i, hi, hiover, ?_⟩
  rw [isPseudoCoherentFromAfterPushforward_iff]
  refine RingedSpace.isPseudoCoherentFrom_of_local_restrict
    (X := (AffineSpace (ULift.{u} (Fin M)) S).toRingedSpace) _ m fun x ↦ ?_
  by_cases hx : x ∈ Set.range i.toLRSHom.toShHom.hom.base
  · obtain ⟨z, rfl⟩ := hx
    have hz : z ∈ (⨆ j, X.basicOpen (g j)) := by
      rw [hcov]
      exact Opens.mem_top z
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hz
    rw [← hpre j] at hj
    refine ⟨(AffineSpace (ULift.{u} (Fin M)) S).basicOpen (y j), hj, ?_⟩
    refine (isPseudoCoherentFromAfterPushforward_morphismRestrict_iff i _ E m).1 ?_
    exact isPseudoCoherentFromAfterPushforward_morphismRestrict_basicOpen_over i f hiover (y j)
      E m (by rw [hpre j]; exact h j)
  · exact exists_isPseudoCoherentFrom_derivedRestrict_of_notMem_range i E m hx

/-- Let `f : X ⟶ S` be a morphism of affine schemes locally of finite type, and let the basic opens
of the `g j` cover `X`.  The pushforward of `E` along some closed immersion of `X` into an affine
space over `S` is `m`-pseudo-coherent if and only if this holds for the restriction of `E` to each
of these basic opens. -/
@[stacks 09VE]
public theorem isPseudoCoherentFrom_some_iff_forall_standardCover {X S : Scheme.{u}}
    [IsAffine X] [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (E : DerivedCategory X.Modules) (m : ℤ) {n : ℕ} (g : Fin n → Γ(X, ⊤))
    (hg : PrimeSpectrum.IsStandardOpenCoverOfSpectrum g) :
    (∀ j : Fin n, ∃ (k : ℕ) (i : (X.basicOpen (g j)).toScheme ⟶
        AffineSpace (ULift.{u} (Fin k)) S),
      IsClosedImmersion i ∧
        i ≫ (AffineSpace.over (ULift.{u} (Fin k)) S).hom = (X.basicOpen (g j)).ι ≫ f ∧
          IsPseudoCoherentFromAfterPushforward i
            ((restrictFunctor (X.basicOpen (g j)).ι).mapDerivedCategory.obj E) m) ↔
      (∃ (k : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin k)) S),
        IsClosedImmersion i ∧
          i ≫ (AffineSpace.over (ULift.{u} (Fin k)) S).hom = f ∧
            IsPseudoCoherentFromAfterPushforward i E m) :=
  ⟨exists_isPseudoCoherentFromAfterPushforward_of_forall_basicOpen_over f E m g hg,
    fun h j ↦ exists_isPseudoCoherentFromAfterPushforward_basicOpen_over f E m (g j) h⟩

end Scheme.Modules

end AlgebraicGeometry
