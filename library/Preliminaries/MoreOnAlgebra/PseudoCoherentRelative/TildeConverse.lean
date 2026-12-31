/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherentRelative/TildeConverse.lean
StacksFrontier/Homology/PseudoCoherentRelative/TildeReflect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatHomologyComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.StrictlyPerfectRestrict
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildePseudoCoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# A complex of modules whose sheaf complex is pseudo-coherent is pseudo-coherent

Let `M^•` be a complex of modules over a commutative ring `R`.  If `(M^•)^~` is `m`-pseudo-coherent
on `Spec R`, then `M^•` is `m`-pseudo-coherent.  This is one half of [Stacks 08E7]; the other is in
`PseudoCoherentRelative.TildePseudoCoherent`.

Pseudo-coherence is local on `Spec R` ([Stacks 066D]), so one may assume that `(M^•)^~` has a
strictly perfect approximation `P^• ⟶ (M^•)^~`.  The terms of `P^•` are direct summands of finite
free modules, hence of the form `N^~` with `N` finite projective.  So `P^•` is the sheaf complex of
its global sections, the approximation comes from a morphism of complexes of modules, and a bounded
complex of finite projective modules is pseudo-coherent ([Stacks 064U]).

## Main definitions

* `DCAG.AffineTilde.tildeGammaComplexIso`: a complex of quasi-coherent modules on an affine scheme
  is the sheaf complex of its global sections.

## Main results

* `DCAG.PseudoCoherence.IsPseudoCoherentFrom.comp`: `m`-pseudo-coherence passes along a morphism
  that is an isomorphism on cohomology above degree `m` and an epimorphism in degree `m`.
* `DCAG.AffineTilde.isPseudoCoherentFrom_of_strictlyPerfect_approximation`: a complex of modules is
  `m`-pseudo-coherent if its sheaf complex has a strictly perfect approximation.
* `DCAG.AffineTilde.isPseudoCoherentFrom_of_isPseudoCoherentFrom_tildeComplex`: the theorem.

## References

* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 064U](https://stacks.math.columbia.edu/tag/064U)
* [Stacks Project, Tag 066D](https://stacks.math.columbia.edu/tag/066D)
* [Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- An exact fully faithful functor reflects isomorphisms on cohomology in a given degree. -/
theorem isIso_homologyMap_of_mapHomologicalComplex (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Full] [F.Faithful]
    {P Q : CochainComplex C ℤ} (f : P ⟶ Q) (i : ℤ)
    (hf : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) i)) :
    IsIso (HomologicalComplex.homologyMap f i) :=
  have : IsIso (F.map (HomologicalComplex.homologyMap f i)) :=
    (NatIso.isIso_map_iff (F.mapHomologicalComplexHomologyIso _ i) f).mp hf
  isIso_of_fully_faithful F _

/-- An exact faithful functor reflects epimorphisms on cohomology in a given degree. -/
theorem epi_homologyMap_of_mapHomologicalComplex (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]
    {P Q : CochainComplex C ℤ} (f : P ⟶ Q) (i : ℤ)
    (hf : Epi (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) i)) :
    Epi (HomologicalComplex.homologyMap f i) :=
  F.epi_of_epi_map
    ((NatIso.epi_map_iff (F.mapHomologicalComplexHomologyIso _ i) f).mp hf)

end CategoryTheory

namespace DCAG.PseudoCoherence

universe v u

/-- Let `K ⟶ L` be a morphism of `D(R)` that is an isomorphism on cohomology above degree `m` and an
epimorphism in degree `m`.  If `K` is `m`-pseudo-coherent, then so is `L`. -/
theorem IsPseudoCoherentFrom.comp {R : Type u} [Ring R]
    {K L : DerivedCategory (ModuleCat.{v} R)} {m : ℤ} (hK : IsPseudoCoherentFrom K m)
    (α : K ⟶ L) (hα : ∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor _ i).map α))
    (hα₀ : Epi ((DerivedCategory.homologyFunctor _ m).map α)) : IsPseudoCoherentFrom L m := by
  obtain ⟨E, hE, β, hβ, hβ₀⟩ := hK
  refine ⟨E, hE, β ≫ α, fun i hi ↦ ?_, ?_⟩ <;> rw [Functor.map_comp]
  · have := hβ i hi
    have := hα i hi
    infer_instance
  · exact epi_comp _ _

/-- A bounded above complex of finite projective modules is pseudo-coherent. -/
theorem isPseudoCoherent_of_isStrictlyLE_finiteProjective {R : Type u} [Ring R]
    (E : CochainComplex (ModuleCat.{max u v} R) ℤ) (b : ℤ)
    (hLE : CochainComplex.IsStrictlyLE E b)
    (hfp : ∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) :
    IsPseudoCoherent (DerivedCategory.Q.obj E) := by
  have h := pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
    (DerivedCategory.Q.obj E) 0
  dsimp only at h
  exact h.2.1.mpr ⟨E, ⟨b, hLE⟩, hfp, ⟨Iso.refl _⟩⟩

end DCAG.PseudoCoherence

namespace DCAG.AffineTilde

open DCAG.PseudoCoherence

universe u

variable {S : CommRingCat.{u}}

/-- A direct summand of a finite free module on `Spec S` is `N^~` for a finite projective `S`-module
`N`. -/
theorem exists_finiteProjective_tilde_of_isDirectSummandOfFiniteFree {F : (Spec S).Modules}
    (h : StrictlyPerfect.IsDirectSummandOfFiniteFree (X := (Spec S).toRingedSpace) F) :
    ∃ N : ModuleCat.{u} S, Module.Finite S N ∧ Module.Projective S N ∧
      Nonempty ((tilde.functor S).obj N ≅ F) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract F).mp h
  exact exists_finiteProjective_tilde_of_retract_finiteFree ρ

/-- A direct summand of a finite free module on `Spec S` is the sheaf of its global sections. -/
theorem isIso_fromTildeΓ_of_isDirectSummandOfFiniteFree {F : (Spec S).Modules}
    (h : StrictlyPerfect.IsDirectSummandOfFiniteFree
      (X := (Spec S).toRingedSpace) F) :
    IsIso (Scheme.Modules.fromTildeΓ F) := by
  obtain ⟨N, -, -, ⟨e⟩⟩ := exists_finiteProjective_tilde_of_isDirectSummandOfFiniteFree h
  rw [isIso_fromTildeΓ_iff]
  exact ⟨N, ⟨e⟩⟩

/-- The global sections of a direct summand of a finite free module on `Spec S` are a finite
projective `S`-module. -/
theorem finite_and_projective_moduleSpecΓ_of_isDirectSummandOfFiniteFree
    {F : (Spec S).Modules} (h : StrictlyPerfect.IsDirectSummandOfFiniteFree
      (X := (Spec S).toRingedSpace) F) :
    Module.Finite S (moduleSpecΓFunctor.obj F) ∧
      Module.Projective S (moduleSpecΓFunctor.obj F) := by
  obtain ⟨N, hfin, hproj, ⟨e⟩⟩ := exists_finiteProjective_tilde_of_isDirectSummandOfFiniteFree h
  have hiso : N ≅ moduleSpecΓFunctor.obj F :=
    tilde.toTildeΓNatIso.app N ≪≫ moduleSpecΓFunctor.mapIso e
  exact ⟨Module.Finite.equiv hiso.toLinearEquiv,
    Module.Projective.of_equiv' hiso.toLinearEquiv⟩

/-- Global sections of modules on `Spec S` are an additive functor. -/
instance additive_moduleSpecΓFunctor : (moduleSpecΓFunctor (R := S)).Additive :=
  have := (tilde.adjunction (R := S)).rightAdjoint_preservesLimits
  have : PreservesBinaryBiproducts (moduleSpecΓFunctor (R := S)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- A complex of modules on `Spec S` whose terms are the sheaves of their global sections is the
sheaf complex of its complex of global sections. -/
def tildeGammaComplexIso (P : CochainComplex (Spec S).Modules ℤ)
    (hP : ∀ i : ℤ, IsIso (Scheme.Modules.fromTildeΓ (P.X i))) :
    ((tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((moduleSpecΓFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≅ P :=
  letI f := (NatTrans.mapHomologicalComplex
    (Scheme.Modules.fromTildeΓNatTrans (R := S)) (ComplexShape.up ℤ)).app P
  haveI (i : ℤ) : IsIso (f.f i) := hP i
  haveI := HomologicalComplex.Hom.isIso_of_components f
  asIso f

/-- The complex of global sections of a strictly perfect complex on `Spec S` is bounded above. -/
theorem exists_isStrictlyLE_moduleSpecΓ_of_isStrictlyPerfect
    (P : CochainComplex (Spec S).Modules ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect (X := (Spec S).toRingedSpace) P) :
    ∃ b : ℤ, CochainComplex.IsStrictlyLE
      ((moduleSpecΓFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) b := by
  obtain ⟨b, hb⟩ := hP.bounded.bddAbove
  refine ⟨b, (CochainComplex.isStrictlyLE_iff
    ((moduleSpecΓFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) b).2 fun i hi ↦ ?_⟩
  refine moduleSpecΓFunctor.map_isZero ?_
  by_contra hz
  exact absurd (hb (show i ∈ {j : ℤ | ¬ IsZero (P.X j)} from hz)) (by lia)

/-- The complex of global sections of a strictly perfect complex on `Spec S` is pseudo-coherent. -/
theorem isPseudoCoherent_moduleSpecΓ_of_isStrictlyPerfect
    (P : CochainComplex (Spec S).Modules ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect (X := (Spec S).toRingedSpace) P) :
    IsPseudoCoherent (DerivedCategory.Q.obj
      ((moduleSpecΓFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :=
  (exists_isStrictlyLE_moduleSpecΓ_of_isStrictlyPerfect P hP).elim fun b hb ↦
    isPseudoCoherent_of_isStrictlyLE_finiteProjective _ b hb fun i ↦
      finite_and_projective_moduleSpecΓ_of_isDirectSummandOfFiniteFree (hP.directSummand i)

/-- Let `P ⟶ (M^•)^~` be an isomorphism on cohomology above degree `m` and an epimorphism in degree
`m`, where the terms of `P` are the sheaves of their global sections.  It comes from a morphism from
the complex of global sections of `P` to `M^•` with the same properties. -/
theorem exists_hom_moduleSpecΓ_of_strictlyPerfect_approximation
    (M : CochainComplex (ModuleCat.{u} S) ℤ) (m : ℤ)
    (P : CochainComplex (Spec S).Modules ℤ)
    (hqc : ∀ i : ℤ, IsIso (Scheme.Modules.fromTildeΓ (P.X i)))
    (β : P ⟶ tildeComplex M)
    (hβ : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j))
    (hβ₀ : Epi (HomologicalComplex.homologyMap β m)) :
    ∃ γ : (moduleSpecΓFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ M,
      (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap γ j)) ∧
        Epi (HomologicalComplex.homologyMap γ m) := by
  have hex₁ := AlgebraicGeometry.tilde.preservesFiniteLimits S
  have hex₂ := preservesFiniteColimits_tildeFunctor S
  obtain ⟨γ, hγ⟩ := ((tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective
    ((tildeGammaComplexIso P hqc).hom ≫ β)
  refine ⟨γ, fun j hj ↦ isIso_homologyMap_of_mapHomologicalComplex (tilde.functor S) γ j ?_,
    epi_homologyMap_of_mapHomologicalComplex (tilde.functor S) γ m ?_⟩
  · rw [hγ]
    exact isIso_homologyMap_comp _ _ j (CategoryTheory.isIso_homologyMap_of_iso _ j) (hβ j hj)
  · rw [hγ]
    exact epi_homologyMap_comp _ _ m (CategoryTheory.epi_homologyMap_of_iso _ m) hβ₀

/-- If `(M^•)^~` receives a morphism from a strictly perfect complex that is an isomorphism on
cohomology above degree `m` and an epimorphism in degree `m`, then `M^•` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_strictlyPerfect_approximation
    (M : CochainComplex (ModuleCat.{u} S) ℤ) (m : ℤ)
    (P : CochainComplex (Spec S).Modules ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect (X := (Spec S).toRingedSpace) P)
    (β : P ⟶ tildeComplex M)
    (hβ : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j))
    (hβ₀ : Epi (HomologicalComplex.homologyMap β m)) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m := by
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_hom_moduleSpecΓ_of_strictlyPerfect_approximation M m P
    (fun i ↦ isIso_fromTildeΓ_of_isDirectSummandOfFiniteFree (hP.directSummand i)) β hβ hβ₀
  exact ((pseudoCoherent_iff_all _).1
    (isPseudoCoherent_moduleSpecΓ_of_isStrictlyPerfect P hP) m).comp (DerivedCategory.Q.map γ)
    (fun j hj ↦ (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff γ j).mpr (hγ₁ j hj))
    ((DerivedCategory.epi_homologyFunctor_map_Q_map_iff γ m).mpr hγ₂)

variable {R : CommRingCat.{u}}

/-- The standard open `D(g)` as an open subscheme of `Spec R`.  An abbreviation that fixes the type.
-/
abbrev standardOpen (g : R) : (Spec R).Opens := PrimeSpectrum.basicOpen g

/-- The localization map `R ⟶ R_g`, as an abbreviation for the morphism of `CommRingCat`. -/
abbrev localizationAwayHom (g : R) : R ⟶ CommRingCat.of (Localization.Away g) :=
  CommRingCat.ofHom (algebraMap R (Localization.Away g))

/-- The isomorphism `Spec R_g ≅ D(g)` followed by the inclusion of `D(g)` is `Spec (R ⟶ R_g)`. -/
theorem basicOpenIsoSpecAway_inv_ι (g : R) :
    (basicOpenIsoSpecAway g).inv ≫ (standardOpen g).ι =
      Spec.map (localizationAwayHom g) := by
  rw [← basicOpenIsoSpecAway_hom_SpecMap g, Iso.inv_hom_id_assoc]

/-- The derived localization of a complex at `g` is the complex of its localizations. -/
def localizationAwayQIso (g : R) (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (localizationAwayFunctorAux.{u, u} g).obj (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u}
        (algebraMap R (Localization.Away g))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R (Localization.Away g))
  let : F.Additive := ModuleCat.additive_extendScalars.{u, u, u} _
  let : PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
      (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat (Localization.Away g) (Submonoid.powers g)))
  let : PreservesColimitsOfSize.{0, 0} F :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (algebraMap R (Localization.Away g))).leftAdjoint_preservesColimits
  let : PreservesFiniteColimits F := PreservesColimitsOfSize.preservesFiniteColimits F
  exact F.mapDerivedCategoryFactors.app M

variable (M : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)

/-- If the restriction of `(M^•)^~` to `D(g)` has a strictly perfect approximation in degrees `≥ m`,
then the localization `M^•_g` is `m`-pseudo-coherent over `R_g`. -/
theorem isPseudoCoherentFrom_localizationAway_of_approximation (g : R)
    (P : CochainComplex (StrictlyPerfect.OXMod.{u, u}
      ((Spec R).toRingedSpace.restrict (standardOpen g).isOpenEmbedding)) ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect P)
    (β : P ⟶ RingedSpace.restrictComplex
      (X := (Spec R).toRingedSpace) (tildeComplex M) (standardOpen g))
    (hβ : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j))
    (hβ₀ : Epi (HomologicalComplex.homologyMap β m)) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars (localizationAwayHom g).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M)) m := by
  have hcomp := RingedSpace.restrictComplexIsoRestrictFunctor
      (standardOpen g) (basicOpenIsoSpecAway g).inv (tildeComplex M) ≪≫
    (NatIso.mapHomologicalComplex
      (Scheme.Modules.restrictFunctorCongr (basicOpenIsoSpecAway_inv_ι g))
      (ComplexShape.up ℤ)).app (tildeComplex M) ≪≫
    restrictTildeComplexIso (localizationAwayHom g) M
  obtain ⟨Q, hQ, γ, hγ, hγ₀⟩ := Scheme.Modules.exists_approximation_restrictFunctor
    (basicOpenIsoSpecAway g).inv hcomp m hP β hβ hβ₀
  exact isPseudoCoherentFrom_of_strictlyPerfect_approximation _ m Q hQ γ hγ hγ₀

/-- If `(M^•)^~` is `m`-pseudo-coherent, then every point of `Spec R` lies in some `D(g)` such that
`M^•_g` is `m`-pseudo-coherent over `R_g`. -/
theorem exists_basicOpen_isPseudoCoherentFrom_localizationAway
    (h : RingedSpace.IsPseudoCoherentComplexFrom
      (X := (Spec R).toRingedSpace) (tildeComplex M) m) (x : PrimeSpectrum R) :
    ∃ g : R, x ∈ PrimeSpectrum.basicOpen g ∧
      IsPseudoCoherentFrom ((localizationAwayFunctorAux.{u, u} g).obj
        (DerivedCategory.Q.obj M)) m := by
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := h x
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg, hgU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.isOpen
  obtain ⟨Q, hQ, β, hβ, hβ₀⟩ := RingedSpace.exists_restricted_approximation
    (show (standardOpen g) ≤ U from hgU) (tildeComplex M) m P hP α hα hα₀
  exact ⟨g, hg, (isPseudoCoherentFrom_localizationAway_of_approximation M m g Q hQ β hβ hβ₀).of_iso
    (localizationAwayQIso g M).symm⟩

/-- **Stacks 08E7, from sheaves to modules.**  If `(M^•)^~` is `m`-pseudo-coherent as an object of
`D(𝒪_{Spec R})`, then `M^•` is `m`-pseudo-coherent. -/
@[stacks 08E7 "m-pseudo-coherent, the direction from sheaves to modules"]
theorem isPseudoCoherentFrom_of_isPseudoCoherentFrom_tildeComplex
    (h : RingedSpace.IsPseudoCoherentFrom
      (X := (Spec R).toRingedSpace) (DerivedCategory.Q.obj (tildeComplex M)) m) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m := by
  have key := exists_basicOpen_isPseudoCoherentFrom_localizationAway M m
    (isPseudoCoherentComplexFrom_tildeComplex_of_isPseudoCoherentFrom M m h)
  have hspan : Ideal.span {g : R | IsPseudoCoherentFrom
      ((localizationAwayFunctorAux.{u, u} g).obj (DerivedCategory.Q.obj M)) m} = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hg, hPC⟩ := key ⟨p, hp.isPrime⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hg (hle (Ideal.subset_span hPC))
  obtain ⟨s, hs, hspan'⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  exact (isPseudoCoherentFrom_and_isPseudoCoherent_of_localization.{u, u}
    (fun i : s => (i : R)) (by simpa using hspan') (DerivedCategory.Q.obj M) m).1
    fun i => hs i.2

end DCAG.AffineTilde

end
