/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/ProjectiveSectionsFlatAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.DevissageLocalizeAwayProjective
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.GlobalSectionsCompleteDevissage
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ShrinkingToBasicOpen
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSections05ID
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
import SchemeTheory.LimitsOfSchemes.CanonicalDescent
import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Projective sections after elementary étale neighbourhoods

Let $f : X → S$ be locally of finite presentation and let $F$ be a quasi-coherent
$\mathcal O_X$-module of finite presentation that is flat over $S$ at $x$. There are affine
elementary étale neighbourhoods $g : (X', x') → (X, x)$ and $(S', s') → (S, f(x))$ and a morphism
$X' → S'$ over $f$ that maps $x'$ to $s'$ such that $Γ(X', g^*F)$ is a projective
$Γ(S', \mathcal O_{S'})$-module.

## Main results

* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_projective_sections_of_isFlatOverAt`: the
  statement above
* `AlgebraicGeometry.flat_globalSections_of_isFlatOver`: if $F$ is flat over $S$, then its sections
  on an affine étale neighbourhood are flat over the functions on an affine étale neighbourhood of
  the base

## References

* [Stacks Project, Tag 05ID](https://stacks.math.columbia.edu/tag/05ID)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- An endomorphism of a sheaf of modules equal to the identity is the identity on global sections.
-/
private theorem app_top_apply_of_eq_id {Y : Scheme.{u}} {M : Y.Modules} {ψ : M ⟶ M} (h : ψ = 𝟙 M)
    (t : Γ(M, (⊤ : Y.Opens))) : (ψ.app ⊤).hom t = t := by
  subst h
  simp

/-- The isomorphism on global sections of an isomorphism of modules, linear over a ring that acts
through the global functions. -/
private def globalSectionsEquivOfIso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) {R : Type*}
    [CommRing R] (φ : R →+* Γ(Y, ⊤)) :
    letI : Module R Γ(M, (⊤ : Y.Opens)) := Module.compHom _ φ
    letI : Module R Γ(N, (⊤ : Y.Opens)) := Module.compHom _ φ
    Γ(M, (⊤ : Y.Opens)) ≃ₗ[R] Γ(N, (⊤ : Y.Opens)) :=
  letI : Module R Γ(M, (⊤ : Y.Opens)) := Module.compHom _ φ
  letI : Module R Γ(N, (⊤ : Y.Opens)) := Module.compHom _ φ
  { toFun := (e.hom.app ⊤).hom
    invFun := (e.inv.app ⊤).hom
    map_add' := map_add _
    map_smul' := fun r t => Scheme.Modules.Hom.app_smul e.hom (φ r) t
    left_inv := fun t => app_top_apply_of_eq_id e.hom_inv_id t
    right_inv := fun t => app_top_apply_of_eq_id e.inv_hom_id t }

/-- Projectivity of the global sections over a ring that acts through the global functions is
invariant under isomorphisms of modules. -/
private theorem projective_globalSections_of_iso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    {R : Type*} [CommRing R] (φ : R →+* Γ(Y, ⊤))
    (hM : letI : Module R Γ(M, (⊤ : Y.Opens)) := Module.compHom _ φ
      Module.Projective R Γ(M, (⊤ : Y.Opens))) :
    letI : Module R Γ(N, (⊤ : Y.Opens)) := Module.compHom _ φ
    Module.Projective R Γ(N, (⊤ : Y.Opens)) :=
  let : Module R Γ(M, (⊤ : Y.Opens)) := Module.compHom _ φ
  let : Module R Γ(N, (⊤ : Y.Opens)) := Module.compHom _ φ
  let := hM
  Module.Projective.of_equiv' (globalSectionsEquivOfIso e φ)

/-- Let `U` and `V` be affine étale neighbourhoods of `x` and `f x` with a morphism `U ⟶ V` over
`f`. If `F` is quasi-coherent and flat over `S`, then the global sections of its inverse image on
`U` are flat over `Γ(V, ⊤)`. -/
theorem flat_globalSections_of_isFlatOver {X S : Scheme.{u}} (f : X ⟶ S) {x : X}
    (V : EtaleNeighborhood S (f x)) (U : EtaleNeighborhood X x) (h : U.scheme ⟶ V.scheme)
    (hsq : h ≫ V.toBase = U.toBase ≫ f) [IsAffine U.scheme] [IsAffine V.scheme]
    (F : X.Modules) [F.IsQuasicoherent]
    (hflat : IsFlatOver f.toLRSHom.toShHom F) :
    letI : Module Γ(V.scheme, ⊤) Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) :=
      Module.compHom _ h.appTop.hom
    Module.Flat Γ(V.scheme, ⊤) Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) := by
  have hGq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := inferInstance
  have hflatG : IsFlatOver h.toLRSHom.toShHom ((Scheme.Modules.pullback U.toBase).obj F) := by
    intro y
    have h₁ : IsFlatOverAt (U.toBase ≫ f).toLRSHom.toShHom
        ((Scheme.Modules.pullback U.toBase).obj F) y :=
      (isFlatOverAt_iff_modulePullback_isFlatOverAt U.toBase f F y
        (Flat.stalkMap U.toBase y)).mp (hflat (U.toBase y))
    rw [← hsq] at h₁
    exact (isFlatOverAt_comp_iff_of_etale h V.toBase
      ((Scheme.Modules.pullback U.toBase).obj F) y).mp h₁
  have happ : h.appTop = h.appLE ⊤ ⊤ le_top := (Scheme.Hom.appLE_eq_app h).symm
  have hout := (isFlatOver_tfae h ((Scheme.Modules.pullback U.toBase).obj F)).out 1 2
  have hsec := hout.mp hflatG ⊤ (isAffineOpen_top U.scheme) ⊤ (isAffineOpen_top V.scheme) le_top
  rw [← happ] at hsec
  exact hsec

/-- Let `A` be a localization of `R` at `T` and let the `A`-module `N` be a localization of the
`R`-module `M`. If the localization `T⁻¹ M` is projective over `T⁻¹ R`, then `N` is projective over
`A`. -/
private theorem projective_of_isLocalizedModule {R M A N : Type*} [CommRing R] (T : Submonoid R)
    [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A] [IsLocalization T A] [AddCommGroup N]
    [Module R N] [Module A N] [IsScalarTower R A N] (g : M →ₗ[R] N) [IsLocalizedModule T g]
    (h : Module.Projective (Localization T) (LocalizedModule T M)) : Module.Projective A N := by
  let ε : Localization T ≃ₐ[R] A := IsLocalization.algEquiv T _ _
  let : Module (Localization T) N := Module.compHom N ε.toRingEquiv.toRingHom
  have : IsScalarTower R (Localization T) N := .of_algebraMap_smul fun r n ↦
    (congrArg (· • n) (ε.commutes r)).trans (algebraMap_smul A r n)
  have := Module.Projective.of_equiv' <| LinearEquiv.extendScalarsOfIsLocalization T
    (Localization T)
    (IsLocalizedModule.linearEquiv T (LocalizedModule.mkLinearMap T M) g)
  exact DCAG.AdicCompletion.SplitShortExact.projective_of_ringEquiv ε.toRingEquiv (AddEquiv.refl N)
    (fun _ _ ↦ rfl) this

/-- Let `U` and `V` be affine étale neighbourhoods with a morphism `h : U ⟶ V` over `f` and let `a`
be a function on `V`. If the sections of the inverse image of `F` on `U` are projective over
`Γ(V, ⊤)` after inverting `a`, then the sections on the basic open subscheme of `h^* a` are
projective over the functions on the basic open subscheme of `a`. -/
private theorem projective_sections_restrictBasicOpen {X S : Scheme.{u}} (f : X ⟶ S) {x : X}
    {V : EtaleNeighborhood S (f x)} {U : EtaleNeighborhood X x}
    [IsAffine U.scheme] [IsAffine V.scheme] (h : U.scheme ⟶ V.scheme) (F : X.Modules)
    [((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent]
    (a : Γ(V.scheme, ⊤)) (ha : V.point ∈ V.scheme.basicOpen a)
    (hproj :
      letI : Module Γ(V.scheme, ⊤) Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) :=
        Module.compHom _ h.appTop.hom
      Module.Projective (Localization.Away a)
        (LocalizedModule (Submonoid.powers a)
          Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤))) :
    letI : Module Γ((V.scheme.basicOpen a).toScheme, ⊤)
        Γ((Scheme.Modules.pullback
          ((U.scheme.basicOpen (h.appTop.hom a)).ι ≫ U.toBase)).obj F, ⊤) :=
      Module.compHom _ (restrictBasicOpenHom h a).appTop.hom
    Module.Projective Γ((V.scheme.basicOpen a).toScheme, ⊤)
      Γ((Scheme.Modules.pullback
        ((U.scheme.basicOpen (h.appTop.hom a)).ι ≫ U.toBase)).obj F, ⊤) := by
  let : Algebra Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) := h.appTop.hom.toAlgebra
  let : Module Γ(V.scheme, ⊤) Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) :=
    Module.compHom _ h.appTop.hom
  let P := (Scheme.Modules.pullback ((U.scheme.basicOpen (h.appTop.hom a)).ι ≫ U.toBase)).obj F
  let : Module Γ(U.scheme, ⊤) Γ(P, ⊤) := modulePullbackBasicOpenSections U.toBase F (h.appTop.hom a)
  let : Module Γ(V.scheme, ⊤) Γ(P, ⊤) :=
    Module.compHom _ ((U.scheme.basicOpen (h.appTop.hom a)).ι.appTop.hom.comp h.appTop.hom)
  have : IsScalarTower Γ(V.scheme, ⊤) Γ(U.scheme, ⊤)
      Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) Γ(P, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let g : Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) →ₗ[Γ(V.scheme, ⊤)] Γ(P, ⊤) :=
    (pullbackBasicOpenSectionsMap U.toBase F (h.appTop.hom a)).restrictScalars Γ(V.scheme, ⊤)
  have hg : IsLocalizedModule.Away a g :=
    isLocalizedModule_pullbackBasicOpenSectionsMap_base f h F a
  let : Algebra Γ(V.scheme, ⊤) Γ((V.scheme.basicOpen a).toScheme, ⊤) :=
    (V.scheme.basicOpen a).ι.appTop.hom.toAlgebra
  have : IsLocalization.Away a Γ((V.scheme.basicOpen a).toScheme, ⊤) :=
    V.isLocalization_away_restrictOpen_basicOpen a ha
  let : Module Γ((V.scheme.basicOpen a).toScheme, ⊤) Γ(P, ⊤) :=
    Module.compHom _ (restrictBasicOpenHom h a).appTop.hom
  have : IsScalarTower Γ(V.scheme, ⊤) Γ((V.scheme.basicOpen a).toScheme, ⊤) Γ(P, ⊤) :=
    .of_algebraMap_smul fun r t ↦ congrArg (· • t) (congrArg (fun φ : Γ(V.scheme, ⊤) ⟶
      Γ((U.scheme.basicOpen (h.appTop.hom a)).toScheme, ⊤) ↦ φ.hom r)
        (appTop_comp_restrictBasicOpenHom_appTop h a))
  exact projective_of_isLocalizedModule (Submonoid.powers a) g hproj

/-- Let `U` and `V` be affine elementary étale neighbourhoods with a morphism `h : U ⟶ V` over `f`
and let `a` be a function on `V` that does not vanish at the point. If the sections of the inverse
image of `F` on `U` are projective over `Γ(V, ⊤)` after inverting `a`, then there are such
neighbourhoods on which these sections are projective. -/
private theorem exists_projective_sections_of_away {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    {x : X} {V : EtaleNeighborhood S (f x)} {U : EtaleNeighborhood X x} (hV : V.IsElementary)
    (hU : U.IsElementary) [IsAffine U.scheme] [IsAffine V.scheme] (h : U.scheme ⟶ V.scheme)
    (hsq : h ≫ V.toBase = U.toBase ≫ f) (hpt : h U.point = V.point)
    [((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent] {a : Γ(V.scheme, ⊤)}
    (ha : U.point ∈ U.scheme.basicOpen (h.appTop.hom a))
    (hproj :
      letI : Module Γ(V.scheme, ⊤) Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤) :=
        Module.compHom _ h.appTop.hom
      Module.Projective (Localization.Away a)
        (LocalizedModule (Submonoid.powers a)
          Γ((Scheme.Modules.pullback U.toBase).obj F, ⊤))) :
    ∃ (V : EtaleNeighborhood S (f x))
      (U : EtaleNeighborhood X x) (h : U.scheme ⟶ V.scheme),
      V.IsElementary ∧ U.IsElementary ∧
        (h ≫ V.toBase = U.toBase ≫ f) ∧ (h U.point = V.point) ∧
        IsAffine U.scheme ∧ IsAffine V.scheme ∧
        (let M := (Scheme.Modules.pullback U.toBase).obj F
         letI : Module Γ(V.scheme, ⊤) Γ(M, ⊤) :=
           Module.compHom Γ(M, ⊤) h.appTop.hom
         Module.Projective Γ(V.scheme, ⊤) Γ(M, ⊤)) := by
  have hbV : V.point ∈ V.scheme.basicOpen a := by
    rwa [← hpt, ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top h a]
  obtain ⟨hV', hU', hVaff', hUaff', hsq', hpt'⟩ :=
    restrictBasicOpen_isAffineElementaryEtaleSquare (f := f) hV hU h hsq hpt a hbV
  exact ⟨V.restrictOpen _ hbV, U.restrictOpen _ ha, restrictBasicOpenHom h a, hV', hU', hsq', hpt',
    hUaff', hVaff', projective_sections_restrictBasicOpen f h F a hbV hproj⟩

/-- The statement of the main theorem for a module that is flat over `S`. -/
private theorem exists_projective_sections_of_isFlatOver
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFinitePresentation f] [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : IsFlatOver f.toLRSHom.toShHom F) :
    ∃ (V : EtaleNeighborhood S (f x))
      (U : EtaleNeighborhood X x) (h : U.scheme ⟶ V.scheme),
      V.IsElementary ∧ U.IsElementary ∧
        (h ≫ V.toBase = U.toBase ≫ f) ∧ (h U.point = V.point) ∧
        IsAffine U.scheme ∧ IsAffine V.scheme ∧
        (let M := (Scheme.Modules.pullback U.toBase).obj F
         letI : Module Γ(V.scheme, ⊤) Γ(M, ⊤) :=
           Module.compHom Γ(M, ⊤) h.appTop.hom
         Module.Projective Γ(V.scheme, ⊤) Γ(M, ⊤)) := by
  have : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  obtain ⟨V, U, h, hV, hU, hsq, hpt, hUaff, hVaff, hfth, hq, ht, ⟨D⟩⟩ :=
    exists_affine_elementaryEtaleNeighborhood_completeDevissageAt_globalSections f F x
  let : Algebra Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) := h.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) h hfth
  let M := (Scheme.Modules.pullback U.toBase).obj F
  have : Module.Finite Γ(U.scheme, ⊤) Γ(M, ⊤) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections _ (isAffineOpen_top U.scheme)
  let : Module Γ(V.scheme, ⊤) Γ(M, ⊤) := Module.compHom _ h.appTop.hom
  have : (U.scheme.isoSpec.hom U.point).asIdeal.IsPrime := (U.scheme.isoSpec.hom U.point).isPrime
  cases D with
  | empty hzero =>
    have : Subsingleton Γ(M, ⊤) := hzero
    have := Module.Free.of_subsingleton Γ(V.scheme, ⊤) Γ(M, ⊤)
    exact ⟨V, U, h, hV, hU, hsq, hpt, hUaff, hVaff, Module.Projective.of_free⟩
  | nonempty E =>
    have : Algebra.FinitePresentation Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) :=
      EtaleNeighborhood.algebraFinitePresentation_globalSections f V U h hsq
    have : Module.FinitePresentation Γ(U.scheme, ⊤) Γ(M, ⊤) :=
      DCAG.AlgebraicGeometry.ModuleLimits.finitePresentation_sectionsTop _
    have : IsScalarTower Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
    have : Module.Flat Γ(V.scheme, ⊤) Γ(M, ⊤) :=
      flat_globalSections_of_isFlatOver f V U h hsq F hflat
    obtain ⟨a, ha, hproj⟩ := E.exists_away_projective
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_under, RingHom.algebraMap_toAlgebra] at ha
    exact exists_projective_sections_of_away f F hV hU h hsq hpt
      ((U.scheme.map_PrimeSpectrum_basicOpen_of_affine (h.appTop.hom a)).le ha) hproj

/-- Let `f : X ⟶ S` be locally of finite presentation and let `F` be a quasi-coherent module of
finite presentation that is flat over `S` at `x`. There are affine elementary étale neighbourhoods
`U` of `x` and `V` of `f x` with a morphism `U ⟶ V` over `f` that maps the point of `U` to the point
of `V` such that the global sections of the inverse image of `F` on `U` are a projective
`Γ(V, ⊤)`-module. -/
@[stacks 05ID]
theorem exists_elementaryEtaleNeighborhood_projective_sections_of_isFlatOverAt
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFinitePresentation f] [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x) :
    ∃ (V : EtaleNeighborhood S (f x))
      (U : EtaleNeighborhood X x) (h : U.scheme ⟶ V.scheme),
      V.IsElementary ∧ U.IsElementary ∧
        (h ≫ V.toBase = U.toBase ≫ f) ∧ (h U.point = V.point) ∧
        IsAffine U.scheme ∧ IsAffine V.scheme ∧
        (let M := (Scheme.Modules.pullback U.toBase).obj F
         letI : Module Γ(V.scheme, ⊤) Γ(M, ⊤) :=
           Module.compHom Γ(M, ⊤) h.appTop.hom
         Module.Projective Γ(V.scheme, ⊤) Γ(M, ⊤)) := by
  let O : X.Opens := ⟨{y | IsFlatOverAt f.toLRSHom.toShHom F y}, isOpen_setOf_flatOverAt f F⟩
  have hO := EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion O.ι ⟨x, hflat⟩
  have hF : IsFlatOver (O.ι ≫ f).toLRSHom.toShHom ((Scheme.Modules.pullback O.ι).obj F) := fun y ↦
    (isFlatOverAt_iff_modulePullback_isFlatOverAt O.ι f F y (Flat.stalkMap O.ι y)).mp y.2
  obtain ⟨V, U, h, hV, hU, hsq, hpt, hUaff, hVaff, hproj⟩ :=
    exists_projective_sections_of_isFlatOver (O.ι ≫ f) _ ⟨x, hflat⟩ hF
  exact ⟨V, (EtaleNeighborhood.ofEtale O.ι ⟨x, hflat⟩).comp U, h, hV, hO.comp hU,
    hsq.trans (Category.assoc _ _ _).symm, hpt, hUaff, hVaff,
    projective_globalSections_of_iso ((Scheme.Modules.pullbackComp U.toBase O.ι).app F)
      h.appTop.hom hproj⟩

end AlgebraicGeometry

end
