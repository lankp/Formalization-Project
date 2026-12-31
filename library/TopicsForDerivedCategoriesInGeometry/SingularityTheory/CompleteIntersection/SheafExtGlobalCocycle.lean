/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.LocalToGlobal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtRestriction

/-!
# The edge morphism of the local-to-global spectral sequence and restriction to an open subset

Let $X$ be a locally Noetherian scheme, $j \colon U = \operatorname{Spec}(R) \to X$ an open
immersion and $E, F \in D^b_{\mathrm{coh}}(X)$.  The edge morphism $\operatorname{Hom}(E, F[q]) \to
\Gamma(X, \mathcal{E}xt^q(E, F))$ of the local-to-global spectral sequence, followed by the
restriction of sections to $U$ and by $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong
\operatorname{Hom}(E|_U, F|_U[q])$, is the restriction of morphisms: this is seen on the cocycles of
global sections of $\mathcal{H}om^\bullet(A, I)$ for representatives $A$ of $E$ and $I$ of $F$.
Consequently, when the first two maps are bijective, so is $\operatorname{Hom}(E, F[q]) \to
\operatorname{Hom}(E|_U, F|_U[q])$.

## Main definitions

* `DCAG.CompleteIntersection.sectionsToChart`: the restriction
  $\Gamma(X, N) \to \Gamma(U, N)$.
* `DCAG.CompleteIntersection.homOfGlobalCycle` and
  `DCAG.CompleteIntersection.sheafExtSectionOfGlobalCycle`: the morphism $E \to F[q]$ and
  the global section of $\mathcal{E}xt^q(E, F)$ defined by a cocycle of global sections.

## Main results

* `DCAG.CompleteIntersection.sectionsToChart_sheafExtSectionOfGlobalCycle` and
  `DCAG.CompleteIntersection.restrictFunctor_map_homOfGlobalCycle`: the restrictions to $U$
  of the section and of the morphism defined by a cocycle.
* `DCAG.CompleteIntersection.map_bijective_restrictFunctor_of_isIso_localToGlobalEdge`: the
  bijectivity of the restriction of morphisms.

## References

* [Lan26l], §2.6 and Lemma 3.1
* [Stacks, Tags 08DL, 0B6A, 0BKZ]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CochainComplex.HomComplex
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison
open DCAG.SheafOfModules (ringedSite)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}}

/-- The restriction $\Gamma(X, N) \to \Gamma(U, N)$ of sections of a module along an open immersion
$j \colon U = \operatorname{Spec}(R) \to X$. -/
def sectionsToChart {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j] (N : X.Modules) :
    N.val.obj (op ⊤) →+ (sectionsChart j).obj N :=
  (N.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op).hom

/-- `sectionsToChart j N` sends a section $s$ of $N$ over $X$ to its restriction to the image of
$j$. -/
theorem sectionsToChart_apply {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (N : X.Modules) (s : N.val.obj (op ⊤)) :
    sectionsToChart j N s = N.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op s := rfl

/-- The restriction of sections is natural in the module. -/
theorem sectionsToChart_naturality {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    {N N' : X.Modules} (f : N ⟶ N') (s : N.val.obj (op ⊤)) :
    sectionsToChart j N' (f.val.app (op ⊤) s) = (sectionsChart j).map f (sectionsToChart j N s) :=
  (ConcreteCategory.congr_hom (f.mapPresheaf.naturality _) s).symm

/-- The global sections of a module, as a module over $\Gamma(X, \mathcal{O}_X)$, for the site of
open subsets of $X$.  It is an abbreviation so that the lemmas on
`AlgebraicGeometry.RingedSite.sectionsOverRing` apply. -/
abbrev siteGlobalSections (X : Scheme.{u}) : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  RingedSite.sectionsOverRing (ringedSite X.sheaf) (T := (⊤ : Opens X.toTopCat))
    (RingHom.id Γ(X, ⊤))

/-- The functor of global sections is additive. -/
instance instAdditiveSiteGlobalSections : (siteGlobalSections X).Additive :=
  inferInstanceAs (Scheme.Modules.globalSections X ⋙
    ModuleCat.restrictScalars (RingHom.id Γ(X, ⊤))).Additive

/-- The functor of global sections is left exact. -/
instance instPreservesFiniteLimitsSiteGlobalSections :
    PreservesFiniteLimits (siteGlobalSections X) :=
  inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.globalSections X ⋙
    ModuleCat.restrictScalars (RingHom.id Γ(X, ⊤))))

/-- The complex of global sections of $\mathcal{H}om^\bullet(A, I)$.  It is an abbreviation so that
the lemmas on `AlgebraicGeometry.RingedSite.sectionsHomComplex` apply. -/
abbrev globalHomComplex (A I : CochainComplex X.Modules ℤ) :
    CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ :=
  RingedSite.sectionsHomComplex (ringedSite X.sheaf) (T := (⊤ : Opens X.toTopCat))
    (RingHom.id Γ(X, ⊤)) A I

variable {E F : DerivedCategory X.Modules} {A I : CochainComplex X.Modules ℤ}
  [hI : I.IsKInjective] (eA : DerivedCategory.Q.obj A ≅ E) (eI : DerivedCategory.Q.obj I ≅ F)
  (q : ℤ)

/-- The cocycle of $\operatorname{Hom}^\bullet(A, I)$ defined by a cocycle of global sections of
$\mathcal{H}om^\bullet(A, I)$. -/
def cocycleOfGlobalCycle (c : (globalHomComplex A I).cycles q) : Cocycle A I q :=
  RingedSite.cocycleOfSection (ringedSite X.sheaf) (T := (⊤ : Opens X.toTopCat)) isTerminalTop
    (RingHom.id Γ(X, ⊤)) A I q c

/-- The morphism $E \to F[q]$ defined by a cocycle of global sections of $\mathcal{H}om^\bullet(A,
I)$. -/
def homOfGlobalCycle (c : (globalHomComplex A I).cycles q) : E ⟶ F⟦q⟧ :=
  eA.inv ≫ (DerivedCategory.Q.map (Cocycle.equivHomShift.symm (cocycleOfGlobalCycle q c)) ≫
    (DerivedCategory.Q.commShiftIso q).hom.app I) ≫ eI.hom⟦q⟧'

/-- The global section of $\mathcal{E}xt^q(E, F)$ defined by a cocycle of global sections of
$\mathcal{H}om^\bullet(A, I)$. -/
def sheafExtSectionOfGlobalCycle (c : (globalHomComplex A I).cycles q) :
    (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q).val.obj (op ⊤) :=
  (cyclesToSheafExt eA eI q).val.app (op ⊤)
    (cyclesComparison (siteGlobalSections X) (homComplex A I) q c)

omit hI in
/-- The components of `cocycleOfGlobalCycle` on local sections. -/
theorem cocycleOfGlobalCycle_v_app (c : (globalHomComplex A I).cycles q) (p p' : ℤ)
    (hp : p + q = p') (V : X.Opens) (x : (A.X p).val.obj (op V)) :
    ((cocycleOfGlobalCycle q c : Cochain A I q).v p p' hp).val.app (op V) x =
      localHom q ⊤ ((globalHomComplex A I).iCycles q c) p p' hp (homOfLE le_top) x := by
  refine Eq.trans ?_ (localHom_eq q ⊤ ((globalHomComplex A I).iCycles q c) p p' hp
    (homOfLE le_top) x).symm
  exact RingedSite.cocycleOfSection_v_app (ringedSite X.sheaf) (T := (⊤ : Opens X.toTopCat))
    isTerminalTop (RingHom.id Γ(X, ⊤)) A I q c p p' hp V x

variable {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]

omit hI in
/-- A cocycle of global sections restricts to a cocycle of sections over $U$. -/
theorem exists_cycle_sectionsToChart (c : (globalHomComplex A I).cycles q) :
    ∃ c' : (sectionsComplex R j (homComplex A I)).cycles q,
      sectionsToChart j _ ((globalHomComplex A I).iCycles q c) =
        (sectionsComplex R j (homComplex A I)).iCycles q c' := by
  let s := sectionsToChart j _ (cyclesComparison (siteGlobalSections X) (homComplex A I) q c)
  refine ⟨(cyclesSectionsIso R j q (homComplex A I)).inv s, ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (cyclesComparison_comp_map_iCycles (siteGlobalSections X) (homComplex A I) q) c
  have h2 := ConcreteCategory.congr_hom
    ((Iso.inv_comp_eq _).2 (cyclesSectionsIso_hom_comp R j q (homComplex A I)).symm) s
  exact (congrArg _ h1.symm).trans
    ((sectionsToChart_naturality j ((homComplex A I).iCycles q) _).trans h2.symm)

/-- Let $c$ be a cocycle of global sections of $\mathcal{H}om^\bullet(A, I)$ and $c'$ its
restriction to $U$.  The global section of $\mathcal{E}xt^q(E, F)$ defined by $c$ restricts to the
section over $U$ defined by $c'$. -/
theorem sectionsToChart_sheafExtSectionOfGlobalCycle (c : (globalHomComplex A I).cycles q)
    (c' : (sectionsComplex R j (homComplex A I)).cycles q)
    (hc : sectionsToChart j _ ((globalHomComplex A I).iCycles q c) =
      (sectionsComplex R j (homComplex A I)).iCycles q c') :
    sectionsToChart j _ (sheafExtSectionOfGlobalCycle eA eI q c) =
      sheafExtSectionOfCocycle eA eI R j q
        ((sectionsComplex R j (homComplex A I)).homologyπ q c') := by
  have h1 := ConcreteCategory.congr_hom (homologyπ_comp_sheafExtSectionOfCocycle eA eI R j q) c'
  have h2 := ConcreteCategory.congr_hom
    (cyclesComparison_comp_map_iCycles (siteGlobalSections X) (homComplex A I) q) c
  have h3 := ConcreteCategory.congr_hom (cyclesSectionsIso_hom_comp R j q (homComplex A I)) c'
  have h4 : sectionsToChart j _ (cyclesComparison (siteGlobalSections X) (homComplex A I) q c) =
      (cyclesSectionsIso R j q (homComplex A I)).hom c' := by
    apply sectionsChart_map_injective j ((homComplex A I).iCycles q)
    refine (sectionsToChart_naturality j ((homComplex A I).iCycles q) _).symm.trans ?_
    exact (congrArg _ h2).trans (hc.trans h3.symm)
  refine (sectionsToChart_naturality j (cyclesToSheafExt eA eI q) _).trans ?_
  exact (congrArg _ h4).trans h1.symm

omit hI in
/-- Let $c$ be a cocycle of global sections of $\mathcal{H}om^\bullet(A, I)$ and $c'$ its
restriction to $U$.  The restriction to $U$ of the morphism $E \to F[q]$ defined by $c$ is the
morphism $E|_U \to F|_U[q]$ defined by $c'$. -/
theorem restrictFunctor_map_homOfGlobalCycle (c : (globalHomComplex A I).cycles q)
    (c' : (sectionsComplex R j (homComplex A I)).cycles q)
    (hc : sectionsToChart j _ ((globalHomComplex A I).iCycles q c) =
      (sectionsComplex R j (homComplex A I)).iCycles q c') :
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory.map (homOfGlobalCycle eA eI q c) ≫
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.commShiftIso q).hom.app F =
      homRestrictOfCocycle eA eI R j q
        ((sectionsComplex R j (homComplex A I)).homologyπ q c') := by
  rw [homRestrictOfCocycle_homologyπ, restrictComplexIso_eq, restrictComplexIso_eq]
  refine Functor.mapDerivedCategory_map_classHom_comp_commShiftIso eA eI q
    (Cocycle.equivHomShift.symm (cocycleOfGlobalCycle q c))
    (Cocycle.equivHomShift.symm (cocycleOfCycle R j q A I c')) fun i ↦ ?_
  have h1 := (cocycleOfGlobalCycle q c).equivHomShift_symm_f i
  have h2 := (cocycleOfCycle R j q A I c').equivHomShift_symm_f i
  refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  have h3 := cocycleOfGlobalCycle_v_app q c i (i + q) rfl (j ''ᵁ V) x
  have h4 := cocycleComponent_app q j c' i (i + q) rfl V x
  rw [cocycleComponent_eq] at h4
  have h5 := localHom_restrict q (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤))
    ((globalHomComplex A I).iCycles q c) i (i + q) rfl (j.opensFunctor.map (homOfLE le_top)) x
  refine h3.trans (h5.trans (Eq.trans ?_ h4.symm))
  exact congrArg (fun s ↦ localHom q (j ''ᵁ ⊤) s i (i + q) rfl _ x) hc

/-- Every morphism $E \to F[q]$ is defined by a cocycle of global sections of
$\mathcal{H}om^\bullet(A, I)$. -/
theorem homOfGlobalCycle_surjective : Function.Surjective (homOfGlobalCycle eA eI q) := by
  intro u
  let v : DerivedCategory.Q.obj A ⟶ (DerivedCategory.Q.obj I)⟦q⟧ := eA.hom ≫ u ≫ eI.inv⟦q⟧'
  have hv : eA.inv ≫ v ≫ eI.hom⟦q⟧' = u := by simp [v, ← Functor.map_comp]
  obtain ⟨w, hw⟩ := (@RingedSite.homOfHomologySections_bijective (ringedSite X.sheaf)
    (⊤ : Opens X.toTopCat) isTerminalTop _ _ (RingHom.id Γ(X, ⊤)) _ _ A I hI q).2 v
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((globalHomComplex A I).homologyπ q)).1
    inferInstance w
  refine ⟨c, ?_⟩
  have h := (RingedSite.homOfHomologySections_homologyπ (ringedSite X.sheaf)
    (T := (⊤ : Opens X.toTopCat)) isTerminalTop (RingHom.id Γ(X, ⊤)) A I q c).symm.trans hw
  exact (whisker_eq _ (eq_whisker h _)).trans hv

omit hI in
/-- A cocycle of global sections of $\mathcal{H}om^\bullet(A, I)$ whose class is zero defines the
morphism zero. -/
theorem homOfGlobalCycle_eq_zero (c : (globalHomComplex A I).cycles q)
    (hc : (globalHomComplex A I).homologyπ q c = 0) : homOfGlobalCycle eA eI q c = 0 := by
  have h := RingedSite.homOfHomologySections_homologyπ (ringedSite X.sheaf)
    (T := (⊤ : Opens X.toTopCat)) isTerminalTop (RingHom.id Γ(X, ⊤)) A I q c
  have h0 : RingedSite.homOfHomologySections (ringedSite X.sheaf) (T := (⊤ : Opens X.toTopCat))
      isTerminalTop (RingHom.id Γ(X, ⊤)) A I q 0 = 0 :=
    RingedSite.homOfHomologySections_zero (ringedSite X.sheaf) isTerminalTop _ A I q
  rw [homOfGlobalCycle]
  refine (whisker_eq _ (eq_whisker (h.symm.trans ((congrArg _ hc).trans h0)) _)).trans ?_
  exact (whisker_eq _ zero_comp).trans comp_zero

include eA eI in
/-- When the edge morphism $\operatorname{Hom}(E, F[q]) \to \Gamma(X, \mathcal{E}xt^q(E, F))$ of the
local-to-global spectral sequence is an isomorphism and $\mathcal{H}om^\bullet(A, I)$ is
K-injective, the comparison $H^q(\Gamma(X, \mathcal{H}om^\bullet(A, I))) \to \Gamma(X,
\mathcal{H}^q(\mathcal{H}om^\bullet(A, I)))$, which sends the class of a cocycle to the section
which it defines, is an isomorphism. -/
theorem isIso_homologyComparison_of_isIso_localToGlobalEdge
    (hAI : CochainComplex.IsKInjective (homComplex A I)) (hedge : IsIso (localToGlobalEdge E F q)) :
    IsIso (homologyComparison (siteGlobalSections X) (homComplex A I) q) := by
  rw [localToGlobalEdge_eq] at hedge
  let T := (DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence X.toRingedSpace
    (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).truncation
  have h := isIso_homologyComparison_of_isIso_homologyRightDerivedGlobalSectionsEdge X T.RΓ T.α
    T.isRightDerived q (homComplex A I) hAI
      ((NatTrans.isIso_app_iff_of_iso _ (derivedSheafHomModelIso eA eI)).2 hedge)
  obtain ⟨h1, h2⟩ := (isIso_homologyComparison_iff _ _ _).1 h
  have h3 := h1.map (ModuleCat.restrictScalars (RingHom.id Γ(X, ⊤)))
  have h4 := (ModuleCat.restrictScalars (RingHom.id Γ(X, ⊤))).map_epi
    (cyclesHomologyShortComplex (Scheme.Modules.globalSections X) (homComplex A I) q).g
  exact (isIso_homologyComparison_iff _ _ _).2 ⟨h3, h4⟩

/-- When $H^q(\Gamma(X, \mathcal{H}om^\bullet(A, I))) \to \Gamma(X,
\mathcal{H}^q(\mathcal{H}om^\bullet(A, I)))$ is an isomorphism, the map from classes of cocycles of
global sections to global sections of $\mathcal{E}xt^q(E, F)$ is bijective. -/
theorem exists_bijective_sheafExtSectionOfGlobalCycle
    (h : IsIso (homologyComparison (siteGlobalSections X) (homComplex A I) q)) :
    ∃ β : (globalHomComplex A I).homology q →+
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q).val.obj (op ⊤),
      Function.Bijective β ∧ ∀ c, β ((globalHomComplex A I).homologyπ q c) =
        sheafExtSectionOfGlobalCycle eA eI q c := by
  let θ : (homComplex A I).homology q ≅ DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q :=
    ((DerivedCategory.homologyFunctorFactors X.Modules q).app _).symm ≪≫
      (DerivedCategory.homologyFunctor X.Modules q).mapIso (derivedSheafHomModelIso eA eI)
  let g := homologyComparison (siteGlobalSections X) (homComplex A I) q ≫
    (siteGlobalSections X).map θ.hom
  have hg : IsIso g := IsIso.comp_isIso' h ((siteGlobalSections X).mapIso θ).isIso_hom
  refine ⟨g.hom.toAddMonoidHom, (ConcreteCategory.isIso_iff_bijective g).1 hg, fun c ↦ ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (homologyπ_comp_homologyComparison (siteGlobalSections X) (homComplex A I) q) c
  have h2 : cyclesToSheafExt eA eI q = (homComplex A I).homologyπ q ≫ θ.hom :=
    cyclesToSheafExt_eq eA eI q
  rw [sheafExtSectionOfGlobalCycle, h2]
  exact congrArg ((siteGlobalSections X).map θ.hom) h1

variable (E F) in
/-- Let $X$ be a locally Noetherian scheme, $j \colon U = \operatorname{Spec}(R) \to X$ an open
immersion, $E, F \in D^b_{\mathrm{coh}}(X)$ and $q$ an integer.  When the edge morphism
$\operatorname{Hom}(E, F[q]) \to \Gamma(X, \mathcal{E}xt^q(E, F))$ of the local-to-global spectral
sequence and the restriction $\Gamma(X, \mathcal{E}xt^q(E, F)) \to \Gamma(U, \mathcal{E}xt^q(E,
F))$ are isomorphisms, the restriction of morphisms $\operatorname{Hom}(E, F[q]) \to
\operatorname{Hom}(E|_U, F[q]|_U)$ is bijective: it is the composite of these two with $\Gamma(U,
\mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}(E|_U, F|_U[q])$. -/
theorem map_bijective_restrictFunctor_of_isIso_localToGlobalEdge [IsLocallyNoetherian X]
    (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
    (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)
    (hedge : IsIso (localToGlobalEdge E F q))
    (hsec : Function.Bijective
      (sectionsToChart j (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q))) :
    Function.Bijective
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.map : (E ⟶ F⟦q⟧) → _) := by
  obtain ⟨A, I, hI, hAI, ⟨eA⟩, ⟨eI⟩⟩ := exists_isKInjective_homComplex E F
  obtain ⟨β, hβ, hβc⟩ := exists_bijective_sheafExtSectionOfGlobalCycle eA eI q
    (isIso_homologyComparison_of_isIso_localToGlobalEdge eA eI q hAI hedge)
  let γ := globalSectionsDerivedSheafExtHomRestrictLinearEquiv E F hE hF R j q
  let s := ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.commShiftIso q).app F
  have key (c : (globalHomComplex A I).cycles q) :
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory.map (homOfGlobalCycle eA eI q c) ≫
        s.hom = γ (sectionsToChart j _ (β ((globalHomComplex A I).homologyπ q c))) := by
    obtain ⟨c', hc⟩ := exists_cycle_sectionsToChart q j c
    rw [hβc, sectionsToChart_sheafExtSectionOfGlobalCycle eA eI q j c c' hc]
    exact (restrictFunctor_map_homOfGlobalCycle eA eI q j c c' hc).trans
      (homRestrictLinearEquiv_sheafExtSectionOfCocycle eA eI R j q hE hF _).symm
  constructor
  · refine (injective_iff_map_eq_zero
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.mapAddHom)).2 fun u hu ↦ ?_
    obtain ⟨c, rfl⟩ := homOfGlobalCycle_surjective eA eI q u
    have h0 : γ (sectionsToChart j _ (β ((globalHomComplex A I).homologyπ q c))) = 0 :=
      (key c).symm.trans ((eq_whisker hu _).trans zero_comp)
    refine homOfGlobalCycle_eq_zero eA eI q c (hβ.1 (hsec.1 (γ.injective ?_)))
    rw [h0, map_zero, map_zero, map_zero]
  · intro v
    obtain ⟨σ, hσ⟩ := γ.surjective (v ≫ s.hom)
    obtain ⟨t, rfl⟩ := hsec.2 σ
    obtain ⟨w, rfl⟩ := hβ.2 t
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((globalHomComplex A I).homologyπ q)).1
      inferInstance w
    exact ⟨homOfGlobalCycle eA eI q c, (cancel_mono s.hom).1 ((key c).trans hσ)⟩

end DCAG.CompleteIntersection
