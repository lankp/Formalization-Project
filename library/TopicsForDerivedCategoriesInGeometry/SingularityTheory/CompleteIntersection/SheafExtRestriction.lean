/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunctionRestrict
public import Preliminaries.DerivedCategories.Functors.MapDerivedCategoryModelComp
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexShift
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtCocycleSections

/-!
# Restriction of sections of sheaf Ext to a smaller affine open subset

Let $X$ be a locally Noetherian scheme, $U' = \operatorname{Spec}(R') \subseteq U =
\operatorname{Spec}(R)$ affine open subsets and $E, F \in D^b_{\mathrm{coh}}(X)$.  The isomorphisms
$\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}(E|_U, F|_U[q])$ ([Lan26l, Section 2.6])
for $U$ and for $U'$ commute with restriction from $U$ to $U'$.

## Main definitions

* `DCAG.CompleteIntersection.restrictFunctorChartHom`: the isomorphism
  $(N|_U)|_{U'} \cong N|_{U'}$.
* `DCAG.CompleteIntersection.cocycleComponent`: the components of the cocycle defined by a
  cocycle of sections.
* `DCAG.CompleteIntersection.localHom`: the values of a section of $\mathcal{H}om^q(A, I)$.

## Main results

* `DCAG.CompleteIntersection.restrictFunctor_map_homRestrictOfCocycle`: the restriction of
  the morphism defined by a cocycle.
* `DCAG.CompleteIntersection.globalSectionsDerivedSheafExtHomRestrictLinearEquiv_restrict`:
  the isomorphisms commute with restriction.

## References

* [Lan26l], §2.6
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.Duality (restrictComplex)
open CochainComplex.HomComplex
open DCAG.SheafOfModules (ringedSite)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} {E F : DerivedCategory X.Modules}
  {A I : CochainComplex X.Modules ℤ} [hI : I.IsKInjective]
  (eA : DerivedCategory.Q.obj A ≅ E) (eI : DerivedCategory.Q.obj I ≅ F)
  {R R' : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j] (j' : Spec R' ⟶ X)
  [IsOpenImmersion j'] (a : R ⟶ R') [IsOpenImmersion (Spec.map a)]
  (ha : Spec.map a ≫ j = j') (q : ℤ)

/-- For $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$, the canonical
isomorphism $(N|_U)|_{U'} \to N|_{U'}$. -/
def restrictFunctorChartHom :
    Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.restrictFunctor (Spec.map a) ⟶
      Scheme.Modules.restrictFunctor j' :=
  (Scheme.Modules.restrictFunctorComp (Spec.map a) j).inv ≫
    (Scheme.Modules.restrictFunctorCongr ha).hom

/-- The morphism `restrictFunctorChartHom` is an isomorphism. -/
instance instIsIsoRestrictFunctorChartHom : IsIso (restrictFunctorChartHom j j' a ha) :=
  inferInstanceAs (IsIso ((Scheme.Modules.restrictFunctorComp (Spec.map a) j).inv ≫
    (Scheme.Modules.restrictFunctorCongr ha).hom))

include ha in
/-- An open subset of $U'$ has the same image in $X$ through $U$. -/
theorem image_chart (V : (Spec R').Opens) : j' ''ᵁ V = j ''ᵁ (Spec.map a) ''ᵁ V := by
  subst ha
  exact Scheme.Hom.comp_image _ _ _

/-- The isomorphism `restrictFunctorChartHom` is the identity on local sections. -/
theorem restrictFunctorChartHom_app_app (N : X.Modules) (V : (Spec R').Opens)
    (x : N.val.obj (op (j ''ᵁ (Spec.map a) ''ᵁ V))) :
    ((restrictFunctorChartHom j j' a ha).app N).app V x =
      N.presheaf.map (eqToHom (image_chart j j' a ha V)).op x := by
  have h : ((restrictFunctorChartHom j j' a ha).app N).app V x =
    N.presheaf.map (eqToHom (show j' ''ᵁ V = (Spec.map a ≫ j) ''ᵁ V by
        subst ha; rfl)).op
      (N.presheaf.map (eqToHom (Scheme.Hom.comp_image (Spec.map a) j V)).op x) := rfl
  exact h.trans (ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm x)

/-- The component $A^p|_U \to I^{p'}|_U$ of the cocycle defined by a cocycle of sections over $U$ of
$\mathcal{H}om^\bullet(A, I)$. -/
def cocycleComponent {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (c : (sectionsComplex R j (homComplex A I)).cycles q) (p p' : ℤ)
    (hp : p + q = p') : (Scheme.Modules.restrictFunctor j).obj (A.X p) ⟶
      (Scheme.Modules.restrictFunctor j).obj (I.X p') :=
  (cocycleOfCycle R j q A I c : Cochain (restrictComplex j A) (restrictComplex j I) q).v p p' hp

omit hI in
/-- `cocycleComponent q j c p p' hp` is the component from degree $p$ to degree $p'$ of the cocycle
`cocycleOfCycle R j q A I c`. -/
theorem cocycleComponent_eq {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (c : (sectionsComplex R j (homComplex A I)).cycles q) (p p' : ℤ) (hp : p + q = p') :
    cocycleComponent q j c p p' hp =
      (cocycleOfCycle R j q A I c : Cochain (restrictComplex j A) (restrictComplex j I) q).v
        p p' hp :=
  rfl

/-- The value $s(x) \in I^{p'}(V)$ of a section $s$ over $W$ of $\mathcal{H}om^q(A, I)$ at a section
$x \in A^p(V)$, for $V \subseteq W$. -/
def localHom (W : X.Opens) (s : ((homComplex A I).X q).val.obj (op W)) (p p' : ℤ) (hp : p + q = p')
    {V : X.Opens} (g : V ⟶ W) (x : (A.X p).val.obj (op V)) : (I.X p').val.obj (op V) :=
  ((AddCommGrpCat.Hom.hom (((RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).sectionsIso
      W).hom.f q) s).v p p' hp).val.app (op (Over.mk g)) x

omit hI in
/-- The value `localHom q W s p p' hp g x` is the value at $x$ of the component $A^p \to I^{p'}$
over $V$ of the cochain over $W$ that corresponds to $s$. -/
theorem localHom_eq (W : X.Opens) (s : ((homComplex A I).X q).val.obj (op W)) (p p' : ℤ)
    (hp : p + q = p') {V : X.Opens} (g : V ⟶ W) (x : (A.X p).val.obj (op V)) :
    localHom q W s p p' hp g x =
      ((AddCommGrpCat.Hom.hom (((RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).sectionsIso
        W).hom.f q) s).v p p' hp).val.app (op (Over.mk g)) x :=
  rfl

omit hI in
/-- The values of a section of $\mathcal{H}om^q(A, I)$ commute with restriction. -/
theorem localHom_map (W : X.Opens) (s : ((homComplex A I).X q).val.obj (op W)) (p p' : ℤ)
    (hp : p + q = p') {V V' : X.Opens} (g : V ⟶ W) (h : V' ⟶ V) (x : (A.X p).val.obj (op V)) :
    (I.X p').presheaf.map h.op (localHom q W s p p' hp g x) =
      localHom q W s p p' hp (h ≫ g) ((A.X p).presheaf.map h.op x) :=
  (PresheafOfModules.naturality_apply ((AddCommGrpCat.Hom.hom
    (((RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).sectionsIso
      W).hom.f q) s).v p p' hp).val (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g).op x).symm

omit hI in
/-- A section of $\mathcal{H}om^q(A, I)$ and its restriction have the same values. -/
theorem localHom_restrict {W W' : X.Opens} (f : W' ⟶ W) (s : ((homComplex A I).X q).val.obj (op W))
    (p p' : ℤ) (hp : p + q = p') {V : X.Opens} (g : V ⟶ W') (x : (A.X p).val.obj (op V)) :
    localHom q W s p p' hp (g ≫ f) x =
      localHom q W' (((homComplex A I).X q).presheaf.map f.op s) p p' hp g x :=
  (RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).restrict_natural f q p p' hp s g x

omit hI in
/-- The component `cocycleComponent` on local sections: it is the evaluation of the section. -/
theorem cocycleComponent_app {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (c : (sectionsComplex R j (homComplex A I)).cycles q) (p p' : ℤ) (hp : p + q = p')
    (V : (Spec R).Opens) (x : (A.X p).val.obj (op (j ''ᵁ V))) :
    (cocycleComponent q j c p p' hp).app V x =
      localHom q (j ''ᵁ ⊤) ((sectionsComplex R j (homComplex A I)).iCycles q c) p p' hp
        (j.opensFunctor.map (homOfLE le_top)) x :=
  cocycleOfCycle_v_app R j q c p p' hp V x

omit hI in
/-- The cocycle defined by the restriction to $U'$ of a section $c$ over $U$ is the restriction to
$U'$ of the cocycle defined by $c$. -/
theorem restrict_comp_cocycleComponent
    (c : (sectionsComplex R j (homComplex A I)).cycles q)
    (c' : (sectionsComplex R' j' (homComplex A I)).cycles q)
    (hc : sectionsChartRestrict j j' a ha _ ((sectionsComplex R j (homComplex A I)).iCycles q c) =
      (sectionsComplex R' j' (homComplex A I)).iCycles q c') (p p' : ℤ) (hp : p + q = p') :
    (Scheme.Modules.restrictFunctor (Spec.map a)).map (cocycleComponent q j c p p' hp) ≫
      (restrictFunctorChartHom j j' a ha).app (I.X p') =
    (restrictFunctorChartHom j j' a ha).app (A.X p) ≫ cocycleComponent q j' c' p p' hp := by
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  have h1 := cocycleComponent_app q j c p p' hp (Spec.map a ''ᵁ V) x
  have h2 := cocycleComponent_app q j' c' p p' hp V
    ((A.X p).presheaf.map (eqToHom (image_chart j j' a ha V)).op x)
  have h3 := restrictFunctorChartHom_app_app j j' a ha (I.X p') V
    ((cocycleComponent q j c p p' hp).app (Spec.map a ''ᵁ V) x)
  have h4 := restrictFunctorChartHom_app_app j j' a ha (A.X p) V x
  have h5 := localHom_map q (j ''ᵁ ⊤) ((sectionsComplex R j (homComplex A I)).iCycles q c) p p' hp
    (j.opensFunctor.map (homOfLE le_top)) (eqToHom (image_chart j j' a ha V)) x
  have h6 := localHom_restrict q (homOfLE (show j' ''ᵁ ⊤ ≤ j ''ᵁ ⊤ by
      rw [image_chart j j' a ha]; exact j.image_mono le_top))
    ((sectionsComplex R j (homComplex A I)).iCycles q c) p p' hp
    (j'.opensFunctor.map (homOfLE le_top))
    ((A.X p).presheaf.map (eqToHom (image_chart j j' a ha V)).op x)
  have h7 : (cocycleComponent q j' c' p p' hp).app V
      ((A.X p).presheaf.map (eqToHom (image_chart j j' a ha V)).op x) = (I.X p').presheaf.map
        (eqToHom (image_chart j j' a ha V)).op
          ((cocycleComponent q j c p p' hp).app (Spec.map a ''ᵁ V) x) := by
    rw [h2, h1, h5, ← hc, sectionsChartRestrict_apply]
    exact h6.symm
  refine h3.trans (h7.symm.trans ?_)
  exact (congrArg _ h4).symm

omit hI in
/-- Let $c$ be a cocycle of sections over $U$ of $\mathcal{H}om^\bullet(A, I)$ and $c'$ its
restriction to $U'$.  The restriction to $U'$ of the morphism $E|_U \to F|_U[q]$ defined by $c$ is
the morphism $E|_{U'} \to F|_{U'}[q]$ defined by $c'$. -/
theorem restrictFunctor_map_homRestrictOfCocycle
    (c : (sectionsComplex R j (homComplex A I)).cycles q)
    (c' : (sectionsComplex R' j' (homComplex A I)).cycles q)
    (hc : sectionsChartRestrict j j' a ha _ ((sectionsComplex R j (homComplex A I)).iCycles q c) =
      (sectionsComplex R' j' (homComplex A I)).iCycles q c') :
    (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.map
        (homRestrictOfCocycle eA eI R j q ((sectionsComplex R j (homComplex A I)).homologyπ q c)) ≫
      ((Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.commShiftIso q).hom.app _ ≫
        ((Functor.mapDerivedCategoryCompHom (restrictFunctorChartHom j j' a ha)).app F)⟦q⟧' =
    (Functor.mapDerivedCategoryCompHom (restrictFunctorChartHom j j' a ha)).app E ≫
      homRestrictOfCocycle eA eI R' j' q
        ((sectionsComplex R' j' (homComplex A I)).homologyπ q c') := by
  rw [homRestrictOfCocycle_homologyπ, homRestrictOfCocycle_homologyπ]
  simp only [restrictComplexIso_eq]
  refine Functor.mapDerivedCategory_map_classHom (restrictFunctorChartHom j j' a ha) eA eI q
    (Cocycle.equivHomShift.symm (cocycleOfCycle R j q A I c))
    (Cocycle.equivHomShift.symm (cocycleOfCycle R' j' q A I c')) fun i ↦ ?_
  have h := restrict_comp_cocycleComponent j j' a ha q c c' hc i (i + q) rfl
  have h1 := (cocycleOfCycle R j q A I c).equivHomShift_symm_f i
  have h2 := (cocycleOfCycle R' j' q A I c').equivHomShift_symm_f i
  exact (eq_whisker (congrArg _ h1) _).trans (h.trans (whisker_eq _ h2).symm)

omit [IsOpenImmersion (Spec.map a)] in
/-- A cocycle of sections over $U$ restricts to a cocycle of sections over $U'$. -/
theorem exists_cycle_restrict (M : CochainComplex X.Modules ℤ)
    (c : (sectionsComplex R j M).cycles q) :
    ∃ c' : (sectionsComplex R' j' M).cycles q,
      sectionsChartRestrict j j' a ha _ ((sectionsComplex R j M).iCycles q c) =
        (sectionsComplex R' j' M).iCycles q c' := by
  let s := sectionsChartRestrict j j' a ha _ ((cyclesSectionsIso R j q M).hom c)
  refine ⟨(cyclesSectionsIso R' j' q M).inv s, ?_⟩
  have h1 := ConcreteCategory.congr_hom (cyclesSectionsIso_hom_comp R j q M) c
  have h2 := ConcreteCategory.congr_hom
    ((Iso.inv_comp_eq _).2 (cyclesSectionsIso_hom_comp R' j' q M).symm) s
  exact (congrArg _ h1.symm).trans
    ((sectionsChartRestrict_naturality j j' a ha (M.iCycles q) _).trans h2.symm)

variable [IsLocallyNoetherian X] (E F)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

omit hI in
/-- For $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ affine open subsets of
$X$ and $E, F \in D^b_{\mathrm{coh}}(X)$, the isomorphisms $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong
\operatorname{Hom}(E|_U, F|_U[q])$ for $U$ and $U'$ commute with restriction. -/
theorem globalSectionsDerivedSheafExtHomRestrictLinearEquiv_restrict
    (σ : (sectionsChart j).obj (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)) :
    (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.map
        (globalSectionsDerivedSheafExtHomRestrictLinearEquiv E F hE hF R j q σ) ≫
      ((Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.commShiftIso q).hom.app _ ≫
        ((Functor.mapDerivedCategoryCompHom (restrictFunctorChartHom j j' a ha)).app F)⟦q⟧' =
    (Functor.mapDerivedCategoryCompHom (restrictFunctorChartHom j j' a ha)).app E ≫
      globalSectionsDerivedSheafExtHomRestrictLinearEquiv E F hE hF R' j' q
        (sectionsChartRestrict j j' a ha _ σ) := by
  obtain ⟨A, I, hI, hAI, ⟨eA⟩, ⟨eI⟩⟩ := exists_isKInjective_homComplex E F
  have h1 := isIso_sheafExtSectionOfCocycle eA eI R j q hE hF hAI
  obtain ⟨w, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h1).2 σ
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sectionsComplex R j (homComplex A I)).homologyπ q)).1 inferInstance w
  obtain ⟨c', hc⟩ := exists_cycle_restrict j j' a ha q (homComplex A I) c
  have h2 := sectionsChartRestrict_sheafExtSectionOfCocycle eA eI j q j' a ha c c' hc
  have h3 := homRestrictLinearEquiv_sheafExtSectionOfCocycle eA eI R j q hE hF
    ((sectionsComplex R j (homComplex A I)).homologyπ q c)
  have h4 := homRestrictLinearEquiv_sheafExtSectionOfCocycle eA eI R' j' q hE hF
    ((sectionsComplex R' j' (homComplex A I)).homologyπ q c')
  have h5 := restrictFunctor_map_homRestrictOfCocycle eA eI j j' a ha q c c' hc
  refine (eq_whisker (congrArg _ h3) _).trans (h5.trans (whisker_eq _ ?_))
  exact ((congrArg _ h2).trans h4).symm

end DCAG.CompleteIntersection
