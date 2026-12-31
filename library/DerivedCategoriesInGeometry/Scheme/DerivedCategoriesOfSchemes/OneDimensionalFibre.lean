/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackAmplitude
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.NoDeformations.DerivedStalkHomology
public import Preliminaries.CohomologyOfSheaves.StalkAdicHomologyBridge
public import Preliminaries.DerivedCategories.Modules.FreeOfFibre
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.InvertibleOfStalkRankOne

/-!
# Complexes with one-dimensional fibres

Let $E$ be a complex in $D^b_{\mathrm{coh}}(X)$ on a locally Noetherian scheme $X$ and
$h \colon \operatorname{Spec}(K) \to X$ a point of $X$ with values in a field, with image $x$. If
$Lh^*E \cong \mathcal{O}[-i]$, then $E_x \cong \mathcal{O}_{X,x}[-i]$, and $x$ has an open
neighbourhood on which $\mathcal{H}^i(E)$ is free of rank one and the other cohomology sheaves of
$E$ vanish.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedStalk_iso_single`: the stalk.
* `AlgebraicGeometry.Scheme.Modules.exists_opens_restrict_iso_unit_and_disjoint_supp`: the
  neighbourhood.
* `AlgebraicGeometry.Scheme.Modules.exists_locallyConstant_of_forall_isClosed`: on a Jacobson
  scheme, the degrees of the closed points define a locally constant function.

## References

* [Stacks, Tags 0BCC, 0B8J]
-/

public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {K : Type u} [Field K] (h : Spec (.of K) ⟶ X)
  {E : DerivedCategory X.Modules}

/-- If $Lh^*E \cong \mathcal{O}[-i]$ for a point $h$ of $X$ with values in a field and image $x$,
then $E_x \cong \mathcal{O}_{X,x}[-i]$. -/
theorem nonempty_derivedStalk_iso_single (hE : boundedCoherentDerived X E) (i : ℤ)
    (e : (derivedPullbackModules h).obj E ≅
      (DerivedCategory.singleFunctor (Spec (.of K)).Modules i).obj
        (SheafOfModules.unit (Spec (.of K)).ringCatSheaf)) (p : Spec (.of K)) :
    Nonempty ((derivedStalkFunctor (h p)).obj E ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk (h p))) i).obj
        (ModuleCat.of (X.presheaf.stalk (h p)) (X.presheaf.stalk (h p)))) := by
  have hL : IsField ((Spec (.of K)).presheaf.stalk p) :=
    Subsingleton.elim (genericPoint (Spec (.of K))) p ▸ Field.toIsField (Spec (.of K)).functionField
  let := hL.toField
  have hM : DCAG.PseudoCoherence.IsPseudoCoherent ((derivedStalkFunctor (h p)).obj E) :=
    isPseudoCoherent_derivedStalk_of_finite_stalk_homology (h p) E hE.1.2
      fun j ↦ have := (hE.2 j).isFiniteType
        DCAG.StalkFiniteType.finite_stalk _ (h p)
  exact DerivedCategory.nonempty_iso_single_of_extendScalars_field (h.stalkMap p).hom hM i
    (((derivedPullbackStalkIso h p).app E).symm ≪≫ (derivedStalkFunctor p).mapIso e ≪≫
      ((modulesStalkFunctor (Spec (.of K)) p).mapDerivedCategorySingleFunctor i).app _ ≪≫
      (DerivedCategory.singleFunctor _ i).mapIso
        (DerivedPullbackAmplitude.modulesStalkUnitIso (Spec (.of K)) p))

/-- If the stalk of `E` at `x` is concentrated in degree `i`, then `x` is not in the support of the
other cohomology sheaves. -/
private theorem notMem_supp_homology_of_iso_single {X : Scheme.{u}} {E : DerivedCategory X.Modules}
    {x : X} {i : ℤ} {N : ModuleCat.{u} (X.presheaf.stalk x)}
    (e' : (derivedStalkFunctor x).obj E ≅ (DerivedCategory.singleFunctor _ i).obj N) {j : ℤ}
    (hj : j ≠ i) : x ∉ SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) :=
  fun hp ↦ by
    have h0 : IsZero ((DerivedCategory.homologyFunctor _ j).obj
        ((derivedStalkFunctor (x)).obj E)) := by
      refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ j).mapIso e')
      obtain hj | hj := lt_or_gt_of_ne hj
      · exact DerivedCategory.isZero_of_isGE _ i j hj
      · exact DerivedCategory.isZero_of_isLE _ i j hj
    have h1 := h0.of_iso ((derivedStalkCompHomologyIso (x) j).app E).symm
    have := (SheafOfModules.mem_supp_iff_nontrivial_stalk (R := X.ringCatSheaf) _ (x)).1 hp
    exact not_subsingleton_iff_nontrivial.2 this (ModuleCat.subsingleton_of_isZero h1)

/-- If $Lh^*E \cong \mathcal{O}[-i]$ for a point $h$ of $X$ with values in a field and image $x$,
then $x$ has an open neighbourhood $W$ with $\mathcal{H}^i(E)|_W \cong \mathcal{O}_W$ and
$\mathcal{H}^j(E)|_W = 0$ for $j \neq i$. -/
theorem exists_opens_restrict_iso_unit_and_disjoint_supp (hE : boundedCoherentDerived X E) (i : ℤ)
    (e : (derivedPullbackModules h).obj E ≅
      (DerivedCategory.singleFunctor (Spec (.of K)).Modules i).obj
        (SheafOfModules.unit (Spec (.of K)).ringCatSheaf)) (p : Spec (.of K)) :
    ∃ W : X.Opens, h p ∈ W ∧
      Nonempty (Scheme.Modules.restrict
          ((DerivedCategory.homologyFunctor X.Modules i).obj E) W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf) ∧
      ∀ j ≠ i, Disjoint (W : Set X)
        (SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E)) := by
  obtain ⟨e'⟩ := nonempty_derivedStalk_iso_single h hE i e p
  let H (j : ℤ) : X.Modules := (DerivedCategory.homologyFunctor X.Modules j).obj E
  obtain ⟨W, hW, eW⟩ := exists_restrict_iso_unit_of_stalk_linearEquiv (H i) (hE.2 i) (h p)
    (((derivedStalkCompHomologyIso (h p) i).app E).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso e' ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).app _).toLinearEquiv
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hE.1
  let C : Set X := ⋃ j ∈ (Finset.Icc a b).erase i, SheafOfModules.supp (H j)
  have hC : IsClosed C := isClosed_biUnion_finset fun j _ ↦
    have := (hE.2 j).isFiniteType
    SheafOfModules.isClosed_supp _
  have hpC : h p ∉ C := by
    simp only [C, Set.mem_iUnion, not_exists]
    exact fun j hj ↦ notMem_supp_homology_of_iso_single e' (Finset.ne_of_mem_erase hj)
  let W' : X.Opens := W ⊓ ⟨Cᶜ, hC.isOpen_compl⟩
  have hle : W' ≤ W := inf_le_left
  refine ⟨W', ⟨hW, hpC⟩, ⟨(restrictFunctorCongr (X.homOfLE_ι hle).symm).app (H i) ≪≫
    (restrictFunctorComp (X.homOfLE hle) W.ι).app (H i) ≪≫
    (restrictFunctor (X.homOfLE hle)).mapIso eW.some ≪≫ restrictUnitIso (X.homOfLE hle)⟩,
    fun j hj ↦ Set.disjoint_left.2 fun x hx hxj ↦ hx.2 ?_⟩
  refine Set.mem_biUnion (Finset.mem_erase.2 ⟨hj, Finset.mem_Icc.2 ?_⟩) hxj
  have hz (h0 : IsZero (H j)) : False :=
    Set.notMem_empty x ((SheafOfModules.supp_eq_empty_of_isZero h0).subset hxj)
  exact ⟨not_lt.1 fun h ↦ hz (ha j h), not_lt.1 fun h ↦ hz (hb j h)⟩

omit [IsLocallyNoetherian X] in
/-- A module which is isomorphic to the structure sheaf on an open set $W$ has all points of $W$ in
its support. -/
theorem subset_supp_of_restrict_iso_unit {W : X.Opens} {F : X.Modules}
    (e : F.restrict W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf) :
    (W : Set X) ⊆ SheafOfModules.supp F := by
  intro x hx
  let w : W.toScheme := ⟨x, hx⟩
  let T := toPresheaf W.toScheme ⋙ TopCat.Presheaf.stalkFunctor _ w
  let i := (DerivedPullbackAmplitude.modulesStalkUnitIso W.toScheme w).toLinearEquiv
  have h₁ : Nontrivial (T.obj (SheafOfModules.unit W.toScheme.ringCatSheaf)) :=
    i.toEquiv.nontrivial
  have h₂ : Nontrivial (T.obj (F.restrict W.ι)) :=
    (T.mapIso e).addCommGroupIsoToAddEquiv.toEquiv.nontrivial
  exact (SheafOfModules.mem_supp_iff_nontrivial_stalk (R := X.ringCatSheaf) F x).2
    (@Equiv.nontrivial _ _
      ((restrictStalkNatIso W.ι w).app F).addCommGroupIsoToAddEquiv.symm.toEquiv h₂)

omit [IsLocallyNoetherian X] in
/-- Let $X$ be a Jacobson scheme and $E$ a complex on $X$ such that every closed point $x$ has an
open neighbourhood on which $\mathcal{H}^{-m_x}(E)$ is free of rank one and the other cohomology
sheaves vanish. Then there is a locally constant function $s$ with $s(x) = m_x$ for every closed
point $x$, such that $\mathcal{H}^j(E)$ is free of rank one near the points of $s^{-1}(-j)$ and zero
on the complement. -/
theorem exists_locallyConstant_of_forall_isClosed [JacobsonSpace X] (E : DerivedCategory X.Modules)
    (m : {x : X // IsClosed ({x} : Set X)} → ℤ)
    (H : ∀ x, ∃ W : X.Opens, x.1 ∈ W ∧
      Nonempty (Scheme.Modules.restrict
          ((DerivedCategory.homologyFunctor X.Modules (-m x)).obj E) W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf) ∧
      ∀ j ≠ -m x, Disjoint (W : Set X)
        (SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E))) :
    ∃ s : LocallyConstant X ℤ, (∀ x, s x.1 = m x) ∧
      (∀ x, ∃ W : X.Opens, x ∈ W ∧ Nonempty (Scheme.Modules.restrict
          ((DerivedCategory.homologyFunctor X.Modules (-s x)).obj E) W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf)) ∧
      ∀ j, SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E) ⊆
        s ⁻¹' {-j} := by
  choose W hxW e hd using H
  have hcov (x : X) : ∃ c, x ∈ W c := by
    by_contra hx
    push Not at hx
    let Z : Set X := (⋃ c, (W c : Set X))ᶜ
    have hZ : IsClosed Z := (isOpen_iUnion fun c ↦ (W c).isOpen).isClosed_compl
    have hne : Z.Nonempty := ⟨x, by simpa [Z] using hx⟩
    obtain ⟨y, hyZ, hy⟩ := nonempty_inter_closedPoints hne hZ.isLocallyClosed
    exact hyZ (Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxW _⟩)
  have huniq {x : X} {c : {x : X // IsClosed ({x} : Set X)}} (hc : x ∈ W c) {j : ℤ}
      (hj : x ∈ SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E)) :
      j = -m c := by
    by_contra hne
    exact Set.disjoint_left.1 (hd c j hne) hc hj
  choose c hc using hcov
  have hs {x : X} {c' : {x : X // IsClosed ({x} : Set X)}} (hc' : x ∈ W c') : m (c x) = m c' :=
    neg_injective (huniq hc' (subset_supp_of_restrict_iso_unit (e (c x)).some (hc x)))
  let s : LocallyConstant X ℤ := ⟨fun x ↦ m (c x), IsLocallyConstant.iff_exists_open _ |>.2
    fun x ↦ ⟨W (c x), (W (c x)).isOpen, hc x, fun y hy ↦ hs hy⟩⟩
  exact ⟨s, fun x ↦ hs (hxW x), fun x ↦ ⟨W (c x), hc x, e (c x)⟩,
    fun j x hx ↦ (neg_eq_iff_eq_neg.1 (huniq (hc x) hx).symm)⟩

end AlgebraicGeometry.Scheme.Modules
