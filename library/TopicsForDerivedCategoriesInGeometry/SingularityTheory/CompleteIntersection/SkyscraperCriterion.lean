/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupportSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointDetection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointSheaf
public import Preliminaries.DerivedCategories.Modules.ExtremalCohomologyHom
public import Preliminaries.Tags.Attribute
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.Orlov.SkyscraperUnit
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.TopDegreeCoherentFiniteness.SupportedDevissage
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Skyscraper

import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support

/-!
# Objects isomorphic to a shift of the residue field of a closed point

Let $X$ be a Noetherian scheme and $E$ a nonzero object of $D^b_{\mathrm{coh}}(X)$ whose support
is a finite set of closed points. If $\operatorname{Hom}(E, E[i]) = 0$ for all $i < 0$ and the
endomorphism ring of $E$ is a field, then $E$ is a shift of
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ for a closed point $x$ of $X$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_epi_mono_residueFieldSkyscraperSheaf`: a nonzero
  coherent module supported at a point $x$ has $\kappa(x)$ as a quotient and as a submodule.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_skyscraperObj_shift`: the criterion.
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.DerivedVarieties.Orlov
open AlgebraicGeometry.TopDegreeFiniteness (supp_pushforward_submodule_eq_range)
open DCAG.AlgebraicGeometry.CoherentDevissage
  (exists_filtration_by_integral_ideal_pushforwards)
open DCAG.CompleteIntersection (skyscraperObj skyscraperObjIsoSingle)

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- The residue field of a local ring is a simple module. -/
private theorem isSimpleModule_residueFieldObj : IsSimpleModule A (residueFieldObj A) := by
  unfold residueFieldObj residueFieldModuleCat
  have hsurj : Function.Surjective (algebraMap A (IsLocalRing.maximalIdeal A).ResidueField) := by
    rw [IsScalarTower.algebraMap_eq A (A ⧸ IsLocalRing.maximalIdeal A)]
    exact (IsLocalRing.maximalIdeal A).bijective_algebraMap_quotient_residueField.2.comp
      Ideal.Quotient.mk_surjective
  exact (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective hsurj).2 inferInstance

end Local

variable {X : Scheme.{u}}

/-- On a reduced scheme with one point, a nonzero sheaf of ideals is the skyscraper sheaf of the
residue field. -/
private theorem nonempty_iso_of_mono_unit {Z : Scheme.{u}} [Subsingleton Z] [IsReduced Z] (z : Z)
    {I : Z.Modules} (f : I ⟶ SheafOfModules.unit Z.ringCatSheaf) [Mono f] (hI : ¬ IsZero I) :
    Nonempty (I ≅ residueFieldSkyscraperSheaf Z z) := by
  have h := isIso_unitToResidueFieldSkyscraperSheaf Z z
  let g : I ⟶ residueFieldSkyscraperSheaf Z z := f ≫ unitToResidueFieldSkyscraperSheaf Z z
  have hg : Mono g := mono_comp' ‹_› h.mono_of_iso
  suffices h : @IsIso (_root_.SheafOfModules Z.ringCatSheaf) _ _ _ g from ⟨@asIso _ _ _ _ g h⟩
  refine (SheafOfModules.isIso_iff_forall_isIso_stalkFunctor_map Z.ringCatSheaf g).2 fun y ↦ ?_
  obtain rfl := Subsingleton.elim y z
  let T := SheafOfModules.stalkFunctor Z.ringCatSheaf y
  have hs : Simple (residueFieldStalkModule Z y) :=
    simple_iff_isSimpleModule.2 (isSimpleModule_residueFieldObj
      (A := ToType (DCAG.StalkRingComparison.stalkRing Z y)))
  have hT := @Simple.of_iso _ _ _ _ _ hs (SheafOfModules.skyscraperStalkIsoObj Z.ringCatSheaf y
    (residueFieldStalkModule Z y))
  have hm := @Functor.map_mono _ _ _ _ T _ _ _ g hg
  refine @isIso_of_mono_of_nonzero _ _ _ _ _ hT _ hm fun h0 ↦ hI ?_
  have h1 : IsZero (T.obj I) := @IsZero.of_mono_eq_zero _ _ _ _ _ (T.map g) hm h0
  exact SheafOfModules.isZero_of_supp_eq_empty _ (Set.eq_empty_of_forall_notMem fun w hw ↦
    (mem_supp_iff_not_isZero_stalkFunctor Z I w).1 hw (Subsingleton.elim y w ▸ h1))

/-- Let $i \colon Z \to X$ be the closed immersion of an integral scheme and $I$ a nonzero coherent
sheaf of ideals of $Z$ with $i_*I$ supported at the point $x$.  Then $Z$ is the point $x$, and
$i_*I$ is the skyscraper sheaf of $\kappa(x)$. -/
private theorem nonempty_pushforward_ideal_iso {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIntegral Z] (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hIc : I.toSheafOfModules.IsCoherent) (hI : ¬ IsZero I.toSheafOfModules) {x : X}
    (hx : SheafOfModules.supp ((pushforward i).obj I.toSheafOfModules) ⊆ {x}) :
    Nonempty ((pushforward i).obj I.toSheafOfModules ≅ residueFieldSkyscraperSheaf X x) := by
  have := hIc
  have := SheafOfModules.isFinitePresentation_of_isCoherent I.toSheafOfModules
  rw [supp_pushforward_submodule_eq_range i I inferInstance hI] at hx
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have hz : i.base z = x := hx ⟨z, rfl⟩
  have : Subsingleton Z := ⟨fun a b ↦ i.isClosedEmbedding.injective
    ((hx ⟨a, rfl⟩).trans (hx ⟨b, rfl⟩).symm)⟩
  obtain ⟨e⟩ := @nonempty_iso_of_mono_unit Z _ _ z I.toSheafOfModules I.ι
    (inferInstanceAs (Mono (C := _root_.SheafOfModules Z.ringCatSheaf) I.ι)) hI
  exact ⟨(pushforward i).mapIso e ≪≫ pushforwardResidueFieldSkyscraperIso i z ≪≫
    eqToIso (by rw [hz])⟩

/-- A nonzero coherent module supported at a point $x$ has the skyscraper sheaf of $\kappa(x)$ as a
quotient and as a submodule: these are the last quotient and the first submodule of the filtration
of [Stacks, Tag 01YF]. -/
theorem exists_epi_mono_residueFieldSkyscraperSheaf [IsNoetherian X] {x : X} (F : X.Modules)
    (hFc : F.IsCoherent) (hF0 : ¬ IsZero F) (hF : SheafOfModules.supp F ⊆ {x}) :
    (∃ p : F ⟶ residueFieldSkyscraperSheaf X x, Epi p) ∧
      ∃ i : residueFieldSkyscraperSheaf X x ⟶ F, Mono i := by
  obtain ⟨n, G, hG, h0, h1, -, hQ⟩ := exists_filtration_by_integral_ideal_pushforwards X F
  let S : X.Modules := residueFieldSkyscraperSheaf X x
  have hiso (j : Fin n) : Nonempty (cokernel (Subobject.ofLE (G j.castSucc) (G j.succ)
      (hG j.castSucc_le_succ)) ≅ S) := by
    obtain ⟨Z, i, _, _, I, hIc, hI, ⟨e⟩⟩ := hQ j
    obtain ⟨e'⟩ := nonempty_pushforward_ideal_iso i I hIc hI (x := x)
      ((DCAG.AlgebraicGeometry.CoherentDevissage.supp_subset_of_epi (cokernel.π _ ≫ e.hom)).trans
        ((DCAG.AlgebraicGeometry.CoherentDevissage.supp_subset_of_mono (G j.succ).arrow).trans hF))
    exact ⟨e ≪≫ e'⟩
  obtain _ | n := n
  · have hz : IsZero ((⊥ : Subobject F) : X.Modules) :=
      (isZero_zero _).of_iso Subobject.botCoeIsoZero
    rw [show (⊥ : Subobject F) = ⊤ from h0.symm.trans h1] at hz
    exact absurd (hz.of_iso (asIso (⊤ : Subobject F).arrow).symm) hF0
  constructor
  · obtain ⟨e⟩ := hiso (Fin.last n)
    have : IsIso (G (Fin.last n).succ).arrow := by
      rw [Fin.succ_last, h1]
      infer_instance
    let p : F ⟶ S := inv (G (Fin.last n).succ).arrow ≫ cokernel.π _ ≫ e.hom
    exact ⟨p, inferInstanceAs (Epi (inv (G (Fin.last n).succ).arrow ≫ cokernel.π _ ≫ e.hom))⟩
  · obtain ⟨e⟩ := hiso 0
    have hz : IsZero (G (0 : Fin (n + 1)).castSucc : X.Modules) := by
      rw [Fin.castSucc_zero, h0]
      exact (isZero_zero _).of_iso Subobject.botCoeIsoZero
    have h := hz.eq_of_src (Subobject.ofLE (G (0 : Fin (n + 1)).castSucc) (G (0 : Fin (n + 1)).succ)
      (hG (Fin.castSucc_le_succ 0))) 0
    let i : S ⟶ F := e.inv ≫ (cokernelIsoOfEq h).hom ≫ cokernelZeroIsoTarget.hom ≫ (G _).arrow
    exact ⟨i, inferInstanceAs (Mono (e.inv ≫ (cokernelIsoOfEq h).hom ≫
      cokernelZeroIsoTarget.hom ≫ (G _).arrow))⟩

/-- For a closed point $x$ of $X$, the skyscraper sheaf of $\kappa(x)$ at $x$ is the direct image
$(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$. -/
private theorem nonempty_residueFieldSkyscraperSheaf_iso {x : X} (hx : IsClosed ({x} : Set X)) :
    Nonempty (residueFieldSkyscraperSheaf X x ≅ (pushforward (X.fromSpecResidueField x)).obj
      (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)) := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  have : Subsingleton (Spec (X.residueField x)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (X.residueField x)))
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
  have hp : (X.fromSpecResidueField x).base p = x := Scheme.fromSpecResidueField_apply x p
  have := isIso_unitToResidueFieldSkyscraperSheaf (Spec (X.residueField x)) p
  exact ⟨eqToIso (by rw [hp]) ≪≫
    (pushforwardResidueFieldSkyscraperIso (X.fromSpecResidueField x) p).symm ≪≫
    (pushforward (X.fromSpecResidueField x)).mapIso
      (asIso (unitToResidueFieldSkyscraperSheaf (Spec (X.residueField x)) p)).symm⟩

/-- A finite connected set of closed points is a point. -/
private theorem exists_eq_singleton_of_isConnected {T : Type*} [TopologicalSpace T] {S : Set T}
    (hS : _root_.IsConnected S) (hfin : S.Finite) (hcl : ∀ x ∈ S, IsClosed ({x} : Set T)) :
    ∃ x, S = {x} := by
  obtain ⟨x, hx⟩ := hS.nonempty
  have hrest : IsClosed (S \ {x}) := by
    rw [← Set.biUnion_of_singleton (S \ {x})]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun y hy ↦ hcl y hy.1
  refine ⟨x, ((isPreconnected_iff_subset_of_disjoint_closed.1 hS.isPreconnected {x} (S \ {x})
    (hcl x hx) hrest (by simp) (by simp)).resolve_right fun h ↦ (h hx).2 rfl).antisymm
    (Set.singleton_subset_iff.2 hx)⟩

attribute [local instance] HasDerivedCategory.standard

/-- A nonzero object of $D^b_{\mathrm{coh}}(X)$ has a smallest and a largest degree with nonzero
cohomology. -/
private theorem exists_extremal_degrees (E : DerivedCategory X.Modules)
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E) :
    ∃ a b : ℤ, E.IsGE a ∧ E.IsLE b ∧ a ≤ b ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor X.Modules a).obj E) ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor X.Modules b).obj E) := by
  classical
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hE.1
  have hne : ∃ j : ℤ, ¬ IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E) := by
    simpa [DerivedCategory.isZero_iff_forall_isZero_homology] using hE0
  obtain ⟨a, ha, ha'⟩ := Int.exists_least_of_bdd
    ⟨a₀, fun j hj ↦ not_lt.1 fun h ↦ hj (ha₀ j h)⟩ hne
  obtain ⟨b, hb, hb'⟩ := Int.exists_greatest_of_bdd
    ⟨b₀, fun j hj ↦ not_lt.1 fun h ↦ hj (hb₀ j h)⟩ hne
  exact ⟨a, b, (DerivedCategory.isGE_iff _ _).2 fun j hj ↦ not_not.1 fun h ↦ (ha' j h).not_gt hj,
    (DerivedCategory.isLE_iff _ _).2 fun j hj ↦ not_not.1 fun h ↦ (hb' j h).not_gt hj,
    ha' b hb, ha, hb⟩

/-- **Lemma 2.3** (`lem:skyscraper`).

Source statement: "Let $Z$ be a Noetherian scheme and $A\in D^b_{\operatorname{coh}}(Z)$ a nonzero
object. Assume that $\operatorname{Supp}(A)$ is a finite set of closed points,
$\operatorname{Hom}(A, A[i]) = 0$ for all $i < 0$, and the endomorphism ring of $A$ is a field.
Then $A$ is isomorphic to $\mathbf{R}(\iota_z)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(z))}[m]$ for a closed point $z$ of $Z$ and an integer $m$."

Let $X$ be a Noetherian scheme and $E$ a nonzero object of $D^b_{\mathrm{coh}}(X)$ whose
support is a finite set of closed points. If $\operatorname{Hom}(E, E[i]) = 0$ for all $i < 0$ and
the endomorphism ring of $E$ is a field, then $E$ is isomorphic to
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}[m]$ for a closed point $x$ and an
integer $m$. -/
@[paper Lan26n "lem:skyscraper"]
theorem exists_iso_skyscraperObj_shift [IsNoetherian X] (E : DerivedCategory X.Modules)
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E) (hfin : (derivedSupp E).Finite)
    (hcl : ∀ x ∈ derivedSupp E, IsClosed ({x} : Set X))
    (hneg : ∀ i : ℤ, i < 0 → ∀ g : E ⟶ E⟦i⟧, g = 0) (hEnd : IsField (End E)) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ ∃ m : ℤ, Nonempty (E ≅ (skyscraperObj X x)⟦m⟧) := by
  obtain ⟨x, hx⟩ := exists_eq_singleton_of_isConnected (isConnected_derivedSupp hE hE0 fun p hp ↦ by
    let := hEnd.toField
    exact IsIdempotentElem.iff_eq_zero_or_one.1 hp) hfin hcl
  have hxc : IsClosed ({x} : Set X) := hcl x (by simp [hx])
  obtain ⟨a, b, _, _, hab, ha, hb⟩ := exists_extremal_degrees E hE hE0
  have hsupp (j : ℤ) := (supp_homologyFunctor_obj_subset_derivedSupp E j).trans hx.subset
  obtain ⟨p, _⟩ := (exists_epi_mono_residueFieldSkyscraperSheaf _ (hE.2 b) hb (hsupp b)).1
  obtain ⟨i, hi⟩ := (exists_epi_mono_residueFieldSkyscraperSheaf _ (hE.2 a) ha (hsupp a)).2
  have : @Mono X.Modules _ _ _ i := hi
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_obj_of_isField_end E a b hab hneg hEnd
    (fun h ↦ not_isZero_stalkFunctor_residueFieldSkyscraperSheaf X x (Functor.map_isZero _ h)) p i
  exact ⟨x, hxc, -b, ⟨e ≪≫ (((DerivedCategory.singleFunctors X.Modules).shiftIso (-b) b 0
    (by lia)).app _).symm ≪≫ (shiftFunctor _ (-b)).mapIso
      ((DerivedCategory.singleFunctor X.Modules 0).mapIso
        (nonempty_residueFieldSkyscraperSheaf_iso hxc).some ≪≫
      (skyscraperObjIsoSingle x hxc).symm)⟩⟩

end AlgebraicGeometry.Scheme.Modules
