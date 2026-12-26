/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.ClosedCover
public import FourierMukai.AlgebraicSpace.Coherent.OpenRestriction
public import FourierMukai.AlgebraicSpace.JConditions
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.Generators
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientGeneration
public import FourierMukai.Invariance.PerfectKernel
public import FourierMukai.Perfectness.RegularCriterion
public import FourierMukai.Perfectness.RegularLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissageInduction

/-!
# Classical generators of the bounded derived category and the condition J-0

Let `X` be a Noetherian algebraic space.  The bounded derived categories of coherent sheaves of all
integral closed subspaces of `X` have classical generators if and only if the regular locus of every
integral closed subspace contains a nonempty open subset, and then the same holds for every closed
subspace of `X`.

A classical generator of $D^b_{coh}(X)$ is an object `G` with `⟨G⟩` $= D^b_{coh}(X)$, where `⟨G⟩` is
the thick envelope of `G` in $D(\mathcal{O}_X)$.

## Main results

* `FourierMukai.Perfectness.exists_triangEnvelope_singleton_eq_of_isOpenImmersion`: a classical
  generator from classical generators of an open subspace and of a closed subspace on its
  complement.
* `FourierMukai.Perfectness.forall_isJ0_iff_forall_exists_triangEnvelope_singleton_eq`:
  **Proposition 3.9** (`prop:j_condition_stacks`), the equivalence.
* `FourierMukai.Perfectness.exists_triangEnvelope_singleton_eq_of_isJ0`: **Proposition 3.9**, every
  closed subspace.
* `FourierMukai.Perfectness.exists_triangEnvelope_singleton_eq_of_isJ2`: **Corollary 3.10**
  (`cor:classical_generator_for_J2`).

## References

* [Lan26g, Proposition 3.9, Corollary 3.10]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory.ObjectProperty TopologicalSpace

universe u

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange
open scoped ZeroObject

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology isTriangulated_dbCoh isTriangulated_dbCohSupported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Closed subspaces -/

/-- Every closed subset of `|X|` is the image of a reduced closed subspace. -/
theorem exists_isClosedImmersion_isReduced (X : AlgebraicSpaces B S hS) {T : Set (Pts X)}
    (hT : IsClosed T) : ∃ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom ∧
      HasEtaleLocalProperty B S hS Z.1 (fun Y : Scheme.{u} ↦ IsReduced Y) ∧
        Set.range (ptsMap i) = T :=
  ⟨⟨_, (isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T hT).1⟩,
    ObjectProperty.homMk (reducedClosedSubspace B S hS X.1 X.2 T hT).ι,
    (isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T hT).2,
    hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X.1 X.2 T hT,
    range_pointsMap_ι_reducedClosedSubspace B S hS X.1 X.2 T hT⟩

/-- A closed subspace of a Noetherian algebraic space is Noetherian. -/
theorem isNoetherianSpace_of_isClosedImmersion
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) : IsNoetherianSpace Z :=
  isNoetherianSpace_of_isProperHom i hX (isProper_of_isClosedImmersion B S hS Z.2 X.2 i.hom hi)

/-- Every irreducible closed subset of `|X|`, for `X` Noetherian, is the image of an integral closed
subspace. -/
theorem exists_isClosedImmersion_isIntegralSpace
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) {T : Set (Pts X)} (hT : IsClosed T)
    (hirr : IsIrreducible T) : ∃ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X),
      IsClosedImmersion B S hS i.hom ∧ IsIntegralSpace B S hS Z.1 ∧ Set.range (ptsMap i) = T := by
  have hc := isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T hT
  have h := isReducedIrreducible_reducedClosedSubspace B S hS X T hT hirr
  let Z : AlgebraicSpaces B S hS := ⟨_, hc.1⟩
  let i : Z ⟶ X := ObjectProperty.homMk (reducedClosedSubspace B S hS X.1 X.2 T hT).ι
  exact ⟨Z, i, hc.2, ⟨h.1, AlgebraicSpace.isDecentSpace_of_isNoetherianSpace
    (isNoetherianSpace_of_isClosedImmersion hX i hc.2), h.2⟩,
      range_pointsMap_ι_reducedClosedSubspace B S hS X.1 X.2 T hT⟩

/-- If $D^b_{coh}(Z)$ has a classical generator `G`, for a closed subspace `i : Z ⟶ X`, then `Ri_*G`
is a classical generator of the bounded coherent complexes on `X` supported on `|Z|`. -/
theorem triangEnvelope_singleton_push_eq
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {G : D B S hS Z}
    (hG : (ObjectProperty.singleton G).triangEnvelope = DbCoh Z) :
    (ObjectProperty.singleton ((push i).obj G)).triangEnvelope =
      DbCohSupported X (Set.range (ptsMap i)) := by
  have hn {Y : AlgebraicSpaces B S hS} (E : D B S hS Y) : (ObjectProperty.singleton E).Nonempty :=
    nonempty_of_prop ((singleton_iff _ _).2 rfl)
  have := hn G
  have := hn ((push i).obj G)
  have := isStableUnderRetracts_dbCohSupported hX (Set.range (ptsMap i))
  refine le_antisymm ((triangEnvelope_le_iff _).2 ?_) ?_
  · rintro _ ⟨⟩
    rw [dbCohSupported_range_eq_triangEnvelope hX i hi]
    exact le_triangEnvelope _ _ (prop_map_obj _ _
      (hG.le _ (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))))
  · refine (dbCohSupported_range_le_triangEnvelope_push hX i hi _ hG.ge).trans
      ((triangEnvelope_le_iff _).2 ?_)
    rintro _ ⟨_, ⟨⟩, ⟨e⟩⟩
    exact prop_of_iso _ e (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))

/-- If a closed subspace of a Noetherian algebraic space `X` has all the points of `X`, then a
classical generator of its bounded derived category gives one for `X`. -/
theorem exists_triangEnvelope_singleton_eq_of_range_eq_univ
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (hr : Set.range (ptsMap i) = Set.univ)
    (h : ∃ G : D B S hS Z, (ObjectProperty.singleton G).triangEnvelope = DbCoh Z) :
    ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X := by
  obtain ⟨G, hG⟩ := h
  refine ⟨(push i).obj G, (triangEnvelope_singleton_push_eq hX i hi hG).trans ?_⟩
  exact funext fun E ↦ propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr ▸ Set.subset_univ _⟩⟩

/-- If the bounded derived category of every integral closed subspace of a Noetherian algebraic
space `X` which lies on an irreducible component has a classical generator, so has that of `X`. -/
theorem exists_triangEnvelope_singleton_eq_of_irreducibleComponents
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (h : ∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
      IsIntegralSpace B S hS Z.1 →
        ∃ G : D B S hS Z, (ObjectProperty.singleton G).triangEnvelope = DbCoh Z) :
    ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X := by
  have : NoetherianSpace (Pts X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := Pts X)
  rcases isEmpty_or_nonempty (Pts X) with he | ⟨⟨x⟩⟩
  · have hz (E : D B S hS X) : IsZero E := Mates.isZero_of_isEmpty_points X he E
    have := isStableUnderRetracts_dbCoh hX
    have : (ObjectProperty.singleton (0 : D B S hS X)).Nonempty :=
      nonempty_of_prop ((singleton_iff _ _).2 rfl)
    exact ⟨0, funext fun E ↦ propext ⟨fun _ ↦ prop_of_isZero _ (hz E),
      fun _ ↦ prop_of_isZero _ (hz E)⟩⟩
  · have : Nonempty (irreducibleComponents (Pts X)) :=
      ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩⟩
    have := hfin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (irreducibleComponents (Pts X))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by
      rintro rfl
      exact (e (Classical.arbitrary _)).elim0)
    let T (r : Fin (m + 1)) : Set (Pts X) := (e.symm r).1
    choose Z i hi hint hr using fun r ↦ exists_isClosedImmersion_isIntegralSpace hX (T := T r)
      (isClosed_of_mem_irreducibleComponents _ (e.symm r).2) (e.symm r).2.1
    choose G hG using fun r ↦ h (Z r) (i r) (hi r) (hint r)
    refine ⟨_, triangEnvelope_biproduct_push_eq_dbCoh hX i hi (Set.eq_univ_of_forall fun y ↦ ?_)
      G hG⟩
    refine Set.mem_iUnion.2 ⟨e ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩, ?_⟩
    rw [hr]
    simpa [T] using mem_irreducibleComponent

/-! ### Regular subspaces -/

/-- For a regular Noetherian algebraic space `X`, $D^b_{coh}(X) = \operatorname{Perf}(X)$ has a
classical generator ([GL26b, Lemma 5.6]; [Stacks, Tags 09IY and 09SR]). -/
theorem exists_triangEnvelope_singleton_eq_of_isRegularSpace
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (h : IsRegularSpace X) :
    ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X :=
  (isRegularSpace_iff_perf_eq_dbCoh hX).1 h ▸
    Invariance.exists_triangEnvelope_eq_perf X hX.1 hX.2.1

/-- A Noetherian algebraic space is regular if its regular locus is everything. -/
theorem isRegularSpace_of_regularLocus_eq_univ
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (h : AlgebraicSpace.regularLocus X = Set.univ) :
    IsRegularSpace X :=
  (AlgebraicSpace.isRegularSpace_iff_forall_isRegularAt hX.2.2).2 fun x ↦ h.ge (Set.mem_univ x)

/-- Let `j : U ⟶ X` be an open immersion into a Noetherian algebraic space and `G` a classical
generator of $D^b_{coh}(U)$.  If $E \in D^b_{coh}(X)$ restricts to `G`, then the image of `E` under
the restriction $D^b_{coh}(X) \to D^b_{coh}(U)$ generates $D^b_{coh}(U)$. -/
theorem triangEnvelope_singleton_lift_pull_eq_top
    {U X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) {G : D B S hS U}
    (hG : (ObjectProperty.singleton G).triangEnvelope = DbCoh U) (E : (DbCoh X).FullSubcategory)
    (e : (pull j).obj E.obj ≅ G) :
    (ObjectProperty.singleton (((DbCoh U).lift ((DbCoh X).ι ⋙ pull j)
      (dbCoh_ι_comp_pull_obj hX j hj)).obj E)).triangEnvelope = ⊤ := by
  have : (DbCoh U).IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_dbCoh U
  refine triangEnvelope_singleton_eq_top_of_le (DbCoh U) _ (hG.ge.trans ?_)
  rw [triangEnvelope_le_iff, singleton_le_iff]
  exact prop_of_iso _ e (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))

/-- **Classical generators from an open subspace and its complement**: let `j : U ⟶ X` be an open
immersion into a Noetherian algebraic space and `i : Z ⟶ X` a closed immersion with image the
complement of `|U|`.  If $D^b_{coh}(U)$ and $D^b_{coh}(Z)$ have classical generators, so has
$D^b_{coh}(X)$. -/
theorem exists_triangEnvelope_singleton_eq_of_isOpenImmersion
    {U Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (hr : Set.range (ptsMap i) = (Set.range (ptsMap j))ᶜ)
    (hU : ∃ G : D B S hS U, (ObjectProperty.singleton G).triangEnvelope = DbCoh U)
    (hZ' : ∃ G : D B S hS Z, (ObjectProperty.singleton G).triangEnvelope = DbCoh Z) :
    ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X := by
  obtain ⟨GU, hGU⟩ := hU
  obtain ⟨GZ, hGZ⟩ := hZ'
  have hGU' : DbCoh U GU := hGU.le _ (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))
  -- the generator of the open part extends
  obtain ⟨G', -, hG', -, ⟨e⟩⟩ := exists_dbCoh_nonempty_pull_iso hX j hj hGU'
  have hA := triangEnvelope_singleton_push_eq hX i hi hGZ
  let A := (push i).obj GZ
  have hA' : DbCoh X A := (hA.le _ (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))).1
  let q := (DbCoh U).lift ((DbCoh X).ι ⋙ pull j) (dbCoh_ι_comp_pull_obj hX j hj)
  let P : ObjectProperty (D B S hS X) :=
    CohomologySupportedOn B S hS X.1 X.2 (Set.range (ptsMap j))ᶜ
  have : P.IsTriangulated := isTriangulated_cohomologySupportedOn X _
  have : P.IsStableUnderRetracts := isStableUnderRetracts_cohomologySupportedOn X _
  have := ObjectProperty.isStableUnderRetracts_inverseImage P (DbCoh X).ι
  have hq : q.IsLocalization (P.inverseImage (DbCoh X).ι).trW :=
    isLocalization_lift_ι_comp_pull hX j hj
  let T := (ObjectProperty.singleton (A ⊞ G')).triangEnvelope
  obtain ⟨hTA, hTG⟩ : T A ∧ T G' := triangEnvelope_singleton_biprod A G'
  have hTK : DbCohSupported X (Set.range (ptsMap i)) ≤ T := by
    rw [← hA, triangEnvelope_le_iff, singleton_le_iff]
    exact hTA
  have hgen := triangEnvelope_singleton_lift_pull_eq_top hX j hj hGU ⟨G', hG'⟩ e
  refine ⟨A ⊞ G', le_antisymm ?_ fun E hE ↦ ?_⟩
  · have := isStableUnderRetracts_dbCoh hX
    rw [triangEnvelope_le_iff, singleton_le_iff]
    exact (DbCoh X).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit A G') hA' hG'
  · have := ObjectProperty.isStableUnderRetracts_inverseImage T (DbCoh X).ι
    exact prop_of_triangEnvelope_singleton_obj_eq_top (K := P.inverseImage (DbCoh X).ι) q hgen
      (T.inverseImage (DbCoh X).ι) (fun F hF ↦ hTK _ ⟨F.property,
        hr ▸ (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset X _ _).1 hF⟩) hTG ⟨E, hE⟩

/-! ### The Noetherian induction -/

/-- Let `V` be an integral Noetherian algebraic space which is J-0.  If the bounded derived category
of every closed subspace with fewer points has a classical generator, so has that of `V`. -/
theorem exists_triangEnvelope_singleton_eq_of_isJ0_of_forall_ne_univ
    {V : AlgebraicSpaces B S hS} (hV : IsNoetherianSpace V)
    (h₀ : AlgebraicSpace.IsJ0 V) (h : ∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ V),
      IsClosedImmersion B S hS i.hom → Set.range (ptsMap i) ≠ Set.univ →
        ∃ G : D B S hS Z, (ObjectProperty.singleton G).triangEnvelope = DbCoh Z) :
    ∃ G : D B S hS V, (ObjectProperty.singleton G).triangEnvelope = DbCoh V := by
  by_cases hreg : AlgebraicSpace.regularLocus V = Set.univ
  · exact exists_triangEnvelope_singleton_eq_of_isRegularSpace hV
      (isRegularSpace_of_regularLocus_eq_univ hV hreg)
  obtain ⟨O, hO, ⟨x, hx⟩, hOreg⟩ := h₀
  have ho := isOpenSubspace_openSubspaceOfPoints B S hS V.2 O hO
  let U : AlgebraicSpaces B S hS := ⟨_, ho.1⟩
  let j : U ⟶ V := ObjectProperty.homMk (openSubspaceOfPoints B S hS V.1 O).ι
  have hj : Set.range (ptsMap j) = O := range_pointsMap_ι_openSubspaceOfPoints B S hS O
  have hU : AlgebraicSpace.regularLocus U = Set.univ := Set.eq_univ_of_forall fun y ↦
    (ptsMap_mem_regularLocus_iff j (isEtale_of_isOpenImmersion B S hS ho.2) y).1
      (hOreg (hj.le ⟨y, rfl⟩))
  obtain ⟨Z, i, hi, -, hr⟩ := exists_isClosedImmersion_isReduced V hO.isClosed_compl
  exact exists_triangEnvelope_singleton_eq_of_isOpenImmersion hV j ho.2 i hi (hj ▸ hr)
    (exists_triangEnvelope_singleton_eq_of_isRegularSpace
      (isNoetherianSpace_of_isOpenImmersion hV j ho.2)
        (isRegularSpace_of_regularLocus_eq_univ
          (isNoetherianSpace_of_isOpenImmersion hV j ho.2) hU))
    (h Z i hi fun hu ↦ (hr.symm.trans hu).ge (Set.mem_univ x) hx)

/-- If `z : Z ⟶ V` is not surjective on points and `v : V ⟶ X` is a closed immersion, then the image
of `|Z|` in `|X|` is strictly smaller than that of `|V|`. -/
theorem range_ptsMap_comp_ssubset {Z V X : AlgebraicSpaces B S hS} (z : Z ⟶ V) (v : V ⟶ X)
    (hv : IsClosedImmersion B S hS v.hom) (hne : Set.range (ptsMap z) ≠ Set.univ) :
    Set.range (ptsMap (z ≫ v)) ⊂ Set.range (ptsMap v) := by
  have hcomp (y : Pts Z) : ptsMap (z ≫ v) y = ptsMap v (ptsMap z y) :=
    pointsMap_comp_apply B S hS z.hom v.hom y
  refine Set.ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ hne (Set.eq_univ_of_forall fun y ↦ ?_)⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨ptsMap z y, (hcomp y).symm⟩
  · obtain ⟨w, hw⟩ := heq.ge ⟨y, rfl⟩
    exact ⟨w, pointsMap_hom_injective_of_isClosedImmersion B S hS v hv ((hcomp w).symm.trans hw)⟩

/-- **Proposition 3.9** (`prop:j_condition_stacks`), the last claim.  Let `X` be a Noetherian
algebraic space such that every integral closed subspace of `X` is J-0.  Then $D^b_{coh}(Y)$ has a
classical generator for every closed subspace `Y` of `X`.

Source statement: Moreover, if these equivalent conditions hold, $D^b_{\operatorname{coh}}(Y)$
admits a classical generator for any closed subspace $Y$ of $X$. -/
@[paper Lan26g "prop:j_condition_stacks" "(closed subspaces)"]
theorem exists_triangEnvelope_singleton_eq_of_isJ0
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (h : ∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
      IsIntegralSpace B S hS Z.1 → AlgebraicSpace.IsJ0 Z)
    {Y : AlgebraicSpaces B S hS} (i : Y ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    ∃ G : D B S hS Y, (ObjectProperty.singleton G).triangEnvelope = DbCoh Y := by
  have : NoetherianSpace (Pts X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  have hcl {Y : AlgebraicSpaces B S hS} (i : Y ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
      IsClosed (Set.range (ptsMap i)) :=
    isClosed_range_pointsMap_of_isClosedImmersion B S hS X.2 i.hom hi
  -- Noetherian induction on the closed subset `W` of `|X|`
  suffices H : ∀ (W : Closeds (Pts X)) (Y : AlgebraicSpaces B S hS) (i : Y ⟶ X),
      IsClosedImmersion B S hS i.hom → Set.range (ptsMap i) = W →
        ∃ G : D B S hS Y, (ObjectProperty.singleton G).triangEnvelope = DbCoh Y from
    H ⟨_, hcl i hi⟩ Y i hi rfl
  intro W
  induction W using WellFoundedLT.induction with | _ W ih
  intro Y i hi hW
  have hY := isNoetherianSpace_of_isClosedImmersion hX i hi
  -- the reduced structure
  obtain ⟨R, r, hr, -, hru⟩ := exists_isClosedImmersion_isReduced Y isClosed_univ
  refine exists_triangEnvelope_singleton_eq_of_range_eq_univ hY r hr hru ?_
  -- the irreducible components
  refine exists_triangEnvelope_singleton_eq_of_irreducibleComponents
    (isNoetherianSpace_of_isClosedImmersion hY r hr) fun V k hk hint ↦ ?_
  let v : V ⟶ X := k ≫ r ≫ i
  have hv : IsClosedImmersion B S hS v.hom :=
    isClosedImmersion_comp B S hS _ _ hk (isClosedImmersion_comp B S hS _ _ hr hi)
  refine exists_triangEnvelope_singleton_eq_of_isJ0_of_forall_ne_univ
    (isNoetherianSpace_of_isClosedImmersion hX v hv) (h V v hv hint) fun Z z hz hne ↦ ?_
  have hzv : IsClosedImmersion B S hS (z ≫ v).hom := isClosedImmersion_comp B S hS _ _ hz hv
  refine ih ⟨_, hcl _ hzv⟩ (SetLike.coe_ssubset_coe.1
    ((range_ptsMap_comp_ssubset z v hv hne).trans_subset ?_)) Z (z ≫ v) hzv rfl
  rintro _ ⟨y, rfl⟩
  exact hW.le ⟨ptsMap (k ≫ r) y, (pointsMap_comp_apply B S hS (k ≫ r).hom i.hom y).symm⟩

/-- **Proposition 3.9** (`prop:j_condition_stacks`), the equivalence.  For a Noetherian algebraic
space `X`, every integral closed subspace of `X` is J-0 if and only if $D^b_{coh}(Z)$ has a
classical generator for every integral closed subspace `Z` of `X`.

Source statement: For a Noetherian algebraic space $X$, the following are equivalent: (1) every
integral closed subspace $Z$ of $X$ is $J$-0, (2) $D^b_{\operatorname{coh}}(Z)$ admits a classical
generator for every integral closed subspace $Z$ of $X$. -/
@[paper Lan26g "prop:j_condition_stacks" "(equivalence)"]
theorem forall_isJ0_iff_forall_exists_triangEnvelope_singleton_eq
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    (∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
      IsIntegralSpace B S hS Z.1 → AlgebraicSpace.IsJ0 Z) ↔
    ∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
      IsIntegralSpace B S hS Z.1 →
        ∃ G : D B S hS Z, (ObjectProperty.singleton G).triangEnvelope = DbCoh Z := by
  refine ⟨fun h Z i hi _ ↦ exists_triangEnvelope_singleton_eq_of_isJ0 hX h i hi,
    fun h Z i hi hint ↦ ?_⟩
  have hN := isNoetherianSpace_of_isClosedImmersion hX i hi
  exact IsJ1.isJ0 (isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq hN (h Z i hi hint))
    (have := hint.2.2.toNonempty; regularLocus_nonempty hint.1)

/-! ### J-2 algebraic spaces -/

/-- A closed immersion into a locally Noetherian algebraic space is locally of finite
presentation. -/
theorem isLocallyOfFinitePresentation_of_isClosedImmersion {Z X : AlgebraicSpaces B S hS}
    (hX : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsLocallyNoetherian Y))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) : IsLocallyOfFinitePresentationHom i := by
  intro U V a b h ha hb hab
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W)
      X.2).1 hX V b hb
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) :=
    (isProper_of_isClosedImmersion B S hS Z.2 X.2 i.hom hi).2.1.1 U V a b h ha hb hab
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 this

/-- **Corollary 3.10** (`cor:classical_generator_for_J2`).  Let `X` be a locally Noetherian,
quasi-compact and quasi-separated algebraic space.  If `X` is J-2, then $D^b_{coh}(X)$ has a
classical generator.

Source statement: For any $J$-2 quasi-compact quasi-separated algebraic space $X$,
$D^b_{\operatorname{coh}}(X)$ admits a classical generator.

The condition J-2 of the source includes that `X` is locally Noetherian. -/
@[paper Lan26g "cor:classical_generator_for_J2"]
theorem exists_triangEnvelope_singleton_eq_of_isJ2
    {X : AlgebraicSpaces B S hS} (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsLocallyNoetherian Y))
    (h : AlgebraicSpace.IsJ2 X) :
    ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X := by
  have hX : IsNoetherianSpace X := ⟨hqc, hqs, hN⟩
  have : IsIso (Iso.refl X).hom.hom := (Iso.isIso_hom ((ObjectProperty.ι _).mapIso (Iso.refl X)))
  refine exists_triangEnvelope_singleton_eq_of_isJ0 hX (fun Z i hi hint ↦ ?_) (Iso.refl X).hom
    (isClosedImmersion_of_isIso B S hS _)
  obtain ⟨V, a, hsurj, het⟩ := Z.2.exists_atlas
  let s : AlgebraicGeometry.yonedaSpace B S hS V ⟶ Z := ObjectProperty.homMk a
  have hs : IsEtale B S hS s.hom := (isEtale_iff_presheaf_of_yoneda B S hS a).2 het
  -- the regular locus of an étale presentation of `Z` is open
  have ho := h V (s ≫ i) (isLocallyOfFinitePresentation_comp B S hS
    (isAlgebraicSpace_yoneda B S hS V) Z.2 X.2 _ _
      (isLocallyOfFinitePresentation_of_isEtale B S hS hs)
        (isLocallyOfFinitePresentation_of_isClosedImmersion hN i hi))
  have h₁ : AlgebraicSpace.IsJ1 Z := by
    rw [AlgebraicSpace.IsJ1, ← image_ptsMap_regularLocus s hs
      ((surjective_iff_surjective_pointsMap B S hS Z.1 Z.2 V a).1 hsurj)]
    exact isOpenMap_pointsMap_of_isEtale B S hS a (isAlgebraicSpace_yoneda B S hS V) Z.2 hs _ ho
  -- it contains the generic point
  have := hint.2.2.toNonempty
  exact h₁.isJ0 (regularLocus_nonempty hint.1)

end FourierMukai.Perfectness
