/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.DisjointUnion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.OpenImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DisjointUnion.Derived
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPointSpaceSober
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NoetherianDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentEtaleLocal
public import Preliminaries.Categories.Adjunction.Pi
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import TriangulatedCategories.OrthogonalDecomposition.Adjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# The derived category of a Noetherian algebraic space and its connected components

Let $X$ be a Noetherian algebraic space.  Then $|X|$ has finitely many connected components, and
they are open and closed.  For an open and closed subspace $j \colon X' \to X$, the functor
$\mathbf{R}j_*$ is fully faithful and maps $D^b_{\mathrm{coh}}(X')$ to
$D^b_{\mathrm{coh}}(X)$.  The essential images for the connected components form an orthogonal
decomposition of $D^b_{\mathrm{coh}}(X)$.

## Main definitions

In the namespace `DCAG.AlgebraicSpace`:

* `componentSpace`, `componentι`: the open subspace of a connected component, with its inclusion.
* `pushDbCoh`: the functor
  $\mathbf{R}j_* \colon D^b_{\mathrm{coh}}(X') \to D^b_{\mathrm{coh}}(X)$.

## Main results

In the namespace `DCAG.AlgebraicSpace`:

* `finite_and_isClopen_connectedComponent`: a Noetherian algebraic space has finitely many connected
  components, and they are open and closed ([Lan26k, Lemma 6.9 (1)]).
* `isEquivalence_pi'_pullDbCoh`: the derived category $D^b_{\mathrm{coh}}$ of a finite disjoint
  union.
* `isNoetherianSpace_of_isOpenImmersion_of_isClosed_range`, `isIso_counit_app_of_isOpenImmersion`,
  `pushDbCoh_full_faithful_isTriangulated`: the derived direct image along an open and closed
  subspace embeds its `D^b_coh` ([Lan26k, Lemma 6.9 (2)]).
* `isOrthogonalDecomposition_componentSubcategory`: `D^b_coh(X)` is the orthogonal sum of the
  subcategories of the connected components ([Lan26k, Lemma 6.9 (3)]).

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 6.9.

## Tags

algebraic space, connected component, derived category, orthogonal decomposition
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-! ### The connected components -/

/-- **Lemma 6.9** (`lem:connected_components`), (1): the connected components of a Noetherian
algebraic space.

Source statement: "Let $X$ be a Noetherian algebraic space. (1) $|X|$ has finitely many connected
components, and each of them is open and closed in $|X|$."

These are AxiomMath's `NoetherianSpace.finite_connectedComponents` and
`isClopen_connectedComponent_of_finite_connectedComponents`; that $|X|$ is a Noetherian topological
space is Stacks, Tag 04ZG. -/
@[paper Lan26k "lem:connected_components" "(1)"]
theorem finite_and_isClopen_connectedComponent (hX : IsNoetherianSpace X) :
    Finite (ConnectedComponents (Pts X)) ∧ ∀ x : Pts X, IsClopen (connectedComponent x) := by
  have : TopologicalSpace.NoetherianSpace (Pts X) :=
    noetherianSpace_points_of_isNoetherian B S hS X.2 hX
  have := TopologicalSpace.NoetherianSpace.finite_connectedComponents (Pts X)
  exact ⟨this, TopologicalSpace.isClopen_connectedComponent_of_finite_connectedComponents⟩

/-! ### Open immersions -/

/-- An open immersion of algebraic spaces is flat. -/
theorem isFlatHom_of_isOpenImmersion (j : X' ⟶ X) (hj : IsOpenImmersion B S hS j.hom) :
    IsFlatHom j :=
  isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hj)

/-- The functor $\mathbf{L}j^* \colon D^b_{\mathrm{coh}}(X) \to D^b_{\mathrm{coh}}(X')$ of an open
subspace.  An abbreviation, so that Mathlib's results on a functor lifted to a full subcategory
apply. -/
abbrev pullDbCohOfIsOpenImmersion (j : X' ⟶ X) (hj : IsOpenImmersion B S hS j.hom) :
    (DbCoh X).FullSubcategory ⥤ (DbCoh X').FullSubcategory :=
  (DbCoh X').lift ((DbCoh X).ι ⋙ pull j) fun E ↦
    dbCoh_pull (isFlatHom_of_isOpenImmersion j hj) E.property

/-! ### Coverings -/

section Covering

variable {ι : Type*} {U : ι → AlgebraicSpaces B S hS} (j : ∀ i, U i ⟶ X)

/-- Flat morphisms whose images cover $|X|$ detect the vanishing of a cohomology sheaf of an object
of $D_{\mathrm{qc}}(X)$ together. -/
theorem isZero_homology_of_forall_pull (hj : ∀ i, IsFlatHom (j i))
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (j i))) (E : D B S hS X) (hE : Dqc X E) (n : ℤ)
    (h : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ n).obj ((pull (j i)).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj E) := by
  refine (supportOfSheaf_eq_empty_iff_isZero B S hS X _).1
    (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
  obtain ⟨i, y, rfl⟩ := hcov x
  have e := (supportOfSheaf_eq_empty_iff_isZero B S hS (U i) _).2
    ((h i).of_iso (homologyPullIsoOfIsFlat (j i) (hj i) n E).symm)
  exact Set.eq_empty_iff_forall_notMem.1
    ((supportOfSheaf_modulePullback_eq_of_isFlat B S hS (j i) (hj i) _ (hE n)).symm.trans e) y hx

/-- Bounded coherence is checked on a finite open covering: an object of $D_{\mathrm{qc}}(X)$ whose
restrictions to the members lie in $D^b_{\mathrm{coh}}$ lies in $D^b_{\mathrm{coh}}(X)$.  For
pseudo-coherence this is AxiomMath's
`AlgebraicGeometry.Space.isPseudoCoherentFrom_of_forall_etale`. -/
theorem dbCoh_of_forall_pull [Finite ι] (hj : ∀ i, IsOpenImmersion B S hS (j i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (j i))) (E : D B S hS X) (hE : Dqc X E)
    (h : ∀ i, DbCoh (U i) ((pull (j i)).obj E)) : DbCoh X E := by
  have hf (i) := isFlatHom_of_isOpenImmersion (j i) (hj i)
  choose a ha using fun i ↦ (h i).1.1.1
  choose b hb using fun i ↦ (h i).1.1.2
  obtain ⟨a₀, ha₀⟩ := Set.Finite.bddBelow (Set.finite_range a)
  obtain ⟨b₀, hb₀⟩ := Set.Finite.bddAbove (Set.finite_range b)
  refine ⟨⟨⟨⟨a₀, fun n hn ↦ ?_⟩, b₀, fun n hn ↦ ?_⟩, hE⟩, ?_⟩
  · exact isZero_homology_of_forall_pull j hf hcov E hE n fun i ↦
      ha i n (hn.trans_le (ha₀ ⟨i, rfl⟩))
  · exact isZero_homology_of_forall_pull j hf hcov E hE n fun i ↦
      hb i n ((hb₀ ⟨i, rfl⟩).trans_lt hn)
  · refine (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
      (smallEtaleRingedSite B S hS X.1 X.2) E).2 fun m ↦ isPseudoCoherentFrom_of_forall_etale U j
        (fun i ↦ isEtale_of_isOpenImmersion B S hS (hj i)) hcov E m fun i ↦ ?_
    exact (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
      (smallEtaleRingedSite B S hS (U i).1 (U i).2) _).1 (h i).2 m

end Covering

/-! ### Disjoint unions of open subspaces -/

section DisjointUnion

variable {ι : Type*} [Finite ι] {U : ι → AlgebraicSpaces B S hS} {j : ∀ i, U i ⟶ X}
  (hj : ∀ i, IsOpenImmersion B S hS (j i).hom)
  (hd : Pairwise fun i i' ↦ Disjoint (Set.range (ptsMap (j i))) (Set.range (ptsMap (j i'))))
  (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (j i)))

include hj hd hcov

/-- If finitely many open subspaces $U_i$ of $X$ are pairwise disjoint and cover $|X|$, then $X$ is
their disjoint union.  The family is indexed by a type in the universe of AxiomMath's statements on
disjoint unions. -/
theorem exists_equiv_nonempty_isColimit : ∃ (κ : Type u) (e : κ ≃ ι),
    Nonempty (IsColimit (Cofan.mk ((Space.algebraicSpacesToSheaf B S hS).obj X)
      fun k ↦ (Space.algebraicSpacesToSheaf B S hS).map (j (e k)))) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let e' : ULift.{u} (Fin n) ≃ ι := Equiv.ulift.trans e.symm
  exact ⟨_, e', nonempty_isColimit_of_isOpenImmersion _ (fun k ↦ hj (e' k))
    (fun _ _ h ↦ hd (e'.injective.ne h)) fun x ↦
      (hcov x).imp' e'.symm fun i hi ↦ (e'.apply_symm_apply i).symm ▸ hi⟩

/-- If finitely many open subspaces $U_i$ of $X$ are pairwise disjoint and cover $|X|$, then the
restrictions give an equivalence $D(X) \cong \prod_i D(U_i)$.  This is AxiomMath's
`AlgebraicGeometry.Space.isEquivalence_pi'_smallEtaleDerivedModulePullback`; by
`dqc_iff_forall_pull` it restricts to $D_{\mathrm{qc}}(X) \cong \prod_i D_{\mathrm{qc}}(U_i)$. -/
theorem isEquivalence_pi'_pull :
    (Functor.pi' (C := fun i ↦ D B S hS (U i)) fun i ↦ pull (j i)).IsEquivalence := by
  obtain ⟨κ, e, ⟨hc⟩⟩ := exists_equiv_nonempty_isColimit hj hd hcov
  exact Functor.isEquivalence_pi'_of_equiv (D := fun i ↦ D B S hS (U i)) (fun i ↦ pull (j i)) e
    (h := isEquivalence_pi'_smallEtaleDerivedModulePullback hc)

/-- An object of $D(X)$ lies in $D_{\mathrm{qc}}(X)$ if and only if its restrictions to the members
of a finite disjoint open covering lie in $D_{\mathrm{qc}}$.  This is AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_iff_forall_derivedQuasicoherentPullback`. -/
theorem dqc_iff_forall_pull (E : D B S hS X) : Dqc X E ↔ ∀ i, Dqc (U i) ((pull (j i)).obj E) := by
  obtain ⟨κ, e, ⟨hc⟩⟩ := exists_equiv_nonempty_isColimit hj hd hcov
  refine (derivedQuasicoherent_iff_forall_derivedQuasicoherentPullback hc E).trans
    (e.forall_congr fun {k} ↦ ?_)
  let α := (smallEtaleDerivedModulePullbackIsoEtale B S hS (j (e k))
    (isEtale_of_isOpenImmersion B S hS (hj (e k)))).app E
  exact ⟨(Dqc _).prop_of_iso α.symm, (Dqc _).prop_of_iso α⟩

/-- An object of $D(X)$ lies in $D^b_{\mathrm{coh}}(X)$ if and only if its restrictions to the
members of a finite disjoint open covering lie in $D^b_{\mathrm{coh}}$. -/
theorem dbCoh_iff_forall_pull (E : D B S hS X) :
    DbCoh X E ↔ ∀ i, DbCoh (U i) ((pull (j i)).obj E) :=
  ⟨fun hE i ↦ dbCoh_pull (isFlatHom_of_isOpenImmersion (j i) (hj i)) hE,
    fun h ↦ dbCoh_of_forall_pull j hj hcov E
      ((dqc_iff_forall_pull hj hd hcov E).2 fun i ↦ (h i).1.2) h⟩

/-- If finitely many open subspaces $U_i$ of $X$ are pairwise disjoint and cover $|X|$, then the
restrictions give an equivalence
$D^b_{\mathrm{coh}}(X) \cong \prod_i D^b_{\mathrm{coh}}(U_i)$. -/
theorem isEquivalence_pi'_pullDbCoh :
    (Functor.pi' (C := fun i ↦ (DbCoh (U i)).FullSubcategory)
      fun i ↦ pullDbCohOfIsOpenImmersion (j i) (hj i)).IsEquivalence :=
  have := isEquivalence_pi'_pull hj hd hcov
  Functor.isEquivalence_pi'_lift (D := fun i ↦ D B S hS (U i)) (fun i ↦ pull (j i))
    (dbCoh_iff_forall_pull hj hd hcov)

end DisjointUnion

/-! ### Open and closed subspaces -/

section OpenClosed

variable (j : X' ⟶ X)

/-- An open immersion with closed image is quasi-compact and quasi-separated, as it is a closed
immersion. -/
theorem isQuasiCompact_and_isQuasiSeparated (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) :
    IsQuasiCompact B S hS j.hom ∧ IsQuasiSeparated B S hS j.hom := by
  have h := isProper_of_isClosedImmersion B S hS X'.2 X.2 _
    (isClosedImmersion_of_isOpenImmersion_of_isClosed_range_pointsMap B S hS j.hom hj hc)
  exact ⟨h.2.1.2, isQuasiSeparated_of_isSeparated B S hS h.1⟩

/-- **Lemma 6.9** (`lem:connected_components`), (2), first assertion: an open and closed subspace
of a Noetherian algebraic space is Noetherian.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (2) Let $j\colon X' \to X$ be an
open immersion such that $|j|(|X'|)$ is closed in $|X|$. Then $X'$ is Noetherian [...]." -/
@[paper Lan26k "lem:connected_components" "(2), Noetherian"]
theorem isNoetherianSpace_of_isOpenImmersion_of_isClosed_range (hX : IsNoetherianSpace X)
    (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j))) :
    IsNoetherianSpace X' := by
  have : TopologicalSpace.NoetherianSpace (Pts X) :=
    noetherianSpace_points_of_isNoetherian B S hS X.2 hX
  have he : Topology.IsClosedEmbedding (ptsMap j) :=
    ⟨(isOpenEmbedding_ptsMap_of_isOpenImmersion hj).isEmbedding, hc⟩
  exact isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace B S hS X'.2 X.2
    j.hom hj
    ((isQuasiCompactSpace_iff_compactSpace_points B S hS X'.1 X'.2).2 he.compactSpace) hX

variable {j} in
/-- An open and closed subspace of $X$ and its complement, as spaces over $X$. -/
def clopenCover (hc : IsClosed (Set.range (ptsMap j))) : Bool → Over X
  | true => Over.mk j
  | false => Over.mk (openPointsSubspaceHom B S hS _ (Set.range (ptsMap j))ᶜ hc.isOpen_compl)

section ClopenCover

variable {j} (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j)))

include hj in
/-- Both members of the cover of $X$ by an open and closed subspace and its complement are open
immersions. -/
theorem isOpenImmersion_clopenCover : ∀ b, IsOpenImmersion B S hS (clopenCover hc b).hom.hom
  | true => hj
  | false => Openness.isOpenImmersion_openPointsSubspaceHom _ hc.isOpen_compl

/-- The image of the second member of the cover of $X$ by an open and closed subspace $X'$ and its
complement is $|X| \setminus |X'|$. -/
theorem range_clopenCover_false :
    Set.range (ptsMap (clopenCover hc false).hom) = (Set.range (ptsMap j))ᶜ :=
  Openness.range_ptsMap_openPointsSubspaceHom _ hc.isOpen_compl

/-- The images of the two members of the cover of $X$ by an open and closed subspace and its
complement are disjoint. -/
theorem pairwise_disjoint_clopenCover : Pairwise fun b b' ↦
    Disjoint (Set.range (ptsMap (clopenCover hc b).hom))
      (Set.range (ptsMap (clopenCover hc b').hom)) := by
  have h : Disjoint (Set.range (ptsMap (clopenCover hc true).hom))
      (Set.range (ptsMap (clopenCover hc false).hom)) :=
    range_clopenCover_false hc ▸ disjoint_compl_right
  rintro (_ | _) (_ | _) hb
  exacts [(hb rfl).elim, h.symm, h, (hb rfl).elim]

/-- Every point of $X$ lies in the image of an open and closed subspace or in that of its
complement. -/
theorem exists_mem_range_clopenCover (x : Pts X) :
    ∃ b, x ∈ Set.range (ptsMap (clopenCover hc b).hom) := by
  by_cases hx : x ∈ Set.range (ptsMap j)
  · exact ⟨true, hx⟩
  · exact ⟨false, (range_clopenCover_false hc).symm ▸ hx⟩

end ClopenCover

/-- **Lemma 6.9** (`lem:connected_components`), (2), second assertion: the counit.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (2) Let $j\colon X' \to X$ be an
open immersion such that $|j|(|X'|)$ is closed in $|X|$. Then [...] the counit
$\mathbf{L}j^*\mathbf{R}j_*A \to A$ is an isomorphism for every $A \in D_{\mathrm{qc}}(X')$
[...]."

Here $X$ need not be Noetherian and $A$ is any object of $D(X')$. -/
@[paper Lan26k "lem:connected_components" "(2), counit"]
theorem isIso_counit_app_of_isOpenImmersion (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) (A : D B S hS X') :
    IsIso ((pullPushAdj j).counit.app A) :=
  have := isEquivalence_pi'_pull (isOpenImmersion_clopenCover hj hc)
    (pairwise_disjoint_clopenCover hc) (exists_mem_range_clopenCover hc)
  Adjunction.isIso_counit_app_of_isEquivalence_pi'
    (D := fun b ↦ D B S hS (clopenCover hc b).left) (L := fun b ↦ pull (clopenCover hc b).hom)
    (i := true) (pullPushAdj j) A

/-- For an open and closed subspace $j \colon X' \to X$, the functor $\mathbf{R}j_*$ maps
$D^b_{\mathrm{coh}}(X')$ to $D^b_{\mathrm{coh}}(X)$: the restriction of $\mathbf{R}j_* A$ to $X'$
is $A$, and its restriction to the complementary open subspace is zero. -/
theorem dbCoh_push (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j)))
    {A : D B S hS X'} (hA : DbCoh X' A) : DbCoh X ((push j).obj A) := by
  have hj' := isOpenImmersion_clopenCover hj hc
  have hd := pairwise_disjoint_clopenCover hc
  have hcov := exists_mem_range_clopenCover hc
  refine (dbCoh_iff_forall_pull hj' hd hcov _).2 fun | true => ?_ | false => ?_
  · have := isIso_counit_app_of_isOpenImmersion j hj hc A
    exact (DbCoh X').prop_of_iso (asIso ((pullPushAdj j).counit.app A)).symm hA
  · have := isEquivalence_pi'_pull hj' hd hcov
    exact (DbCoh _).prop_of_isZero (Adjunction.isZero_obj_obj_of_isEquivalence_pi'
      (D := fun b ↦ D B S hS (clopenCover hc b).left) (L := fun b ↦ pull (clopenCover hc b).hom)
      (i := true) (pullPushAdj j) Bool.false_ne_true A)

/-- The functor $\mathbf{R}j_* \colon D^b_{\mathrm{coh}}(X') \to D^b_{\mathrm{coh}}(X)$ of an open
and closed subspace.  An abbreviation, so that the shift of $\mathbf{R}j_*$ is that of the
restricted functor. -/
abbrev pushDbCoh (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) :
    (DbCoh X').FullSubcategory ⥤ (DbCoh X).FullSubcategory :=
  (DbCoh X).lift ((DbCoh X').ι ⋙ push j) fun A ↦ dbCoh_push j hj hc A.property

/-- The adjunction $\mathbf{L}j^* \dashv \mathbf{R}j_*$ on $D^b_{\mathrm{coh}}$. -/
def pullPushDbCohAdj (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) : pullDbCohOfIsOpenImmersion j hj ⊣ pushDbCoh j hj hc :=
  (pullPushAdj j).restrictFullyFaithful (DbCoh X).fullyFaithfulι (DbCoh X').fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- **Lemma 6.9** (`lem:connected_components`), (2), third assertion: $\mathbf{R}j_*$ on
$D^b_{\mathrm{coh}}$.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (2) Let $j\colon X' \to X$ be an
open immersion such that $|j|(|X'|)$ is closed in $|X|$. Then [...] $\mathbf{R}j_*$ restricts to a
fully faithful exact functor $D^b_{\mathrm{coh}}(X') \to D^b_{\mathrm{coh}}(X)$."

The functor is `pushDbCoh`; $X$ need not be Noetherian. -/
@[paper Lan26k "lem:connected_components" "(2), full faithfulness"]
theorem pushDbCoh_full_faithful_isTriangulated (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) :
    (pushDbCoh j hj hc).Full ∧ (pushDbCoh j hj hc).Faithful ∧
      (pushDbCoh j hj hc).IsTriangulated := by
  let adj := pullPushDbCohAdj j hj hc
  have hj' := isOpenImmersion_clopenCover hj hc
  have := isEquivalence_pi'_pullDbCoh hj' (pairwise_disjoint_clopenCover hc)
    (exists_mem_range_clopenCover hc)
  have (A : (DbCoh X').FullSubcategory) : IsIso (adj.counit.app A) :=
    Adjunction.isIso_counit_app_of_isEquivalence_pi'
      (D := fun b ↦ (DbCoh (clopenCover hc b).left).FullSubcategory)
      (L := fun b ↦ pullDbCohOfIsOpenImmersion (clopenCover hc b).hom (hj' b)) (i := true) adj A
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  have hff := adj.fullyFaithfulROfIsIsoCounit
  have h₁ : (DbCoh X').ι.IsTriangulated := inferInstance
  have h₂ : (push j).IsTriangulated := inferInstance
  have h₃ : ((DbCoh X').ι ⋙ push j).IsTriangulated := inferInstance
  exact ⟨hff.full, hff.faithful,
    ObjectProperty.isTriangulated_lift (DbCoh X) ((DbCoh X').ι ⋙ push j) _⟩

/-- The essential image of $\mathbf{R}j_*$ on $D^b_{\mathrm{coh}}$, for an open and closed subspace,
is a triangulated subcategory. -/
instance instIsTriangulatedEssImagePushDbCoh (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) : (pushDbCoh j hj hc).essImage.IsTriangulated := by
  obtain ⟨_, _, _⟩ := pushDbCoh_full_faithful_isTriangulated j hj hc
  infer_instance

/-- An object of $D^b_{\mathrm{coh}}(X)$ is isomorphic to $\mathbf{R}j_*A$ for some $A$, for an open
and closed subspace $j \colon X' \to X$, if and only if its restriction to the complementary open
subspace is zero. -/
theorem essImage_pushDbCoh_iff (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) {W : Set (Pts X)} (hW : IsOpen W)
    (hr : W = (Set.range (ptsMap j))ᶜ) (E : (DbCoh X).FullSubcategory) :
    (pushDbCoh j hj hc).essImage E ↔
      IsZero ((pull (openPointsSubspaceHom B S hS _ W hW)).obj E.obj) := by
  subst hr
  have hj' := isOpenImmersion_clopenCover hj hc
  have := isEquivalence_pi'_pullDbCoh hj' (pairwise_disjoint_clopenCover hc)
    (exists_mem_range_clopenCover hc)
  let L (b : Bool) : (DbCoh X).FullSubcategory ⥤ (DbCoh (clopenCover hc b).left).FullSubcategory :=
    pullDbCohOfIsOpenImmersion (clopenCover hc b).hom (hj' b)
  let adj : L true ⊣ pushDbCoh j hj hc := pullPushDbCohAdj j hj hc
  have h : IsZero ((L false).obj E) ↔ IsZero ((pull (clopenCover hc false).hom).obj E.obj) :=
    ⟨(DbCoh (clopenCover hc false).left).ι.map_isZero,
      fun h ↦ .of_full_of_faithful_of_isZero (DbCoh (clopenCover hc false).left).ι _ h⟩
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    exact (adj.isZero_obj_obj_of_isEquivalence_pi'
      (D := fun b ↦ (DbCoh (clopenCover hc b).left).FullSubcategory) (L := L)
      Bool.false_ne_true A).of_iso ((L false).mapIso e.symm)
  · intro h0
    have := adj.isIso_homEquiv_of_forall_isZero_pi'
      (D := fun b ↦ (DbCoh (clopenCover hc b).left).FullSubcategory) (L := L)
      (Iso.refl ((L true).obj E))
      fun | false, _ => h0 | true, h => (h rfl).elim
    exact ⟨_, ⟨(asIso (adj.homEquiv E _ (Iso.refl _).hom)).symm⟩⟩

/-- The essential image of $\mathbf{R}j_*$ on $D^b_{\mathrm{coh}}$, for an open and closed subspace
$j$, depends only on the image of $j$ in $|X|$. -/
theorem essImage_pushDbCoh_eq {j : X' ⟶ X} {X'' : AlgebraicSpaces B S hS} {j' : X'' ⟶ X}
    (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j)))
    (hj' : IsOpenImmersion B S hS j'.hom) (hc' : IsClosed (Set.range (ptsMap j')))
    (h : Set.range (ptsMap j) = Set.range (ptsMap j')) :
    (pushDbCoh j hj hc).essImage = (pushDbCoh j' hj' hc').essImage := by
  ext E
  exact (essImage_pushDbCoh_iff j hj hc hc.isOpen_compl rfl E).trans
    (essImage_pushDbCoh_iff j' hj' hc' hc.isOpen_compl (congrArg _ h) E).symm

end OpenClosed

/-! ### The orthogonal decomposition -/

section Decomposition

/-- **The orthogonal decomposition given by a finite partition into open and closed subspaces.**
Let $j_i \colon U_i \to X$ be finitely many open immersions of algebraic spaces whose images are
closed, pairwise disjoint and cover $|X|$.  Then the essential images of the functors
$\mathbf{R}(j_i)_*$ form an orthogonal decomposition of $D^b_{\mathrm{coh}}(X)$. -/
theorem isOrthogonalDecomposition_of_partition {ι : Type*} [Finite ι]
    {U : ι → AlgebraicSpaces B S hS} (j : ∀ i, U i ⟶ X)
    (hj : ∀ i, IsOpenImmersion B S hS (j i).hom) (hc : ∀ i, IsClosed (Set.range (ptsMap (j i))))
    (hd : Pairwise fun i i' ↦ Disjoint (Set.range (ptsMap (j i))) (Set.range (ptsMap (j i'))))
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (j i))) :
    ObjectProperty.IsOrthogonalDecomposition fun i ↦
      (pushDbCoh (j i) (hj i) (hc i)).essImage := by
  have h (i) := pushDbCoh_full_faithful_isTriangulated (j i) (hj i) (hc i)
  have h₁ (i) : (pushDbCoh (j i) (hj i) (hc i)).Full := (h i).1
  have h₂ (i) : (pushDbCoh (j i) (hj i) (hc i)).Faithful := (h i).2.1
  have h₃ (i) : (pushDbCoh (j i) (hj i) (hc i)).IsTriangulated := (h i).2.2
  have := isEquivalence_pi'_pullDbCoh hj hd hcov
  exact ObjectProperty.isOrthogonalDecomposition_essImage
    (fun i ↦ pullPushDbCohAdj (j i) (hj i) (hc i))
    (fun _ i hi A ↦ (pullPushDbCohAdj (j i) (hj i) (hc i)).isZero_obj_obj_of_isEquivalence_pi'
      (D := fun i ↦ (DbCoh (U i)).FullSubcategory)
        (L := fun i ↦ pullDbCohOfIsOpenImmersion (j i) (hj i)) hi A)
    fun _ hE ↦ Functor.isZero_of_forall_isZero_pi' (D := fun i ↦ (DbCoh (U i)).FullSubcategory)
      (fun i ↦ pullDbCohOfIsOpenImmersion (j i) (hj i)) hE

/-- The points of a connected component.  An abbreviation, so that it agrees with the preimage
`ConnectedComponents.mk ⁻¹' {c}`, for which Mathlib states its results. -/
abbrev componentSet (c : ConnectedComponents (Pts X)) : Set (Pts X) :=
  ConnectedComponents.mk ⁻¹' {c}

/-- The connected components of the topological space $|X|$ of a Noetherian algebraic space $X$ are
open and closed. -/
theorem isClopen_componentSet (hX : IsNoetherianSpace X) (c : ConnectedComponents (Pts X)) :
    IsClopen (componentSet c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [componentSet, connectedComponents_preimage_singleton]
  exact (finite_and_isClopen_connectedComponent hX).2 x

/-- The open subspace of a connected component of a Noetherian algebraic space.  An abbreviation, so
that the results on `openPointsSubspace` apply. -/
abbrev componentSpace (hX : IsNoetherianSpace X) (c : ConnectedComponents (Pts X)) :
    AlgebraicSpaces B S hS :=
  openPointsSubspace B S hS _ (componentSet c) (isClopen_componentSet hX c).2

/-- The inclusion of the open subspace of a connected component.  An abbreviation, so that the
results on `openPointsSubspaceHom` apply. -/
abbrev componentι (hX : IsNoetherianSpace X) (c : ConnectedComponents (Pts X)) :
    componentSpace hX c ⟶ X :=
  openPointsSubspaceHom B S hS _ (componentSet c) (isClopen_componentSet hX c).2

/-- The image in $|X|$ of the open subspace of a connected component of a Noetherian algebraic space
$X$ is closed. -/
theorem isClosed_range_componentι (hX : IsNoetherianSpace X)
    (c : ConnectedComponents (Pts X)) : IsClosed (Set.range (ptsMap (componentι hX c))) :=
  (Openness.range_ptsMap_openPointsSubspaceHom _ _).symm ▸ (isClopen_componentSet hX c).1

/-- The full subcategory of $D^b_{\mathrm{coh}}(X)$ of a connected component: the essential image of
$\mathbf{R}j_*$, for the inclusion $j$ of the component.  An abbreviation, so that the closure
properties of an essential image, among them stability under shifts and cones, apply. -/
abbrev componentSubcategory (hX : IsNoetherianSpace X) (c : ConnectedComponents (Pts X)) :
    ObjectProperty (DbCoh X).FullSubcategory :=
  (pushDbCoh (componentι hX c) (Openness.isOpenImmersion_openPointsSubspaceHom _ _)
    (isClosed_range_componentι hX c)).essImage

/-- **Lemma 6.9** (`lem:connected_components`), (3): the orthogonal decomposition given by the
connected components.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (3) For each connected component
of $|X|$, consider the essential image of the functor in (2) associated to the corresponding open
subspace of $X$. These essential images form an orthogonal decomposition of
$D^b_{\mathrm{coh}}(X)$."

The connected components are finite in number by (1), which is used in the statement. -/
@[paper Lan26k "lem:connected_components" "(3)"]
theorem isOrthogonalDecomposition_componentSubcategory (hX : IsNoetherianSpace X) :
    haveI := (finite_and_isClopen_connectedComponent hX).1
    ObjectProperty.IsOrthogonalDecomposition (componentSubcategory hX) := by
  have := (finite_and_isClopen_connectedComponent hX).1
  have hr (c : ConnectedComponents (Pts X)) :
      Set.range (ptsMap (componentι hX c)) = componentSet c :=
    Openness.range_ptsMap_openPointsSubspaceHom _ _
  refine isOrthogonalDecomposition_of_partition _ _ _ (fun c c' h ↦ ?_) fun x ↦ ⟨x, ?_⟩
  · beta_reduce
    rw [hr, hr]
    exact Set.disjoint_left.2 fun x hx hx' ↦ h (hx.symm.trans hx')
  · exact (hr _).superset (Eq.refl (ConnectedComponents.mk x))

/-- The subcategory of a connected component `c`, for any open immersion `j` with image `c`: its
objects are those isomorphic to $\mathbf{R}j_*A$ with `A` bounded with coherent cohomology. -/
theorem componentSubcategory_eq_of_isOpenImmersion (hX : IsNoetherianSpace X)
    {c : ConnectedComponents (Pts X)} {j : X' ⟶ X} (hj : IsOpenImmersion B S hS j.hom)
    (hr : Set.range (ptsMap j) = ConnectedComponents.mk ⁻¹' {c}) :
    componentSubcategory hX c = fun E ↦ ∃ A, DbCoh X' A ∧ Nonempty (E.obj ≅ (push j).obj A) := by
  have hc : IsClosed (Set.range (ptsMap j)) := hr ▸ (isClopen_componentSet hX c).1
  refine (essImage_pushDbCoh_eq (Openness.isOpenImmersion_openPointsSubspaceHom _ _)
    (isClosed_range_componentι hX c) hj hc
    ((Openness.range_ptsMap_openPointsSubspaceHom _ _).trans hr.symm)).trans
      (funext fun E ↦ propext ⟨?_, ?_⟩)
  · rintro ⟨A, ⟨e⟩⟩
    exact ⟨A.obj, A.property, ⟨((DbCoh X).ι.mapIso e).symm⟩⟩
  · rintro ⟨A, hA, ⟨e⟩⟩
    exact ⟨⟨A, hA⟩, ⟨(DbCoh X).isoMk e.symm⟩⟩

/-- **The orthogonal decomposition given by the connected components**, for any open immersions
`j c` whose images are the connected components `c` of $|X|$. -/
theorem isOrthogonalDecomposition_of_isOpenImmersion (hX : IsNoetherianSpace X)
    {C : ConnectedComponents (Pts X) → AlgebraicSpaces B S hS} (j : ∀ c, C c ⟶ X)
    (hj : ∀ c, IsOpenImmersion B S hS (j c).hom)
    (hr : ∀ c, Set.range (ptsMap (j c)) = ConnectedComponents.mk ⁻¹' {c}) :
    ∃ _ : Finite (ConnectedComponents (Pts X)),
      ObjectProperty.IsOrthogonalDecomposition fun c (E : (DbCoh X).FullSubcategory) ↦
        ∃ A, DbCoh (C c) A ∧ Nonempty (E.obj ≅ (push (j c)).obj A) := by
  refine ⟨(finite_and_isClopen_connectedComponent hX).1, ?_⟩
  have h : componentSubcategory hX = _ :=
    funext fun c ↦ componentSubcategory_eq_of_isOpenImmersion hX (hj c) (hr c)
  exact h ▸ isOrthogonalDecomposition_componentSubcategory hX

end Decomposition

end DCAG.AlgebraicSpace
