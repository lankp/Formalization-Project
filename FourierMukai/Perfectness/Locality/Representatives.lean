/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Conservative.Flat
public import FourierMukai.AlgebraicSpace.Points.Support
public import FourierMukai.BaseChange.PullPush
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherentCohomologyUnconditional

/-!
# GL26 Lemma 3.8: the derived fibre is bounded at one representative iff at all

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 3.8** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): let `X` be an
  algebraic space, `p ∈ |X|` and `E` a pseudo-coherent complex on `X`.  Then `Li^*E ∈ D^b_coh(k)`
  for *some* `i : Spec(k) ⟶ X` representing `p` iff `Lt^*E ∈ D^b_coh(L)` for *every*
  `t : Spec(L) ⟶ X` representing `p` (`exists_dbCoh_pull_iff_forall_dbCoh_pull`).

## Main results

* `FourierMukai.Perfectness.isBounded_pull_iff_of_isFlat_of_isSurjective`: boundedness is
  invariant under faithfully flat pullback of objects of `D_qc`: for `g` flat and surjective and
  `M ∈ D_qc`, `Lg^*M` is bounded iff `M` is (GL26 Lemma 2.15 and `Hⁿ(Lg^*M) ≅ g^*Hⁿ(M)`).
* `FourierMukai.Perfectness.isBounded_pull_iff_of_dominates`: Lemma 3.8, the step
  (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): if the representative `r`
  dominates `x`, then for `E ∈ D_qc(X)`, `Lr^*E` is bounded iff `Lx^*E` is.
* `FourierMukai.Perfectness.dbCoh_pull_iff_isBounded`: for `E` pseudo-coherent, `Lx^*E ∈ D^b_coh`
  iff `Lx^*E` is bounded: pseudo-coherence and quasi-coherence of `Lx^*E` are automatic (Stacks
  08H4, 08JL, 08F4).
* `FourierMukai.Perfectness.exists_dbCoh_pull_iff_forall_dbCoh_pull`: Lemma 3.8
  (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): for `p ∈ |X|` and `E`
  pseudo-coherent on `X`, `Li^*E ∈ D^b_coh(k)` for some representative `i` of `p` iff `Lt^*E ∈
  D^b_coh(L)` for every representative `t`.

## Implementation notes

### Proof

Two representatives of the same point have a common extension (Stacks 03BU, AxiomMath's
`FieldValuedPoint.class_eq_class_iff`): a representative `r : Spec(ℓ) ⟶ X` with `r = i ∘ c` and
`r = t ∘ c'` for morphisms `c : Spec(ℓ) ⟶ Spec(k)`, `c' : Spec(ℓ) ⟶ Spec(L)`
(`hom_eq_fieldMap_comp`).  So it suffices to compare a representative `x` with one `r = x ∘ c`
dominating it (`isBounded_pull_iff_of_dominates`).  A morphism of field spectra is flat and
surjective (`AlgebraicSpace.isFlatHom_fieldMap`, `AlgebraicSpace.isSurjective_fieldMap`).  Then
`Lr^*E ≅ Lc^*(Lx^*E)` (Stacks 0D6D, `BaseChange.pullComp`), `Hⁿ(Lc^*M) ≅ c^*Hⁿ(M)` for flat `c`
(`AlgebraicSpace.homologyPullIsoOfIsFlat`), and `c^*` detects zero on quasi-coherent modules because
`c` is faithfully flat (GL26 Lemma 2.15,
`AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`): `Lx^*E` is
bounded iff `Lr^*E` is.  Pseudo-coherence and quasi-coherence of `Lx^*E` hold for every
representative (Stacks 08H4 for spaces, 08JL, 08F4), so `D^b_coh` membership is boundedness.
Compare Lemmas 2.15 and 3.7.

### Formal statements

* A representative of `p` is a `Representative X` (AxiomMath's field-valued point, a field `k`
  with `Spec(k)` in the site and a section of `X` over it; `FourierMukai/Statements/Notions.lean`),
  `x.hom : Spec(k) ⟶ X` its morphism and `x.Represents p` that its class is `p`.
  `D^b_coh(k)` is `DbCoh` of the space `Spec(k)` (bounded, pseudo-coherent, quasi-coherent
  cohomology; GL26 §2.2).

### Lemma 3.9

**Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`) is
`Perfectness.exists_dbCoh_pull_iff_forall_generalization`.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional` and
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`.

## References

* [GL26] Lemmas 2.15 and 3.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BU, 08F4, 08H4, 08JL, 0D6D.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Boundedness along a dominating representative -/

section Bounded

/-- **Boundedness is invariant under faithfully flat pullback** of objects of `D_qc`: for `g`
flat and surjective and `M ∈ D_qc`, `Lg^*M` is bounded iff `M` is (GL26 Lemma 2.15 and
`Hⁿ(Lg^*M) ≅ g^*Hⁿ(M)`). -/
theorem isBounded_pull_iff_of_isFlat_of_isSurjective {Y Z : AlgebraicSpaces B S hS} (g : Y ⟶ Z)
    (hg : IsFlatHom g) (hs : IsSurjective B S hS g.hom) (M : D B S hS Z) (hM : Dqc Z M) :
    DerivedCategoryB.IsBounded ((pull g).obj M) ↔ DerivedCategoryB.IsBounded M := by
  have hzero : ∀ n, IsZero ((DerivedCategory.homologyFunctor _ n).obj ((pull g).obj M)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ n).obj M) := fun n ↦
    ⟨fun h ↦ AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
        g hg hs M n (hM n) h,
      fun h ↦ ((modulePullback B S hS g).map_isZero h).of_iso
        (AlgebraicSpace.homologyPullIsoOfIsFlat g hg n M)⟩
  simp only [DerivedCategoryB.IsBounded, DerivedCategoryB.IsBoundedBelow,
    DerivedCategoryB.IsBoundedAbove, hzero]

/-- **Lemma 3.8, the step** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`):
if the representative `r` dominates `x`, then for `E ∈ D_qc(X)`, `Lr^*E` is bounded iff `Lx^*E`
is. -/
theorem isBounded_pull_iff_of_dominates {X : AlgebraicSpaces B S hS} {r x : Representative X}
    (c : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
    (hc : X.1.map c.op x.value = r.value) (E : D B S hS X) (hE : Dqc X E) :
    DerivedCategoryB.IsBounded ((pull r.hom).obj E) ↔
      DerivedCategoryB.IsBounded ((pull x.hom).obj E) := by
  have e : (pull r.hom).obj E ≅ (pull (fieldMap c)).obj ((pull x.hom).obj E) :=
    eqToIso (by rw [hom_eq_fieldMap_comp c hc]) ≪≫
        (BaseChange.pullComp B S hS (fieldMap c) x.hom).app E
  rw [show DerivedCategoryB.IsBounded ((pull r.hom).obj E) ↔
      DerivedCategoryB.IsBounded ((pull (fieldMap c)).obj ((pull x.hom).obj E)) from
    ⟨DerivedCategoryB.isBounded_of_iso e, DerivedCategoryB.isBounded_of_iso e.symm⟩]
  exact isBounded_pull_iff_of_isFlat_of_isSurjective (fieldMap c)
    (isFlatHom_fieldMap c) (isSurjective_fieldMap c) _
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E
      hE)

end Bounded

/-! ### Lemma 3.8 -/

/-- For `E` pseudo-coherent, `Lx^*E ∈ D^b_coh` iff `Lx^*E` is bounded: pseudo-coherence and
quasi-coherence of `Lx^*E` are automatic (Stacks 08H4, 08JL, 08F4). -/
theorem dbCoh_pull_iff_isBounded {X : AlgebraicSpaces B S hS} (x : Representative X)
    (E : D B S hS X) (hE : AlgebraicSpace.IsPseudoCoherent X E) :
    DbCoh x.space ((pull x.hom).obj E) ↔ DerivedCategoryB.IsBounded ((pull x.hom).obj E) :=
  ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h,
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E
    (AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional B S hS X.1 X.2 E
      hE)⟩,
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback x.hom E hE⟩⟩

/-- **Lemma 3.8** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): for
`p ∈ |X|` and `E` pseudo-coherent on `X`, the following are equivalent:
1. `Li^*E ∈ D^b_coh(k)` for some `i : Spec(k) ⟶ X` representing `p`;
2. `Lt^*E ∈ D^b_coh(L)` for every `t : Spec(L) ⟶ X` representing `p`.

Source statement: Let $X$ be an algebraic space. Fix $p\in |X|$. For any pseudocoherent complex $E$
on $X$, the following are equivalent: (1) $\mathbf{L}i^\ast E\in D^b_{\operatorname{coh}}(k)$ for
some $i\colon \operatorname{Spec}(k) \to X$ that represents $p$ (2) $\mathbf{L}t^\ast E\in
D^b_{\operatorname{coh}}(L)$ for any $t\colon \operatorname{Spec}(L) \to X$ that represents $p$. -/
@[paper GL26 "lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class"]
theorem exists_dbCoh_pull_iff_forall_dbCoh_pull {X : AlgebraicSpaces B S hS} (p : Pts X) (E : D B S
    hS X)
    (hE : AlgebraicSpace.IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ t : Representative X, t.Represents p → DbCoh t.space ((pull t.hom).obj E) := by
  have hqc : Dqc X E := AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional B
    S hS X.1 X.2 E hE
  constructor
  · rintro ⟨i, rfl, hi⟩ t ht
    obtain ⟨r, ⟨c, hc⟩, ⟨c', hc'⟩⟩ :=
      (FieldValuedPoint.class_eq_class_iff B S hS X.1 i t).1 ht.symm
    rw [dbCoh_pull_iff_isBounded t E hE,
      ← isBounded_pull_iff_of_dominates c' hc' E hqc,
      isBounded_pull_iff_of_dominates c hc E hqc,
      ← dbCoh_pull_iff_isBounded i E hE]
    exact hi
  · intro h
    obtain ⟨i, rfl⟩ := Quot.exists_rep p
    exact ⟨i, rfl, h i rfl⟩

end FourierMukai.Perfectness
