/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteThickening
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardReflectsIsomorphisms
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.InfinitesimalNeighbourhood
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import Preliminaries.DerivedCategories.Sup

/-!
# Direct images of complexes with support finite over the base

Let `q : V ⟶ T` be a proper morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed
immersion such that `p ≫ q` is finite.  On the objects of `Dᵇ_coh(V)` supported on `|W|`, the
derived direct image `Rq_*` commutes with cohomology sheaves, reflects zero objects and preserves
the top degree of nonzero cohomology.

## Main definitions

* `DCAG.AlgebraicSpace.homologyPushIso`: `Hʲ(Rf_* E) ≅ f_* Hʲ(E)` for `f` affine and `E`
  with quasi-coherent cohomology.

## Main results

* `DCAG.AlgebraicSpace.nonempty_homology_push_iso_of_isFinite`,
  `DCAG.AlgebraicSpace.isZero_modulePushforward_obj_iff_of_isFinite`,
  `DCAG.AlgebraicSpace.sup_push_of_isFinite`: the three assertions of [Lan26k, Lemma 4.3].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.3.
* [GL26] Lemma 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08II, 09ZX, 0A4X.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For an affine morphism `f` and an object `E` with quasi-coherent cohomology,
`Hʲ(Rf_* E) ≅ f_* Hʲ(E)`: AxiomMath's `Space.homologyDerivedModulePushforwardIsoOfIsAffineHom`
(Stacks 08II), for the derived direct image `push f`. -/
def homologyPushIso {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsAffineHom B S hS f.hom)
    {E : D B S hS Y} (hE : Dqc Y E) (j : ℤ) :
    (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
        ((push f).obj E) ≅
      (modulePushforward B S hS f).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj E) :=
  (DerivedCategory.homologyFunctor _ j).mapIso
      ((smallEtaleDerivedModulePushforwardIso B S hS f).app E) ≪≫
    homologyDerivedModulePushforwardIsoOfIsAffineHom B S hS f hf
      (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
      (DCAG.Homology.DerivedSquare.totalRightDerivedUnit (modulePushforward B S hS f)) E hE j

/-- A module placed in degree 0 has no cohomology in other degrees. -/
theorem isZero_homology_singleFunctor_obj {X : AlgebraicSpaces B S hS}
    (M : Space.Modules.{u, u} B S hS X.1 X.2) {j : ℤ} (hj : j ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain h | h := hj.lt_or_gt
  · exact DerivedCategory.isZero_of_isGE _ 0 j h
  · exact DerivedCategory.isZero_of_isLE _ 0 j h

/-- Let `g` be affine and `N` a quasi-coherent module with `g_* N = 0`.  Then `Rg_*(N[0]) = 0`. -/
private lemma isZero_push_singleFunctor_obj {Y X : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsAffineHom B S hS g.hom) {N : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (hE : Dqc Y ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS _ _) 0).obj N))
    (h0 : IsZero ((modulePushforward B S hS g).obj N)) :
    IsZero ((push g).obj ((DerivedCategory.singleFunctor _ 0).obj N)) := by
  by_contra hne
  obtain ⟨j, hj⟩ := DerivedCategory.exists_not_isZero_homology hne
  refine hj ((homologyPushIso g hg hE j).isZero_iff.2 ?_)
  have := modulePushforward_additive B S hS g
  obtain rfl | h := eq_or_ne j 0
  · exact h0.of_iso ((modulePushforward B S hS g).mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N))
  · exact Functor.map_isZero _ (isZero_homology_singleFunctor_obj N h)

variable {V T W : AlgebraicSpaces B S hS} (q : V ⟶ T) (p : W ⟶ V)

/-- Let `q : V ⟶ T` be proper and `p : W ⟶ V` a closed immersion with `p ≫ q` finite.  Then the
restriction of `q` to each infinitesimal neighbourhood of `W` in `V` is finite. -/
theorem isFinite_nthOrderNeighbourhoodInclusion_comp (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom) (n : ℕ) :
    IsFinite B S hS (nthOrderNeighbourhoodInclusion B S hS V
      (closedSubspaceOfIsClosedImmersion B S hS p hp) n ≫ q).hom := by
  let Z := closedSubspaceOfIsClosedImmersion B S hS p hp
  let Zn := nthOrderNeighbourhood B S hS V Z n
  have := mono_of_isClosedImmersion B S hS p.hom hp
  have hr : IsIso (Subfunctor.toRange p.hom) := inferInstance
  let G := Z.1.preimage Zn.1.ι
  let a : G.toFunctor ⟶ Z.1.toFunctor := Z.1.fromPreimage Zn.1.ι
  have ha : a ≫ Z.1.ι = G.ι ≫ Zn.1.ι := Subfunctor.fromPreimage_ι Z.1 Zn.1.ι
  have : IsIso a := Subfunctor.isIso_fromPreimage_of_le_range Z.1 Zn.1.ι fun _ x hx ↦
    ⟨⟨x, le_nthOrderNeighbourhood B S hS V Z n _ hx⟩, rfl⟩
  let β : G.toFunctor ≅ W.1 := asIso a ≪≫ (asIso (Subfunctor.toRange p.hom)).symm
  let b := β.hom
  have hb : b ≫ p.hom = G.ι ≫ Zn.1.ι := by
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) ?_).trans ha)
    exact (Iso.inv_comp_eq _).2 (Subfunctor.toRange_ι p.hom).symm
  refine isFinite_of_isThickening_of_isFinite_ι_comp B S hS _ ?_
    (isThickening_preimage_nthOrderNeighbourhood B S hS V Z n) ?_
  · exact isProper_comp' B S hS _ _ V.2 T.2
      (isProper_of_isClosedImmersion B S hS (closedSubspaceSpace B S hS V Zn).2 V.2 _ Zn.2.2) hq
  · have h : b ≫ (p ≫ q).hom = G.ι ≫ Zn.1.ι ≫ q.hom := by
      rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, hb, Category.assoc]
    exact isFinite_of_isPullback B S hS (IsPullback.of_horiz_isIso (snd := G.ι ≫ Zn.1.ι ≫ q.hom)
      (fst := b) (f := (p ≫ q).hom) (g := 𝟙 _) ⟨by rw [h, Category.comp_id]⟩) hqp

variable (hT : IsNoetherianSpace T) (hq : IsProperHom q)
  (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)

include hT hq hp hqp

/-- **Lemma 4.3** (`lem:finite_support_exact`), the cohomology sheaves.  Let `q : V ⟶ T` be a proper
morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed immersion with `p ≫ q` finite.  For
`C` in `Dᵇ_coh(V)` supported on `|W|`, `Hʲ(Rq_* C) ≅ q_* Hʲ(C)` for every `j`.

Source statement: Let $q\colon V\to T$ be a proper morphism of Noetherian algebraic spaces.  Suppose
$p\colon W\to V$ is a closed immersion such that $q \circ p$ is finite.  Then for every $C\in
D^b_{\operatorname{coh},|p|(|W|)}(V)$ there exist isomorphisms $\mathcal{H}^j(\mathbf{R}q_{\ast}C)
\cong q_{\ast}\mathcal{H}^j(C)$ for every $j\in\mathbb{Z}$. Moreover, if $M$ is a coherent sheaf on
$V$ supported on $|W|$, then $q_{\ast}M=0$ if, and only if, $M=0$.  Consequently, for every nonzero
$C\in D^b_{\operatorname{coh},|p|(|W|)}(V)$, $\operatorname{sup}(\mathbf{R}q_{\ast}C) =
\operatorname{sup}(C)$.

Only `T` is assumed Noetherian; `V` is then Noetherian, `q` being proper.  The proof uses Lemma 4.2
(`exists_iso_push_nthOrderNeighbourhood`) and AxiomMath's Stacks 0A4X (finite morphisms are the
proper ones with discrete fibres), Stacks 09ZX (base change of thickenings) and Stacks 08II (for a
finite, hence affine, morphism the derived direct image commutes with cohomology sheaves). -/
@[paper Lan26k "lem:finite_support_exact" "(cohomology sheaves)"]
theorem nonempty_homology_push_iso_of_isFinite {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) (j : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS T.1 T.2) j).obj
        ((push q).obj C) ≅
      (modulePushforward B S hS q).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) j).obj C)) := by
  have hV := isNoetherianSpace_of_isProperHom q hT hq
  obtain ⟨n, Cn, hCn, ⟨e⟩⟩ := exists_iso_push_nthOrderNeighbourhood hV p hp hC
  let i := nthOrderNeighbourhoodInclusion B S hS V
    (closedSubspaceOfIsClosedImmersion B S hS p hp) n
  have hi : IsAffineHom B S hS i.hom := (isFinite_of_isClosedImmersion B S hS i.hom
    (nthOrderNeighbourhood B S hS V (closedSubspaceOfIsClosedImmersion B S hS p hp) n).2.2)
    |>.isAffineHom
  have hiq : IsAffineHom B S hS (i ≫ q).hom :=
    (isFinite_nthOrderNeighbourhoodInclusion_comp q p hq hp hqp n).isAffineHom
  exact ⟨(DerivedCategory.homologyFunctor _ j).mapIso ((push q).mapIso e ≪≫
      (smallEtaleDerivedPushforwardCompIso B S hS i q).app Cn) ≪≫
    homologyPushIso (i ≫ q) hiq hCn.1.2 j ≪≫ (modulePushforwardCompIso B S hS i q).symm.app _ ≪≫
    (modulePushforward B S hS q).mapIso ((homologyPushIso i hi hCn.1.2 j).symm ≪≫
      (DerivedCategory.homologyFunctor _ j).mapIso e.symm)⟩

/-- **Lemma 4.3** (`lem:finite_support_exact`), the vanishing of the direct image.  Let `q : V ⟶ T`
be a proper morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed immersion with `p ≫ q`
finite.  A coherent module `M` on `V` supported on `|W|` is zero if and only if `q_* M` is zero.

The source statement is quoted at `nonempty_homology_push_iso_of_isFinite`.  The proof uses [GL26,
Lemma 3.2] (`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`): the derived direct image
along a finite morphism reflects zero objects. -/
@[paper Lan26k "lem:finite_support_exact" "(vanishing)"]
theorem isZero_modulePushforward_obj_iff_of_isFinite {M : Space.Modules.{u, u} B S hS V.1 V.2}
    (hM : IsCoherent B S hS V.1 V.2 M)
    (hMp : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj M) ⊆ Set.range (ptsMap p)) :
    IsZero ((modulePushforward B S hS q).obj M) ↔ IsZero M := by
  have := modulePushforward_additive B S hS q
  refine ⟨fun h ↦ ?_, fun h ↦ (modulePushforward B S hS q).map_isZero h⟩
  have hV := isNoetherianSpace_of_isProperHom q hT hq
  let Z := closedSubspaceOfIsClosedImmersion B S hS p hp
  rw [range_ptsMap_eq_range_closedSubspaceOfIsClosedImmersion p hp] at hMp
  obtain ⟨n, hn⟩ := (cohSupported_iff_exists_idealPowSubmodule_eq_bot hV Z ⟨M, hM⟩).1 hMp
  let i := nthOrderNeighbourhoodInclusion B S hS V Z n
  have hW := isNoetherian_closedSubfunctor B S hS B.contains_terminal V hV
    (nthOrderNeighbourhood B S hS V Z n).2
  obtain ⟨N, hN, ⟨e⟩⟩ :=
    exists_isCoherent_modulePushforward_nthOrderNeighbourhoodInclusion_iso hV Z n hM
      (le_bot_iff.1 ((idealPowSubmodule_antitone _ _ n.le_succ).trans hn.le))
  have hg := isFinite_nthOrderNeighbourhoodInclusion_comp q p hq hp hqp n
  have h0 : IsZero ((modulePushforward B S hS (i ≫ q)).obj N) :=
    h.of_iso ((modulePushforwardCompIso B S hS i q).symm.app N ≪≫
      (modulePushforward B S hS q).mapIso e)
  let E : D B S hS _ := (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS _ _) 0).obj N
  have hE : Dqc _ E := DerivedCategoryB.derivedCategoryB_singleFunctor_obj _
    (isWeakSerre_isQuasicoherentOnSite _) 0 hN.toIsQuasicoherentOnSite
  have hpush : IsZero ((push (i ≫ q)).obj E) :=
    isZero_push_singleFunctor_obj (i ≫ q) hg.isAffineHom hE h0
  have hE0 : IsZero E := isZero_of_isZero_push_of_isQuasiAffineHom (i ≫ q)
    (isQuasiAffineHom_of_isAffineHom _ hg.isAffineHom) hW.1 hW.2.1 hT.2.1 E hE hpush
  have hN0 : IsZero N := ((DerivedCategory.homologyFunctor _ 0).map_isZero hE0).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N).symm
  have := modulePushforward_additive B S hS i
  exact ((modulePushforward B S hS i).map_isZero hN0).of_iso e.symm

/-- **Lemma 4.3** (`lem:finite_support_exact`), the top degree.  Let `q : V ⟶ T` be a proper
morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed immersion with `p ≫ q` finite.  For
`C` in `Dᵇ_coh(V)` supported on `|W|`, `sup(Rq_* C) = sup(C)`.

The source statement is quoted at `nonempty_homology_push_iso_of_isFinite`; it is about nonzero `C`.
For `C = 0` both sides are the value of `DerivedCategory.sup` at zero. -/
@[paper Lan26k "lem:finite_support_exact" "(supremum)"]
theorem sup_push_of_isFinite {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) : ((push q).obj C).sup = C.sup := by
  have hV := isNoetherianSpace_of_isProperHom q hT hq
  refine congrArg sSup (Set.ext fun j ↦ not_congr ?_)
  obtain ⟨e⟩ := nonempty_homology_push_iso_of_isFinite q p hT hq hp hqp hC j
  exact e.isZero_iff.trans <| isZero_modulePushforward_obj_iff_of_isFinite q p hT hq hp hqp
    (((dbCoh_iff_of_isNoetherian hV C).1 hC.1).2 j) ((Set.subset_iUnion _ j).trans hC.2)

end DCAG.AlgebraicSpace
