/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardHigherDirectImages
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangePasting
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityPullbackComparisonCanonical
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperPermanence
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedCriteria
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas

/-!
# The definitions of compactifications, of the functors `f^×` and `f^!`, and of their maps

Quasi-compact quasi-separated morphisms between quasi-compact quasi-separated algebraic spaces,
Nagata compactifications of a morphism, the right adjoint `f^×` of `Rf_*` on `D_qc`, the functor
`f^!` of a compactification, and the maps between them of [GL26, Section 2]: the base change maps,
`χ`, `σ` and `ρ`.  This file holds definitions only; their API is in
`FourierMukai/Duality/Basic.lean`, which imports it.

## Main definitions

* `FourierMukai.Duality.IsQcqsHom`: the hypotheses under which `Rf_*` on `D_qc` has a right
  adjoint.
* `FourierMukai.Duality.Compactification`: Nagata compactifications.
* `FourierMukai.Duality.upperTimes`, `FourierMukai.Duality.upperTimesAdj`: the right
  adjoint `f^×` of `Rf_*` on `D_qc`, and the adjunction.
* `FourierMukai.Duality.upperShriek`: the functor `f^!` of a compactification of `f`.
* `FourierMukai.Duality.upperTimesCompIso`: `δ(f,g) : (g ∘ f)^× ≅ f^× ∘ g^×`.
* `FourierMukai.Duality.upperTimesBaseChange`,
  `FourierMukai.Duality.shriekBaseChange`: the base change maps
  `Lu^* g^× ⟶ f^× Lv^*` and `Lu^* f^! ⟶ f'^! Lv^*`.
* `FourierMukai.Duality.chi`, `FourierMukai.Duality.chiNat`,
  `FourierMukai.Duality.sigmaNat`: `χ(f,E,G)` and `σ(f,E,G)`, natural in `E` and `G`.
* `FourierMukai.Duality.RhoData`, `FourierMukai.Duality.rhoOfIso`:
  compactifications of `f`, of `g` and of the morphism between them, and `ρ(f,g)`.

## References

* [Nee23, Theorem 1.8]
* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section

/-- The hypotheses of Stacks 0E55 on a morphism `f : X ⟶ Y`: `X` quasi-compact and
quasi-separated, `Y` quasi-separated, and `f` quasi-compact and quasi-separated (the last two
follow from the first three, Stacks 073B; they are recorded so that `Rf_*` on `D_qc` can be
written). -/
structure IsQcqsHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Prop where
  /-- The source is quasi-compact. -/
  srcQc : IsQuasiCompactSpace B S hS X.1
  /-- The source is quasi-separated. -/
  srcQs : IsQuasiSeparatedSpace X
  /-- The target is quasi-separated. -/
  tgtQs : IsQuasiSeparatedSpace Y
  /-- The morphism is quasi-compact. -/
  qc : IsQuasiCompact B S hS f.hom
  /-- The morphism is quasi-separated. -/
  qs : IsQuasiSeparated B S hS f.hom

end

/-- **A Nagata compactification** of `f : Y ⟶ X` (GL26 `sec:duality_2cats`; Stacks 0F44):
a factorization `f = p ∘ j` (in Lean, `j ≫ p = f`) with `j : Y ⟶ Y'` an open immersion and
`p : Y' ⟶ X` proper. -/
structure Compactification {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) where
  /-- The compactifying space `Y'`. -/
  space : AlgebraicSpaces B S hS
  /-- The open immersion `j : Y ⟶ Y'`. -/
  j : Y ⟶ space
  /-- The proper morphism `p : Y' ⟶ X`. -/
  p : space ⟶ X
  /-- The morphism `j` is an open immersion. -/
  isOpenImmersion_j : IsOpenImmersion B S hS j.hom
  /-- The morphism `p` is proper. -/
  isProper_p : IsProper B S hS p.hom
  /-- The factorization `f = p ∘ j`. -/
  fac : j ≫ p = f

section Functors

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **`f^× : D_qc(Y) ⥤ D_qc(X)`** (GL26 `sec:duality_functors`): the right adjoint of
`Rf_* : D_qc(X) ⥤ D_qc(Y)` (Stacks 0E55), AxiomMath's
`AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint`.  An abbreviation, so that AxiomMath's
results on that functor apply to it as they stand. -/
abbrev upperTimes {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f) :
    (Dqc Y).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  quasicoherentDerivedRightAdjoint B.contains_terminal f hf.srcQc hf.srcQs hf.tgtQs

/-- The adjunction `Rf_* ⊣ f^×` on `D_qc`; its counit is the trace map (Stacks 0E5K).  AxiomMath's
`AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointAdjunction`, an abbreviation, so that
AxiomMath's results on that adjunction apply to it as they stand. -/
abbrev upperTimesAdj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f) :
    pushQc f hf.qc hf.qs ⊣ upperTimes f hf :=
  quasicoherentDerivedRightAdjointAdjunction B.contains_terminal f hf.srcQc hf.srcQs hf.tgtQs
    hf.qc hf.qs

/-- **`f^! := Lj^* ∘ p^×`** (GL26 `sec:duality_functors`, [Nee23, Construction 9.4]) for a
Nagata compactification `c : f = p ∘ j` of `f : Y ⟶ X`, `X` quasi-compact and quasi-separated:
the functor `D_qc(X) ⥤ D_qc(Y)`, `E ↦ Lj^*(p^× E)`. -/
def upperShriek {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  have hqs : IsQuasiSeparated B S hS c.p.hom :=
    isQuasiSeparated_of_isSeparated B S hS c.isProper_p.1
  upperTimes c.p
      ⟨AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS X.2 hXqc c.p.hom
          c.isProper_p.2.1.2,
        isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal c.space.2 hXqs
          hqs, hXqs,
        c.isProper_p.2.1.2, hqs⟩ ⋙
    pullQc c.j

/-- `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` on `D_qc` (Stacks 0D6E, AxiomMath's
`smallEtaleDerivedPushforwardCompIso`, restricted to the full subcategories). -/
def pushQcCompIso {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hfgqc : IsQuasiCompact B S hS (f ≫ g).hom) (hfgqs : IsQuasiSeparated B S hS (f ≫ g).hom) :
    pushQc f hfqc hfqs ⋙ pushQc g hgqc hgqs ≅ pushQc (f ≫ g) hfgqc hfgqs :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ ((smallEtaleDerivedPushforwardCompIso B S hS f g).app E.obj))
    (fun φ ↦ ObjectProperty.hom_ext _
      ((smallEtaleDerivedPushforwardCompIso B S hS f g).hom.naturality φ.hom))

/-- **`δ(f,g) : (g ∘ f)^× ≅ f^× ∘ g^×`** (GL26 `sec:duality_functors`; in Lean `f ≫ g` is
`g ∘ f`): the pseudofunctoriality of `(-)^×`, by uniqueness of right adjoints from
`R(g ∘ f)_* ≅ Rg_* ∘ Rf_*` (Mathlib's `Adjunction.comp`, `Adjunction.rightAdjointUniq`). -/
def upperTimesCompIso {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsQcqsHom f) (hg : IsQcqsHom g) (hfg : IsQcqsHom (f ≫ g)) :
    upperTimes
        (f ≫ g) hfg ≅ upperTimes g hg ⋙ upperTimes f hf :=
  (upperTimesAdj (f ≫ g) hfg).rightAdjointUniq
    (((upperTimesAdj f hf).comp (upperTimesAdj g hg)).ofNatIsoLeft
      (pushQcCompIso f g hf.qc hf.qs hg.qc hg.qs hfg.qc hfg.qs))

end Functors

end FourierMukai.Duality

/-! ### The base change maps, `χ`, `σ` and `ρ` -/

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `f^×` depends only on `f`: equal morphisms have isomorphic twisted inverse images. -/
def upperTimesCongr {X Y : AlgebraicSpaces B S hS} {f f' : X ⟶ Y} (h : f = f')
    (hf : IsQcqsHom f) (hf' : IsQcqsHom f') : upperTimes f hf ≅ upperTimes f' hf' :=
  eqToIso (by subst h; rfl)

section Square

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **The base change map `Lu^* ∘ g^× ⟶ f^× ∘ Lv^*`** (GL26 `lem:neeman188`; Stacks 0E5D) of a
cartesian square `W = X ×_Z Y` with `v` flat, `g` satisfying the hypotheses of Stacks 0E55 and
`Y` quasi-compact and quasi-separated. -/
def upperTimesBaseChange (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hv : IsFlat B S hS v.hom) :
    upperTimes g hg ⋙ pullQc u ⟶
      pullQc v ⋙ upperTimes f
        ⟨isQuasiCompactSpace_of_isPullback B.contains_terminal sq hg.srcQc hg.tgtQs hYqc,
          isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hg.srcQs hYqs, hYqs,
          isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y.2 hYqs
            (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hg.srcQc hg.tgtQs hYqc) f.hom,
          isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal W.2
            (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hg.srcQs hYqs)
            f.hom⟩ :=
  quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hg.srcQc hg.srcQs hg.tgtQs
    hYqc hYqs
    (torIndependent_of_isFlat_left v g hv).symm

end Square

section BaseChangeOfCompactification

variable {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {v : X' ⟶ X} {u : Y' ⟶ Y}
  {f' : Y' ⟶ X'} (sq : IsPullback u f' f v) (c : Compactification f)

/-- The open immersion `j' : Y' ⟶ Ycpt ×_X X'` induced by `j ∘ u` and `f'`, for the
compactifying space `Ycpt` of `c`.  An abbreviation: Mathlib's `pullback.lift_fst` and
`pullback.lift_snd` are applied to it. -/
abbrev compactificationBaseChangeJ : Y' ⟶ pullback c.p v :=
  pullback.lift (u ≫ c.j) f' (by rw [Category.assoc, c.fac, sq.w])

/-- **The base change of a compactification** `c : f = p ∘ j` along `v : X' ⟶ X`:
`f' = p' ∘ j'` with `Ycpt' = Ycpt ×_X X'`, `p'` the projection and `j' = (j ∘ u, f')`. -/
@[simps]
def compactificationBaseChange : Compactification f' where
  space := pullback c.p v
  j := compactificationBaseChangeJ sq c
  p := pullback.snd c.p v
  isOpenImmersion_j :=
    isOpenImmersion_of_isPullback _ _ _ (IsPullback.of_right (h₁₂ := pullback.snd c.p v)
      (h₂₂ := c.p) (v₁₃ := v) (by rw [pullback.lift_snd, c.fac]; exact sq.flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback c.p v).flip).flip c.isOpenImmersion_j
  isProper_p :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback c.p v)
      c.isProper_p
  fac := pullback.lift_snd _ _ _

/-- **The base change morphism `Lu^* f^! ⟶ f'^! Lv^*`** (GL26 `lem:neeman188`, first part) for
the compactification `c` of `f` and its base change `compactificationBaseChange sq c` of `f'`. -/
def shriekBaseChange (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hX'N : IsNoetherian B S hS B.contains_terminal X'.1)
    (hvf : IsFlat B S hS v.hom) :
    upperShriek c hXN.1 hXN.2.1 ⋙ pullQc u ⟶
      pullQc v ⋙ upperShriek (compactificationBaseChange sq c) hX'N.1 hX'N.2.1 :=
  have hqs : IsQuasiSeparated B S hS c.p.hom :=
    isQuasiSeparated_of_isSeparated B S hS c.isProper_p.1
  have hp : IsQcqsHom c.p :=
    ⟨AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS X.2 hXN.1 c.p.hom
        c.isProper_p.2.1.2,
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal c.space.2 hXN.2.1
        hqs, hXN.2.1,
      c.isProper_p.2.1.2, hqs⟩
  (Functor.isoWhiskerLeft (upperTimes c.p hp)
      ((quasicoherentDerivedModulePullbackCompIso u c.j) ≪≫
        eqToIso (by rw [← pullback.lift_fst (u ≫ c.j) f' (by rw [Category.assoc, c.fac, sq.w])])
        ≪≫ (quasicoherentDerivedModulePullbackCompIso (compactificationBaseChangeJ sq c)
          (pullback.fst c.p v)).symm)).hom ≫
    Functor.whiskerRight (upperTimesBaseChange (IsPullback.of_hasPullback c.p v) hp hX'N.1
      hX'N.2.1 hvf) (pullQc (compactificationBaseChangeJ sq c))

end BaseChangeOfCompactification

section Tensor

variable (B S hS) in
/-- `⊗^L : D_qc(X) × D_qc(X) ⥤ D_qc(X)` as a curried bifunctor: AxiomMath's
`quasicoherentDerivedTensor`, the restriction of `- ⊗^L -` (Stacks 08F5).  An abbreviation: it is
the notation of the statements for AxiomMath's functor. -/
abbrev tensorQcBi (X : AlgebraicSpaces B S hS) :
    (AlgebraicSpace.Dqc X).FullSubcategory ⥤ (AlgebraicSpace.Dqc X).FullSubcategory ⥤
      (AlgebraicSpace.Dqc X).FullSubcategory :=
  quasicoherentDerivedTensor B S hS X

/-- The data of Stacks 0E5P for `f` on `D_qc`: the tensor products of `D_qc(X)` and `D_qc(Y)`,
`Lf^* ⊣ Rf_*` on `D_qc`, and Stacks 07A4 (AxiomMath's `quasicoherentPullbackComparisonData`).  An
abbreviation: it is the notation of the statements for AxiomMath's data. -/
abbrev chiData {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f) :
    PullbackComparisonData B S hS f :=
  quasicoherentPullbackComparisonData f hf.qc hf.qs

/-- **The map `χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)`** (GL26 `lem:neeman189`, [Nee23, Theorem
1.8.10]; Stacks 0E5P, two-variable form), for `f : X ⟶ Y` satisfying the hypotheses of Stacks 0E55
and `E, G ∈ D_qc(Y)`: the map adjoint (for `Rf_* ⊣ f^×`) to the inverse of the projection formula
`Rf_*(Lf^*E ⊗^L f^×G) ≅ E ⊗^L Rf_*f^×G` followed by `E ⊗^L` the trace map. -/
def chi {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f)
    (E G : (AlgebraicSpace.Dqc Y).FullSubcategory) :
    ((tensorQcBi B S hS X).obj ((pullQc f).obj E)).obj ((upperTimes f hf).obj G) ⟶
      (upperTimes f hf).obj (((tensorQcBi B S hS Y).obj E).obj G) :=
  (chiData f hf).compareWithPullbackTensor (upperTimesAdj f hf) E G

/-- **Lemma 2.24** (`lem:neeman189`), the map `χ`, as a natural transformation of bifunctors
`D_qc(Y) × D_qc(Y) ⥤ D_qc(X)`: `(E, G) ↦ (Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G))`.

The source statement is quoted at `isIso_chi_of_perf`. -/
@[paper GL26 "lem:neeman189" "(χ, bifunctorial)"]
def chiNat {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f) :
    (pullQc f).prod (upperTimes f hf) ⋙ Functor.uncurry.obj (tensorQcBi B S hS X) ⟶
      Functor.uncurry.obj (tensorQcBi B S hS Y) ⋙ upperTimes f hf where
  app K := chi f hf K.1 K.2
  naturality {_ _} g := (Category.assoc _ _ _).trans
    ((chiData f hf).compareWithPullbackTensor_naturality (upperTimesAdj f hf) g.1 g.2)

/-- `Lj^*(A ⊗^L B) ≅ Lj^*A ⊗^L Lj^*B` on `D_qc`, as bifunctors (Stacks 07A4, AxiomMath's
`smallEtaleDerivedPullbackTensorIso`, restricted to the full subcategories). -/
def pullTensorIso {X Y : AlgebraicSpaces B S hS} (j : Y ⟶ X) :
    Functor.uncurry.obj (tensorQcBi B S hS X) ⋙ pullQc j ≅
      (pullQc j).prod (pullQc j) ⋙ Functor.uncurry.obj (tensorQcBi B S hS Y) :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _
      ((smallEtaleDerivedPullbackTensorIso j).app (K.1.obj, K.2.obj)))
    (fun {K K'} g ↦ by
      ext
      exact (smallEtaleDerivedPullbackTensorIso j).hom.naturality
        ((g.1.hom, g.2.hom) : ((K.1.obj, K.2.obj) : _ × _) ⟶ (K'.1.obj, K'.2.obj)))

/-- `Lf^* ≅ Lp^* ⋙ Lj^*` on `D_qc` for a compactification `f = p ∘ j` (Stacks 0D6D). -/
def pullQcCompactificationIso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c : Compactification f) : pullQc f ≅ pullQc c.p ⋙ pullQc c.j :=
  eqToIso (by rw [c.fac]) ≪≫ (quasicoherentDerivedModulePullbackCompIso c.j c.p).symm

/-- **`σ` as a natural transformation of bifunctors** `D_qc(X) × D_qc(X) ⥤ D_qc(Y)`, for a
compactification `c : f = p ∘ j`:
`Lf^*E ⊗ Lj^*p^×G ≅ Lj^*Lp^*E ⊗ Lj^*p^×G ≅ Lj^*(Lp^*E ⊗ p^×G) ⟶ Lj^*p^×(E ⊗ G)`. -/
@[paper GL26 "lem:neeman189" "σ, bifunctorial, for X qcqs and any compactification"]
def sigmaNat {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    (pullQc f).prod (upperShriek c hXqc hXqs) ⋙ Functor.uncurry.obj (tensorQcBi B S hS Y) ⟶
      Functor.uncurry.obj (tensorQcBi B S hS X) ⋙ upperShriek c hXqc hXqs :=
  have hqs : IsQuasiSeparated B S hS c.p.hom :=
    isQuasiSeparated_of_isSeparated B S hS c.isProper_p.1
  have hp : IsQcqsHom c.p :=
    ⟨AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS X.2 hXqc c.p.hom
        c.isProper_p.2.1.2,
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal c.space.2 hXqs hqs,
        hXqs,
      c.isProper_p.2.1.2, hqs⟩
  (Functor.isoWhiskerRight (NatIso.prod (pullQcCompactificationIso c) (Iso.refl _)) _).hom ≫
    (Functor.isoWhiskerLeft ((pullQc c.p).prod (upperTimes c.p hp))
      (pullTensorIso c.j)).inv ≫
    Functor.whiskerRight (chiNat c.p hp) (pullQc c.j)

/-- **The map `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)`** (GL26 `lem:neeman189`) for the
compactification `c : f = p ∘ j` defining `f^!`. -/
def sigma {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory) :
    ((tensorQcBi B S hS Y).obj ((pullQc f).obj E)).obj ((upperShriek c hXqc hXqs).obj G) ⟶
      (upperShriek c hXqc hXqs).obj (((tensorQcBi B S hS X).obj E).obj G) :=
  (sigmaNat c hXqc hXqs).app (E, G)

end Tensor

/-- **The data defining `ρ(f,g)`**: compactifications `c₁` of `f` and `c₂` of `g`, and a
compactification `c₃` of the intermediate morphism `p₁ ≫ j₂ : Zcpt ⟶ Ycpt` of their spaces. -/
structure RhoData {Z Y X : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X) where
  /-- A compactification of `f`. -/
  c₁ : Compactification f
  /-- A compactification of `g`. -/
  c₂ : Compactification g
  /-- A compactification of `p₁ ≫ j₂`. -/
  c₃ : Compactification (c₁.p ≫ c₂.j)

namespace RhoData

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)

/-- The composite compactification `g ∘ f = (p₂ ∘ p₃) ∘ (j₃ ∘ j₁)`. -/
@[simps]
def comp : Compactification (f ≫ g) where
  space := D.c₃.space
  j := D.c₁.j ≫ D.c₃.j
  p := D.c₃.p ≫ D.c₂.p
  isOpenImmersion_j :=
    isOpenImmersion_comp B S hS _ _ D.c₁.isOpenImmersion_j D.c₃.isOpenImmersion_j
  isProper_p := isProper_comp' B S hS _ _ D.c₂.space.2 X.2 D.c₃.isProper_p D.c₂.isProper_p
  fac := by
    rw [Category.assoc, ← Category.assoc D.c₃.j, D.c₃.fac, Category.assoc, D.c₂.fac,
      ← Category.assoc, D.c₁.fac]

/-- `U' = W ×_Ycpt Y`.  An abbreviation: its projections are Mathlib's `pullback.fst` and
`pullback.snd`. -/
abbrev U' : AlgebraicSpaces B S hS := pullback D.c₃.p D.c₂.j

/-- The open and closed immersion `i : Zcpt ⟶ W ×_Ycpt Y` induced by `j₃` and `p₁`.  An
abbreviation: Mathlib's `pullback.lift_fst` and `pullback.lift_snd` are applied to it. -/
abbrev i : D.c₁.space ⟶ D.U' := pullback.lift D.c₃.j D.c₁.p D.c₃.fac

end RhoData

/-- **The map `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!`** ([Nee23, Theorem 1.8.6]) for the datum `D`,
`X` and `Y` Noetherian, and an isomorphism `e : i^× ≅ Li^*` for the open and closed immersion
`i : Zcpt ⟶ U' = W ×_Ycpt Y`.  With `u' : U' ⟶ W` and `p' : U' ⟶ Y` the projections, it is the
composite

* `L(j₃ ∘ j₁)^* (p₂ ∘ p₃)^× ≅ L(j₃ ∘ j₁)^* p₃^× p₂^×`, the isomorphism `δ(p₃,p₂)`;
* `L(j₃ ∘ j₁)^* p₃^× p₂^× ≅ Lj₁^* Li^* Lu'^* p₃^× p₂^×`, from `j₃ = u' ∘ i` (Stacks 0D6D, twice);
* `Lj₁^* Li^* Lu'^* p₃^× p₂^× ⟶ Lj₁^* Li^* p'^× Lj₂^* p₂^×`, the base change map (Stacks 0E5D) of
  the cartesian square `(u', p', p₃, j₂)`;
* `Lj₁^* Li^* p'^× Lj₂^* p₂^× ≅ Lj₁^* i^× p'^× Lj₂^* p₂^×`, the isomorphism `e`;
* `Lj₁^* i^× p'^× Lj₂^* p₂^× ≅ Lj₁^* p₁^× Lj₂^* p₂^×`, the isomorphism `δ(i,p')`, from
  `p₁ = p' ∘ i`. -/
def rhoOfIso {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (hi : IsQcqsHom D.i) (e : upperTimes D.i hi ≅ pullQc D.i) :
    upperShriek D.comp hXN.1 hXN.2.1 ⟶
      upperShriek D.c₂ hXN.1 hXN.2.1 ⋙ upperShriek D.c₁ hYN.1 hYN.2.1 :=
  -- a proper morphism to a quasi-compact quasi-separated space satisfies the hypotheses of 0E55
  have hq {V W : AlgebraicSpaces B S hS} (q : V ⟶ W) (hq : IsProper B S hS q.hom)
      (hWqc : IsQuasiCompactSpace B S hS W.1)
      (hWqs : IsQuasiSeparatedSpace W) : IsQcqsHom q :=
    have hqs := isQuasiSeparated_of_isSeparated B S hS hq.1
    ⟨AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS W.2 hWqc q.hom hq.2.1.2,
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal V.2 hWqs hqs, hWqs,
        hq.2.1.2, hqs⟩
  have hp₂ := hq D.c₂.p D.c₂.isProper_p hXN.1 hXN.2.1
  have hp₁ := hq D.c₁.p D.c₁.isProper_p hYN.1 hYN.2.1
  have hp₃ := hq D.c₃.p D.c₃.isProper_p hp₂.srcQc hp₂.srcQs
  have hp₃₂ := hq (D.c₃.p ≫ D.c₂.p) D.comp.isProper_p hXN.1 hXN.2.1
  have hp' := hq (pullback.snd D.c₃.p D.c₂.j)
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback
      (IsPullback.of_hasPullback D.c₃.p D.c₂.j) D.c₃.isProper_p) hYN.1 hYN.2.1
  have hip : IsQcqsHom (D.i ≫ pullback.snd D.c₃.p D.c₂.j) := by
    rw [pullback.lift_snd]; exact hp₁
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  let γ := upperTimesBaseChange (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1 hYN.2.1 hj₂f
  let e₃ : pullQc D.c₃.j ≅ pullQc (pullback.fst D.c₃.p D.c₂.j) ⋙ pullQc D.i :=
    eqToIso (by rw [pullback.lift_fst]) ≪≫
      (quasicoherentDerivedModulePullbackCompIso D.i (pullback.fst D.c₃.p D.c₂.j)).symm
  let eJ : pullQc (D.c₁.j ≫ D.c₃.j) ≅
      pullQc (pullback.fst D.c₃.p D.c₂.j) ⋙ pullQc D.i ⋙ pullQc D.c₁.j :=
    (quasicoherentDerivedModulePullbackCompIso D.c₁.j D.c₃.j).symm ≪≫
      Functor.isoWhiskerRight e₃ (pullQc D.c₁.j)
  let eP : upperTimes (pullback.snd D.c₃.p D.c₂.j) hp' ⋙ pullQc D.i ≅ upperTimes D.c₁.p hp₁ :=
    Functor.isoWhiskerLeft _ e.symm ≪≫
      (FourierMukai.Duality.upperTimesCompIso D.i
        (pullback.snd D.c₃.p D.c₂.j) hi hp' hip).symm ≪≫
      upperTimesCongr (pullback.lift_snd _ _ _) hip hp₁
  (Functor.isoWhiskerRight (FourierMukai.Duality.upperTimesCompIso
      D.c₃.p D.c₂.p hp₃ hp₂ hp₃₂) (pullQc (D.c₁.j ≫ D.c₃.j))).hom ≫
    (Functor.isoWhiskerLeft (upperTimes D.c₂.p hp₂ ⋙ upperTimes D.c₃.p hp₃) eJ).hom ≫
    Functor.whiskerLeft (upperTimes D.c₂.p hp₂)
      (Functor.whiskerRight γ (pullQc D.i ⋙ pullQc D.c₁.j)) ≫
    (Functor.isoWhiskerLeft (upperTimes D.c₂.p hp₂ ⋙ pullQc D.c₂.j)
      (Functor.isoWhiskerRight eP (pullQc D.c₁.j))).hom

end FourierMukai.Duality
