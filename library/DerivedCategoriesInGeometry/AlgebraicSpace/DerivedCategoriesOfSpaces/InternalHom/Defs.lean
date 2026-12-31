/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceCriterion
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# The definitions of the internal Homs

The derived sheaf Hom on the derived category of an algebraic space, the internal Hom of `D_qc`
formed with a right adjoint of the inclusion of `D_qc`, and the canonical maps of the two for a
derived pullback and a derived direct image.  This file holds definitions only; their API
is in
`AlgebraicSpace/DerivedCategoriesOfSpaces/InternalHom/Basic.lean`, which imports it.

## Main definitions

* `DCAG.AlgebraicSpace.sheafHom`, `DCAG.AlgebraicSpace.sheafHomObj`: `R𝓗om` on
  `D(X)`.
* `DCAG.AlgebraicSpace.tensorQcRight`, `DCAG.AlgebraicSpace.tensorQc`,
  `DCAG.AlgebraicSpace.qcHom`: the functors `- ⊗^L E` and `E ⊗^L -` on `D_qc(X)`, and the
  internal Hom of `D_qc(X)`.
* `DCAG.AlgebraicSpace.tensorBraiding`, `DCAG.AlgebraicSpace.braidQc`: the symmetry
  of `⊗^L` on `D(X)` and on `D_qc(X)`.
* `DCAG.AlgebraicSpace.tensorSheafHomAdj`: the adjunction `- ⊗^L P ⊣ R𝓗om(P, -)`.
* `DCAG.AlgebraicSpace.sheafHomPullbackMap`, `DCAG.AlgebraicSpace.qcHomPullbackMap`:
  the map from the pullback of an internal Hom to the internal Hom of the pullbacks, on `D` and on
  `D_qc`.
* `DCAG.AlgebraicSpace.pushforwardQcHomTrace`: the map
  `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`R𝓗om(-, -)` on `D(X)`** (GL26 `sec:prelim_stacks_internal_homs`, blackboard `ℝ𝓗om`):
AxiomMath's `smallEtaleDerivedSheafHom`, contravariant in the first variable.  An abbreviation: it
is the notation of the statements for AxiomMath's functor. -/
abbrev sheafHom (X : AlgebraicSpaces B S hS) : (D B S hS X)ᵒᵖ ⥤ D B S hS X ⥤ D B S hS X :=
  smallEtaleDerivedSheafHom B S hS X

/-- `R𝓗om(E, G)`.  An abbreviation, so that morphisms induced by isomorphisms of `E` or of `G` are
isomorphisms. -/
abbrev sheafHomObj {X : AlgebraicSpaces B S hS} (E G : D B S hS X) : D B S hS X :=
  ((sheafHom X).obj (op E)).obj G

/-- **`- ⊗^L E` on `D_qc(X)`**, for `E ∈ D_qc(X)`; the derived tensor product preserves
quasi-coherent cohomology (`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`, [Stacks,
Tag 08F5]).  It is the left adjoint in the adjunction `(- ⊗^L E) ⊣ 𝐑𝓗om(E, -)` of [GL26, §2.2];
`tensorQc` is the functor `E ⊗^L -`. -/
def tensorQcRight {X : AlgebraicSpaces B S hS}
    (E : (Dqc X).FullSubcategory) : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).lift ((Dqc X).ι ⋙ (tensor X).flip.obj E.obj) fun F ↦
    AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X F.obj E.obj F.property
      E.property

/-- The derived tensor product `E ⊗^L - : D_qc(X) ⥤ D_qc(X)` with `E ∈ D_qc(X)`, which preserves
`D_qc` by AxiomMath's `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`
(Stacks 08F5). -/
def tensorQc {X : AlgebraicSpaces B S hS} (E : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).lift ((Dqc X).ι ⋙ (tensor X).obj E.obj) fun F ↦
    qcohDerived_smallEtaleDerivedTensor X E.obj F.obj E.property F.property

attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel in
/-- **The symmetry of `⊗^L`** on `D(X)`: `K ⊗^L - ≅ - ⊗^L K`, naturally in both variables.  The
commutativity constraint of the symmetric monoidal derived category of Stacks 0FPT
(`DerivedMonoidalGeneral.derivedSymmetric`), transported to `⊗^L` along AxiomMath's comparison
`DerivedTensorProduct.monoidalTensorIso`. -/
def tensorBraiding (X : AlgebraicSpaces B S hS) : tensor X ≅ (tensor X).flip :=
  letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal
    (smallEtaleRingedSite B S hS X.1 X.2).O
  letI := DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric
    (smallEtaleRingedSite B S hS X.1 X.2).O
  (smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.symm ≪≫
    BraidedCategory.curriedBraidingNatIso _ ≪≫
    (flipFunctor _ _ _).mapIso (smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso

/-- **`- ⊗^L P ⊣ R𝓗om(P, -)` on `D(X)`** (Stacks 08J8): AxiomMath's
`smallEtaleDerivedTensorSheafHomAdjunction`. -/
def tensorSheafHomAdj {X : AlgebraicSpaces B S hS} (P : D B S hS X) :
    (tensor X).flip.obj P ⊣ (sheafHom X).obj (op P) :=
  smallEtaleDerivedTensorSheafHomAdjunction B S hS X P

section TensorRight

variable {X : AlgebraicSpaces B S hS}

/-- The symmetry `M ⊗^L - ≅ - ⊗^L M` on `D_qc(X)` (`tensorBraiding`). -/
def braidQc (M : (Dqc X).FullSubcategory) : tensorQc M ≅ tensorQcRight M :=
  NatIso.ofComponents (fun P ↦ ObjectProperty.isoMk _ (((tensorBraiding X).app M.obj).app P.obj))
    (fun p ↦ ObjectProperty.hom_ext _ (((tensorBraiding X).app M.obj).hom.naturality p.hom))


end TensorRight

/-- **The internal Hom of `D_qc(X)`** (GL26 `sec:prelim_stacks_internal_homs`, bold `𝐑𝓗om`), in
the form of GL26 Lemma 2.11: `𝐑𝓗om(E, -) = Q ∘ R𝓗om(i E, i -)`, for a coherator `adj : i ⊣ Q`. -/
def qcHom {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (_adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).ι ⋙ (sheafHom X).obj (op E.obj) ⋙ Q

section Pullback

variable {X Y : AlgebraicSpaces B S hS}

/-- **The canonical map `ρ_f` of derived internal Homs under pullback**, `Lf^*R𝓗om(E, G) ⟶
R𝓗om(Lf^*E, Lf^*G)` on `D(Y)`, for `f : Y ⟶ X`: AxiomMath's `smallEtaleDerivedPullbackSheafHomMap`
([Stacks, Tag 08JF]).  An abbreviation, so that AxiomMath's criteria for this map to be an
isomorphism apply. -/
abbrev sheafHomPullbackMap (f : Y ⟶ X) (E G : D B S hS X) :
    (pull f).obj (sheafHomObj E G) ⟶ sheafHomObj ((pull f).obj E) ((pull f).obj G) :=
  smallEtaleDerivedPullbackSheafHomMap f E G

/-- **The canonical map of internal Homs of `D_qc` under pullback**, `Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E,
Lf^*G)` in `D_qc(Y)`, for coherators `adjX`, `adjY`: adjoint under `i_Y ⊣ Q_Y` to the pullback of
the counit `i_X Q_X R𝓗om(E, G) ⟶ R𝓗om(E, G)` followed by `ρ_f` (`sheafHomPullbackMap`).  It is the
morphism of [GL26, Lemma 2.16]. -/
def qcHomPullbackMap (f : Y ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E G : (Dqc X).FullSubcategory) :
    (pullQc f).obj ((qcHom adjX E).obj G) ⟶
      (qcHom adjY ((pullQc f).obj E)).obj ((pullQc f).obj G) :=
  adjY.homEquiv _ _
    ((pull f).map (adjX.counit.app (sheafHomObj E.obj G.obj)) ≫ sheafHomPullbackMap f E.obj G.obj)

end Pullback

section PushforwardTrace

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
  (hYqs : IsQuasiSeparatedSpace Y)
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
  (adjX : (Dqc X).ι ⊣ QX) (adjY : (Dqc Y).ι ⊣ QY)

/-- **The trace map of the internal Hom of `D_qc`** ([GL26, Remark 2.12], the second map of the
display): for `f : X ⟶ Y` with `X` quasi-compact quasi-separated and `Y` quasi-separated,
right adjoints `Q_X`, `Q_Y` of the inclusions `D_qc ⟶ D(𝒪)`, `L ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the
map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` in `D_qc(Y)`, where `𝐑𝓗om = Q ∘ R𝓗om` is the
internal Hom of `D_qc` in the form of Lemma 2.11 (`qcHom`) and `f^×` is the right adjoint of
`Rf_*` on `D_qc` (AxiomMath's `quasicoherentDerivedRightAdjoint`).  As in GL26 it is obtained from
the first map of the display, `Rf_* R𝓗om(L, f^× K) ⟶ R𝓗om(Rf_* L, K)` (AxiomMath's
`smallEtalePushforwardTrace`, Stacks 0E57), by applying `Q_Y` and identifying
`Q_Y Rf_* R𝓗om(L, f^× K)` with `Rf_* Q_X R𝓗om(L, f^× K)` (AxiomMath's
`coheratorPushforwardSheafHomIso`, Stacks 0GG4). -/
def pushforwardQcHomTrace (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    (quasicoherentDerivedPushforward B S hS f
        (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
        (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs
          f.hom)).obj
        ((qcHom adjX L).obj ((quasicoherentDerivedRightAdjoint f hXqc hXqs
          hYqs).obj K)) ⟶
      (qcHom adjY ((quasicoherentDerivedPushforward B S hS f
        (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
        (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs
          f.hom)).obj L)).obj K :=
  (coheratorPushforwardSheafHomIso f hXqc hXqs hYqs adjX adjY L K).inv ≫
    QY.map (smallEtalePushforwardTrace f hXqc hXqs hYqs L K)

end PushforwardTrace

end DCAG.AlgebraicSpace
