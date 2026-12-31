/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparisonPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The comparison map as a mate

For fixed `K`, the map `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)` is, as a natural transformation in `L`, the mate
of the inverse projection formula. If this inverse is the mate of the projection formula for some
`K'`, as for the dual `K'` of a perfect `K`, then the map is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.PullbackComparisonData.projectionFormulaTwoSquare`,
  `projectionFormulaInvTwoSquare`, `compareWithPullbackTensorTwoSquare`: the projection formula, its
  inverse and the comparison map as squares of functors.

## Main results

* `AlgebraicGeometry.Space.PullbackComparisonData.compareWithPullbackTensorTwoSquare_eq_mateEquiv`:
  the comparison map is a mate.
* `AlgebraicGeometry.Space.PullbackComparisonData.isIso_compareWithPullbackTensor_of_mateEquiv`: a
  criterion for the comparison map to be an isomorphism.

## References

* [Stacks Project, Tag 0E5Q](https://stacks.math.columbia.edu/tag/0E5Q)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space.PullbackComparisonData

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y}
  [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS Y.1 Y.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS Y.1 Y.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (D : PullbackComparisonData B S hS f)

/-- The map `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)`, natural in `E`, as a square of functors. -/
def projectionFormulaTwoSquare (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    TwoSquare D.pushforward (D.tensorX.obj (D.pullback.obj K)) (D.tensorY.obj K)
      D.pushforward :=
  TwoSquare.mk _ _ _ _
    { app := fun E => D.projectionFormulaMap E K
      naturality := fun _ _ φ => D.projectionFormulaMap_naturality_right φ K }

/-- The component at `E` of `projectionFormulaTwoSquare K` is the map of the projection formula. -/
@[simp]
theorem projectionFormulaTwoSquare_natTrans_app
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    (D.projectionFormulaTwoSquare K).app E = D.projectionFormulaMap E K :=
  rfl

variable [∀ (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2),
    IsIso (D.projectionFormulaMap E K)]

/-- If the maps of the projection formula are isomorphisms, then so is their natural transformation
in `E`. -/
instance isIso_projectionFormulaTwoSquare_natTrans
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso (D.projectionFormulaTwoSquare K) := by
  have : ∀ E, IsIso ((D.projectionFormulaTwoSquare K).app E) := fun E =>
    inferInstanceAs (IsIso (D.projectionFormulaMap E K))
  exact NatIso.isIso_of_isIso_app _

/-- The inverse of the projection formula, natural in `E`, as a square of functors. -/
def projectionFormulaInvTwoSquare (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    TwoSquare (D.tensorX.obj (D.pullback.obj K)) D.pushforward D.pushforward
      (D.tensorY.obj K) :=
  TwoSquare.mk _ _ _ _ (inv (D.projectionFormulaTwoSquare K))

variable {a : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
  (adja : D.pushforward ⊣ a)

/-- The map `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)`, natural in `L`, as a square of functors. -/
def compareWithPullbackTensorTwoSquare
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    TwoSquare a (D.tensorY.obj K) (D.tensorX.obj (D.pullback.obj K)) a :=
  TwoSquare.mk _ _ _ _
    { app := fun L => D.compareWithPullbackTensor adja K L
      naturality := fun _ _ g => D.compareWithPullbackTensor_naturality_right adja K g }

/-- The component at `L` of `compareWithPullbackTensorTwoSquare adja K` is the map `Lf^* K ⊗ a(L) ⟶
a(K ⊗ L)`. -/
@[simp]
theorem compareWithPullbackTensorTwoSquare_natTrans_app
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (D.compareWithPullbackTensorTwoSquare adja K).app L =
      D.compareWithPullbackTensor adja K L :=
  rfl

/-- The map `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)` is the mate of the inverse of the projection formula, for the
adjunction `Rf_* ⊣ a`. -/
theorem compareWithPullbackTensorTwoSquare_eq_mateEquiv
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    D.compareWithPullbackTensorTwoSquare adja K =
      mateEquiv adja adja (D.projectionFormulaInvTwoSquare K) := by
  ext L
  simp [compareWithPullbackTensorTwoSquare, projectionFormulaInvTwoSquare,
    compareWithPullbackTensor, Adjunction.homEquiv_unit]

/-- Let `K' ⊗ -` be left adjoint to `K ⊗ -`, and `Lf^* K' ⊗ -` to `Lf^* K ⊗ -`. If the projection
formula for `K'` is the mate of the inverse projection formula for `K`, then `Lf^* K ⊗ a(L) ⟶ a(K ⊗
L)` is an isomorphism for every `L`. -/
theorem isIso_compareWithPullbackTensor_of_mateEquiv
    {K K' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2}
    (adjX : D.tensorX.obj (D.pullback.obj K') ⊣ D.tensorX.obj (D.pullback.obj K))
    (adjY : D.tensorY.obj K' ⊣ D.tensorY.obj K)
    (hmate : mateEquiv adjX adjY (D.projectionFormulaTwoSquare K') =
      D.projectionFormulaInvTwoSquare K)
    (L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso (D.compareWithPullbackTensor adja K L) := by
  have key := iterated_mateEquiv_conjugateEquiv adjX adjY adja adja
    (D.projectionFormulaTwoSquare K')
  rw [hmate] at key
  have hconj : IsIso (conjugateEquiv (adjX.comp adja) (adja.comp adjY)
      (D.projectionFormulaTwoSquare K')) := inferInstance
  have h : IsIso (D.compareWithPullbackTensorTwoSquare adja K) := by
    rw [D.compareWithPullbackTensorTwoSquare_eq_mateEquiv adja, key]
    exact hconj
  exact NatIso.isIso_app_of_isIso (D.compareWithPullbackTensorTwoSquare adja K) L

end AlgebraicGeometry.Space.PullbackComparisonData

end
