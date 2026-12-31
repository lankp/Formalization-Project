/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/DatumPairReading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DatumChartBaseChange

/-!
# Transition isomorphisms over a fibre product on sections

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionHom_reading_of_test_comp`: for an étale
  morphism to `Yᵢ ×_X Yⱼ`, the pullback of the transition isomorphism is, on sections, the
  transition isomorphism over the composite chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The transition isomorphism of a descent datum on `T` for a morphism `w` to `Yᵢ ×_X Yⱼ` is the
pullback of the transition isomorphism along `w`. -/
theorem transitionOn_test (F : ∀ i, Modules.{u, u} B S hS (Yi i).1 (Yi i).2)
    (φ : ∀ i j, (modulePullback B S hS (pairFst B S hS Yi f i j)).obj (F i) ≅
      (modulePullback B S hS (pairSnd B S hS Yi f i j)).obj (F j))
    {T : AlgebraicSpaces B S hS} (i j : I) (w : T ⟶ pair B S hS Yi f i j) :
    ((modulePullbackCompIso B S hS w (pairFst B S hS Yi f i j)).app (F i)).symm ≪≫
        (modulePullback B S hS w).mapIso (φ i j) ≪≫
        (modulePullbackCompIso B S hS w (pairSnd B S hS Yi f i j)).app (F j) =
      transitionOn B S hS Yi f F φ i j w (w ≫ pairFst B S hS Yi f i j)
        (w ≫ pairSnd B S hS Yi f i j) rfl rfl := by
  simp [transitionOn, pullbackComparison_rfl]

/-- For an étale morphism `w : T ⟶ Yᵢ ×_X Yⱼ`, the transition isomorphism on `T` is, on a section
over a chart `U` of `T`, that of the datum over the chart of `Yᵢ ×_X Yⱼ` that `U` gives. -/
theorem transitionHom_test_apply (D : DescentDatum B S hS Yi f) {i j : I}
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (hb : IsEtale B S hS (pairSnd B S hS Yi f i j).hom)
    (hwb : IsEtale B S hS (w ≫ pairSnd B S hS Yi f i j).hom)
    (U : SmallEtale B S hS T.1)
    (m : ((modulePullback B S hS (w ≫ pairFst B S hS Yi f i j)).obj (D.F i)).val.obj (.op U)) :
    etaleSect B S hS (w ≫ pairSnd B S hS Yi f i j) hwb (D.F j) U
        ((transitionHom B S hS Yi f D i j w (w ≫ pairFst B S hS Yi f i j)
            (w ≫ pairSnd B S hS Yi f i j) rfl rfl).val.app (.op U) m) =
      etaleSect B S hS (pairSnd B S hS Yi f i j) hb (D.F j)
        ((smallEtalePostcomp B S hS w hw).obj U)
        ((D.transition i j).hom.val.app (.op ((smallEtalePostcomp B S hS w hw).obj U))
          (etaleSect B S hS w hw
            ((modulePullback B S hS (pairFst B S hS Yi f i j)).obj (D.F i)) U
            (((modulePullbackCompIso B S hS w (pairFst B S hS Yi f i j)).inv.app
              (D.F i)).val.app (.op U) m))) :=
  ((congrArg (etaleSect B S hS (w ≫ pairSnd B S hS Yi f i j) hwb (D.F j) U)
        (hom_val_app_trans₃_congr B S hS
          (transitionOn_test B S hS Yi f D.F D.transition i j w)
          ((modulePullbackCompIso B S hS w (pairFst B S hS Yi f i j)).inv.app (D.F i))
          ((modulePullback B S hS w).map (D.transition i j).hom)
          ((modulePullbackCompIso B S hS w (pairSnd B S hS Yi f i j)).hom.app (D.F j))
          (transitionHom B S hS Yi f D i j w (w ≫ pairFst B S hS Yi f i j)
            (w ≫ pairSnd B S hS Yi f i j) rfl rfl)
          rfl rfl rfl rfl U m)).trans
      ((etaleRestrictionComp B S hS w (pairSnd B S hS Yi f i j) hw hb hwb).comp_app (D.F j) U
        (((modulePullback B S hS w).map (D.transition i j).hom).val.app (.op U)
          (((modulePullbackCompIso B S hS w (pairFst B S hS Yi f i j)).inv.app
            (D.F i)).val.app (.op U) m)))).trans
    (congrArg (etaleSect B S hS (pairSnd B S hS Yi f i j) hb (D.F j)
        ((smallEtalePostcomp B S hS w hw).obj U))
      (etaleSect_map B S hS w hw (D.transition i j).hom U
        (((modulePullbackCompIso B S hS w (pairFst B S hS Yi f i j)).inv.app
          (D.F i)).val.app (.op U) m)))

/-- For an étale morphism `w` to `Yᵢ ×_X Yⱼ` and a chart `U` of its source, the transition
isomorphism of a descent datum on sections over `U` is that over the chart of `Yᵢ ×_X Yⱼ` given by
`U`. -/
theorem transitionHom_reading_of_test_comp (D : DescentDatum B S hS Yi f) {i j : I}
    (ha : IsEtale B S hS (pairFst B S hS Yi f i j).hom)
    (hb : IsEtale B S hS (pairSnd B S hS Yi f i j).hom)
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (hwa : IsEtale B S hS (w ≫ pairFst B S hS Yi f i j).hom)
    (hwb : IsEtale B S hS (w ≫ pairSnd B S hS Yi f i j).hom)
    (U : SmallEtale B S hS T.1)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS
      (w ≫ pairFst B S hS Yi f i j) hwa).obj U))) :
    etaleSect B S hS (w ≫ pairSnd B S hS Yi f i j) hwb (D.F j) U
        ((transitionHom B S hS Yi f D i j w (w ≫ pairFst B S hS Yi f i j)
            (w ≫ pairSnd B S hS Yi f i j) rfl rfl).val.app (.op U)
          (etaleSectInv B S hS (w ≫ pairFst B S hS Yi f i j) hwa (D.F i) U s)) =
      etaleSect B S hS (pairSnd B S hS Yi f i j) hb (D.F j)
        ((smallEtalePostcomp B S hS w hw).obj U)
        ((D.transition i j).hom.val.app (.op ((smallEtalePostcomp B S hS w hw).obj U))
          (etaleSectInv B S hS (pairFst B S hS Yi f i j) ha (D.F i)
            ((smallEtalePostcomp B S hS w hw).obj U) s)) :=
  (transitionHom_test_apply B S hS Yi f D w hw hb hwb U
        (etaleSectInv B S hS (w ≫ pairFst B S hS Yi f i j) hwa (D.F i) U s)).trans
    (congrArg (fun z ↦ etaleSect B S hS (pairSnd B S hS Yi f i j) hb (D.F j)
          ((smallEtalePostcomp B S hS w hw).obj U)
        ((D.transition i j).hom.val.app (.op ((smallEtalePostcomp B S hS w hw).obj U)) z))
      (etaleSect_compIso_inv_etaleSectInv B S hS w hw (pairFst B S hS Yi f i j) ha hwa
        (D.F i) U s))

/-- A section of `D.F i` over the chart of `Y i` induced by `vi`, read as a section over the chart
of `Y i` induced by the first projection out of the chart of `Y i ×_X Y j` induced by `U`. -/
def testChartSectFst (D : DescentDatum B S hS Yi f) {i j : I}
    (ha : IsEtale B S hS (pairFst B S hS Yi f i j).hom)
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (vi : T ⟶ Yi i) (hvi : IsEtale B S hS vi.hom)
    (hi : w ≫ pairFst B S hS Yi f i j = vi) (U : SmallEtale B S hS T.1)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS vi hvi).obj U))) :
    (D.F i).val.obj (.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j) ha).obj
      ((smallEtalePostcomp B S hS w hw).obj U))) := by
  subst hi
  exact s

/-- The map `testChartSectFst` is the identity for the projection of `w` itself. -/
theorem testChartSectFst_rfl (D : DescentDatum B S hS Yi f) {i j : I}
    (ha : IsEtale B S hS (pairFst B S hS Yi f i j).hom)
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (hwa : IsEtale B S hS (w ≫ pairFst B S hS Yi f i j).hom) (U : SmallEtale B S hS T.1)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS
      (w ≫ pairFst B S hS Yi f i j) hwa).obj U))) :
    testChartSectFst B S hS Yi f D ha w hw (w ≫ pairFst B S hS Yi f i j) hwa rfl U s = s := rfl

/-- A section of `D.F j` over the chart of `Y j` induced by the second projection out of the chart
of `Y i ×_X Y j` induced by `U`, read as a section over the chart of `Y j` induced by `vj`. -/
def testChartSectSnd (D : DescentDatum B S hS Yi f) {i j : I}
    (hb : IsEtale B S hS (pairSnd B S hS Yi f i j).hom)
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (vj : T ⟶ Yi j) (hvj : IsEtale B S hS vj.hom)
    (hj : w ≫ pairSnd B S hS Yi f i j = vj) (U : SmallEtale B S hS T.1)
    (t : (D.F j).val.obj (.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j) hb).obj
      ((smallEtalePostcomp B S hS w hw).obj U)))) :
    (D.F j).val.obj (.op ((smallEtalePostcomp B S hS vj hvj).obj U)) := by
  subst hj
  exact t

/-- The map `testChartSectSnd` is the identity for the projection of `w` itself. -/
theorem testChartSectSnd_rfl (D : DescentDatum B S hS Yi f) {i j : I}
    (hb : IsEtale B S hS (pairSnd B S hS Yi f i j).hom)
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (hwb : IsEtale B S hS (w ≫ pairSnd B S hS Yi f i j).hom) (U : SmallEtale B S hS T.1)
    (t : (D.F j).val.obj (.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j) hb).obj
      ((smallEtalePostcomp B S hS w hw).obj U)))) :
    testChartSectSnd B S hS Yi f D hb w hw (w ≫ pairSnd B S hS Yi f i j) hwb rfl U t = t := rfl

/-- For a chart `U` of a test space `T` carrying a morphism `w` to `Y i ×_X Y j` and two étale
morphisms `vi`, `vj` to the members factoring through it, the reading of the transition over `U` is
the reading of `D.transition i j` over the chart of `Y i ×_X Y j` that `U` induces. -/
theorem transitionHom_reading_of_test {i j : I} (D : DescentDatum B S hS Yi f)
    (ha : IsEtale B S hS (pairFst B S hS Yi f i j).hom)
    (hb : IsEtale B S hS (pairSnd B S hS Yi f i j).hom)
    {T : AlgebraicSpaces B S hS} (w : T ⟶ pair B S hS Yi f i j) (hw : IsEtale B S hS w.hom)
    (vi : T ⟶ Yi i) (vj : T ⟶ Yi j) (hvi : IsEtale B S hS vi.hom)
    (hvj : IsEtale B S hS vj.hom)
    (hi : w ≫ pairFst B S hS Yi f i j = vi) (hj : w ≫ pairSnd B S hS Yi f i j = vj)
    (U : SmallEtale B S hS T.1)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS vi hvi).obj U))) :
    etaleSect B S hS vj hvj (D.F j) U
        ((transitionHom B S hS Yi f D i j w vi vj hi hj).val.app (.op U)
          (etaleSectInv B S hS vi hvi (D.F i) U s)) =
      testChartSectSnd B S hS Yi f D hb w hw vj hvj hj U
        (etaleSect B S hS (pairSnd B S hS Yi f i j) hb (D.F j)
          ((smallEtalePostcomp B S hS w hw).obj U)
          ((D.transition i j).hom.val.app (.op ((smallEtalePostcomp B S hS w hw).obj U))
            (etaleSectInv B S hS (pairFst B S hS Yi f i j) ha (D.F i)
              ((smallEtalePostcomp B S hS w hw).obj U)
              (testChartSectFst B S hS Yi f D ha w hw vi hvi hi U s)))) := by
  subst hj hi
  exact transitionHom_reading_of_test_comp B S hS Yi f D ha hb w hw hvi hvj U s

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
