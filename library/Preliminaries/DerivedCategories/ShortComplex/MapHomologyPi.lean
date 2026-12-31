/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/MapHomologyPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The projection to homology and functors

For a functor `F` that preserves the left homology of a short complex `S`, the isomorphisms
`S.mapCyclesIso F` and `S.mapHomologyIso F` are compatible with the projection from cycles to
homology.

## Main results

* `CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom`: the statement above.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

namespace ShortComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The isomorphisms `S.mapCyclesIso F : (S.map F).cycles ≅ F.obj S.cycles` and
`S.mapHomologyIso F : (S.map F).homology ≅ F.obj S.homology` commute with the projections
`homologyπ`. -/
@[reassoc]
lemma homologyπ_comp_mapHomologyIso_hom [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  have h : (S.mapHomologyIso F).hom =
      (S.leftHomologyData.map F).homologyIso.hom ≫ F.map S.leftHomologyIso.hom := by
    rw [S.leftHomologyData.mapHomologyIso_eq F, LeftHomologyData.homologyIso_leftHomologyData]
    exact Iso.trans_hom _ _
  calc (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
      = ((S.map F).homologyπ ≫ (S.leftHomologyData.map F).homologyIso.hom) ≫
          F.map S.leftHomologyIso.hom := (congrArg (_ ≫ ·) h).trans (assoc _ _ _).symm
    _ = ((S.leftHomologyData.map F).cyclesIso.hom ≫ F.map S.leftHomologyπ) ≫
          F.map S.leftHomologyIso.hom :=
        congrArg (· ≫ _) (LeftHomologyData.homologyπ_comp_homologyIso_hom _ _)
    _ = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ :=
        (assoc _ _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _).symm)

end ShortComplex

end CategoryTheory

end
