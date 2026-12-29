/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/MapHomologyPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# `mapHomologyIso` is compatible with `homologyπ`

Let `S : ShortComplex C` and let `F : C ⥤ D` be a functor preserving zero morphisms and the
left homology of `S`.  Mathlib provides the two comparison isomorphisms
`CategoryTheory.ShortComplex.mapCyclesIso` and `CategoryTheory.ShortComplex.mapHomologyIso`,
and records that `mapCyclesIso` is compatible with `iCycles`
(`CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles`) and that `mapHomologyIso` is natural
(`CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality`), but nothing relating the two
isomorphisms to the projection `CategoryTheory.ShortComplex.homologyπ`.  This file supplies that
missing square.

## Main results

* `CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom`: the square
  `(S.map F).homologyπ ≫ (S.mapHomologyIso F).hom = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ`.

## Implementation notes

`S.mapCyclesIso F` is `(S.leftHomologyData.map F).cyclesIso` by definition and `S.mapHomologyIso F`
is `(S.homologyData.left.map F).homologyIso` by definition, so the two are expressed through
*different* left homology data of `S`.  Reading both through `S.leftHomologyData` — via
`CategoryTheory.ShortComplex.LeftHomologyData.mapHomologyIso_eq` and the simp lemma
`CategoryTheory.ShortComplex.LeftHomologyData.homologyIso_leftHomologyData` — makes the cycles
halves agree syntactically, and what is left is `S.leftHomologyData.π ≫ S.leftHomologyIso.hom`
against `S.homologyπ`, which is a definitional unfolding of
`CategoryTheory.ShortComplex.homologyπ` and `CategoryTheory.ShortComplex.leftHomologyπ`.

This is Mathlib-level infrastructure about Mathlib-only notions and belongs upstream, next to
`CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles` in
`Mathlib/Algebra/Homology/ShortComplex/PreservesHomology.lean`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

namespace ShortComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The comparison isomorphism `S.mapHomologyIso F : (S.map F).homology ≅ F.obj S.homology` is
compatible with the projection `homologyπ` from cycles to homology and with the comparison
isomorphism `S.mapCyclesIso F : (S.map F).cycles ≅ F.obj S.cycles`. -/
@[reassoc]
lemma homologyπ_comp_mapHomologyIso_hom [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  have hiso : S.leftHomologyData.homologyIso.inv = S.leftHomologyIso.hom :=
    congrArg Iso.inv (LeftHomologyData.homologyIso_leftHomologyData S)
  have e : (S.mapHomologyIso F).hom =
      (S.leftHomologyData.map F).homologyIso.hom ≫ F.map S.leftHomologyIso.hom :=
    (congrArg Iso.hom (S.leftHomologyData.mapHomologyIso_eq F)).trans
      (congrArg (fun g => (S.leftHomologyData.map F).homologyIso.hom ≫ F.map g) hiso)
  calc (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
      = (S.map F).homologyπ ≫
          (S.leftHomologyData.map F).homologyIso.hom ≫ F.map S.leftHomologyIso.hom :=
        congrArg (fun g => (S.map F).homologyπ ≫ g) e
    _ = ((S.map F).homologyπ ≫ (S.leftHomologyData.map F).homologyIso.hom) ≫
          F.map S.leftHomologyIso.hom := (assoc _ _ _).symm
    _ = ((S.leftHomologyData.map F).cyclesIso.hom ≫ (S.leftHomologyData.map F).π) ≫
          F.map S.leftHomologyIso.hom :=
        congrArg (fun g => g ≫ F.map S.leftHomologyIso.hom)
          (LeftHomologyData.homologyπ_comp_homologyIso_hom (S.map F)
            (S.leftHomologyData.map F))
    _ = (S.leftHomologyData.map F).cyclesIso.hom ≫
          (S.leftHomologyData.map F).π ≫ F.map S.leftHomologyIso.hom := assoc _ _ _
    _ = (S.leftHomologyData.map F).cyclesIso.hom ≫
          F.map S.leftHomologyπ ≫ F.map S.leftHomologyIso.hom :=
        congrArg
          (fun g => (S.leftHomologyData.map F).cyclesIso.hom ≫
            g ≫ F.map S.leftHomologyIso.hom)
          (LeftHomologyData.map_π S.leftHomologyData F)
    _ = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ :=
        congrArg (fun g => (S.leftHomologyData.map F).cyclesIso.hom ≫ g)
          (F.map_comp S.leftHomologyπ S.leftHomologyIso.hom).symm

end ShortComplex

end CategoryTheory

end
