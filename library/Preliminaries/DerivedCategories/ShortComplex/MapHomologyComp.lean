/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/MapHomologyComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The homology of the image of a short complex under a composite functor

For functors `F : C ⥤ D` and `G : D ⥤ E` that preserve the left homology of `S`, and of `S.map F`,
the isomorphism `S.mapHomologyIso (F ⋙ G)` is composed of those for `F` and for `G`.

## Main results

* `CategoryTheory.Functor.preservesHomology_comp`: a composite of functors that preserve homology
  preserves homology.
* `CategoryTheory.ShortComplex.mapHomologyIso_comp_hom`,
  `CategoryTheory.ShortComplex.mapHomologyIso_comp_inv`: the composition law, for the isomorphism
  and for its inverse.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

namespace Functor

/-- The image of `parallelPair f 0` under `F` is `parallelPair (F.map f) 0`. -/
private def parallelPairCompIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {X Y : C} (f : X ⟶ Y) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] : parallelPair f 0 ⋙ F ≅ parallelPair (F.map f) 0 :=
  parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)

/-- A composite of two functors that preserve homology preserves homology. -/
lemma preservesHomology_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E] (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology where
  preservesKernels {X Y} f := by
    have : PreservesLimit (parallelPair f 0) F := PreservesHomology.preservesKernel F f
    have : PreservesLimit (parallelPair (F.map f) 0) G := PreservesHomology.preservesKernel G _
    have : PreservesLimit (parallelPair f 0 ⋙ F) G :=
      preservesLimit_of_iso_diagram G (parallelPairCompIso f F).symm
    exact comp_preservesLimit F G
  preservesCokernels {X Y} f := by
    have : PreservesColimit (parallelPair f 0) F := PreservesHomology.preservesCokernel F f
    have : PreservesColimit (parallelPair (F.map f) 0) G :=
      PreservesHomology.preservesCokernel G _
    have : PreservesColimit (parallelPair f 0 ⋙ F) G :=
      preservesColimit_of_iso_diagram G (parallelPairCompIso f F).symm
    exact comp_preservesColimit F G

end Functor

namespace ShortComplex

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]
  (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [S.HasHomology] [(S.map F).HasHomology] [(S.map (F ⋙ G)).HasHomology]
  [((S.map F).map G).HasHomology]
  [F.PreservesLeftHomologyOf S] [G.PreservesLeftHomologyOf (S.map F)]
  [(F ⋙ G).PreservesLeftHomologyOf S]

omit [(S.map F).HasHomology] in
/-- The two left homology data of `S.map (F ⋙ G)` obtained from `S.homologyData.left`, by `F ⋙ G`
and by `F` and then `G`, give the same isomorphism with its homology. -/
private theorem homologyIso_map_comp_hom :
    (S.homologyData.left.map (F ⋙ G)).homologyIso.hom =
      ((S.homologyData.left.map F).map G).homologyIso.hom := by
  let d : LeftHomologyMapData (𝟙 (S.map (F ⋙ G)))
      (S.homologyData.left.map (F ⋙ G)) ((S.homologyData.left.map F).map G) :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := (id_comp _).trans (comp_id _).symm
      commf' := by
        rw [LeftHomologyData.map_f', LeftHomologyData.map_f', LeftHomologyData.map_f']
        exact (comp_id _).trans (id_comp _).symm
      commπ := (comp_id _).trans (id_comp _).symm }
  have h := d.homologyMap_comm
  rw [homologyMap_id, id_comp] at h
  exact ((comp_id _).symm.trans h.symm)

/-- The inverse of `S.mapHomologyIso (F ⋙ G)` is the image under `G` of the inverse of
`S.mapHomologyIso F`, followed by the inverse of `(S.map F).mapHomologyIso G`. -/
theorem mapHomologyIso_comp_inv :
    (S.mapHomologyIso (F ⋙ G)).inv =
      G.map (S.mapHomologyIso F).inv ≫ ((S.map F).mapHomologyIso G).inv := by
  have h : ((S.map F).mapHomologyIso G).inv = G.map (S.homologyData.left.map F).homologyIso.hom ≫
      ((S.homologyData.left.map F).map G).homologyIso.inv :=
    congrArg Iso.inv ((S.homologyData.left.map F).mapHomologyIso_eq G)
  exact ((Iso.inv_eq_inv _ _).2 (homologyIso_map_comp_hom S F G)).trans
    ((congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_map_assoc _ G _)).symm

/-- The isomorphism `S.mapHomologyIso (F ⋙ G)` is `(S.map F).mapHomologyIso G` followed by the image
under `G` of `S.mapHomologyIso F`. -/
theorem mapHomologyIso_comp_hom :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  rw [← Iso.inv_comp_eq, ← Iso.eq_comp_inv, mapHomologyIso_comp_inv S F G,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, id_comp]

end ShortComplex

end CategoryTheory

end
