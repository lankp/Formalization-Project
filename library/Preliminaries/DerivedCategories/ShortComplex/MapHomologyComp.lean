/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/MapHomologyComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# `mapHomologyIso` for a composite of two functors

Let `S : ShortComplex C` and let `F : C ⥤ D` and `G : D ⥤ E` be functors preserving zero
morphisms, with `F` preserving the left homology of `S` and `G` the left homology of `S.map F`.
Mathlib provides the comparison isomorphism
`CategoryTheory.ShortComplex.mapHomologyIso : (S.map F).homology ≅ F.obj S.homology` and records
that it is natural in `S` (`CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality`), but
nothing relating the comparison for a composite `F ⋙ G` to the comparisons for `F` and for `G`.
This file supplies that composition law.

## Main results

* `CategoryTheory.Functor.preservesHomology_comp`: a composite of two functors which preserve
  homology preserves homology, which is what makes the hypotheses below available at a use site.
* `CategoryTheory.ShortComplex.mapHomologyIso_comp_inv`:
  `(S.mapHomologyIso (F ⋙ G)).inv = G.map (S.mapHomologyIso F).inv ≫
  ((S.map F).mapHomologyIso G).inv`.
* `CategoryTheory.ShortComplex.mapHomologyIso_comp_hom`: the same identity read on `hom`.

  > `P(H(a)) ≫ P(H(b)) ≫ P((S.mapHomologyIso R).hom) ≫ (S.mapHomologyIso (R ⋙ P)).inv ≫
  > H(P(b')) = (S'.mapHomologyIso P).inv ≫ H(P(a))`.

  Only the pointwise hypotheses are asked — `R` on `S`, `R ⋙ P` on `S`, `P` on `S.map R` and
  `P` on `S'` — and in particular no exactness of `P`.

  > `τ.app S.homology ≫ (S.mapHomologyIso Q).inv =
  > (S.mapHomologyIso P).inv ≫ homologyMap (S.mapNatTrans τ)`.

  Mathlib packages naturality only in the short complex; this is the functor-variable companion
  of `CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality`, and it is the hinge of a square
  comparing two readings of homology across a change of the functor.

## Implementation notes

`S.mapHomologyIso F` is by definition `(S.homologyData.left.map F).homologyIso`, so the
composition law is an identity between the homology isomorphisms attached to the two left
homology data `S.homologyData.left.map (F ⋙ G)` and `(S.homologyData.left.map F).map G` of the
short complex `S.map (F ⋙ G)`.  These two data have the same underlying objects and maps but
are built from different limit and colimit data, so they are not equal; what identifies their
homology isomorphisms is the `CategoryTheory.ShortComplex.LeftHomologyMapData` for the identity
of `S.map (F ⋙ G)` whose two components are identities, through
`CategoryTheory.ShortComplex.LeftHomologyMapData.homologyMap_comm`.

This is Mathlib-level infrastructure about Mathlib-only notions and belongs upstream, next to
`CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality` in
`Mathlib/Algebra/Homology/ShortComplex/PreservesHomology.lean`.

`mapHomologyIso_inv_natTrans` is read off Mathlib's
`CategoryTheory.ShortComplex.LeftHomologyMapData.natTransApp`, the left homology map data for
`S.mapNatTrans τ` obtained by evaluating `τ`, whose `φH` is `τ` at the homology.  Mathlib's own
`CategoryTheory.ShortComplex.homologyMap_mapNatTrans` is that datum's `homologyMap_eq` and is
stated in a section carrying the hypotheses that `P` and `Q` preserve the **right** homology of
`S` as well as the left; only the left ones are used, and only the left ones are available where
the second functor is sections over an affine open, so the identity is taken from
`natTransApp` directly here.  The companion statement under exactness of both functors is
`CategoryTheory.ShortComplex.mapHomologyIso_hom_natTrans`
(`StacksFrontier/CategoryTheory/Sites/Hypercovering/SpectralSequenceSecondPage.lean`), read on
`hom`.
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

/-- A composite of two functors which preserve homology preserves homology: the first functor
carries the kernel and the cokernel of a parallel pair to the kernel and the cokernel of the
image parallel pair, which the second functor then preserves.

This is the hypothesis `[(G ⋙ G').PreservesHomology]` that the composition laws below and in
`StacksFrontier/Topology/Sheaves/Cohomology/DerivedFunctors/CompositeComparisonTransitivity.lean`
have to assume; Mathlib provides no instance for it, because `PreservesFiniteLimits` and
`PreservesFiniteColimits` are not closed under composition by instance search
(`CategoryTheory.Limits.comp_preservesFiniteLimits` is a lemma). -/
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
/-- The homology isomorphism of the left homology data `S.homologyData.left.map (F ⋙ G)` of
`S.map (F ⋙ G)` agrees with that of `(S.homologyData.left.map F).map G`: the two data differ
only in their limit and colimit data, and the identity of `S.map (F ⋙ G)` is a left homology
map between them whose components are identities. -/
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
  have hcomm := d.homologyMap_comm
  rw [homologyMap_id, id_comp] at hcomm
  exact (comp_id _).symm.trans hcomm.symm

/-- **The composition law for `ShortComplex.mapHomologyIso`.**  The comparison between the
homology of `S.map (F ⋙ G)` and the image of the homology of `S` under `F ⋙ G` is the
comparison for `F`, pushed forward by `G`, followed by the comparison for `G` at `S.map F`. -/
theorem mapHomologyIso_comp_inv :
    (S.mapHomologyIso (F ⋙ G)).inv =
      G.map (S.mapHomologyIso F).inv ≫ ((S.map F).mapHomologyIso G).inv := by
  have hgoal : (S.mapHomologyIso (F ⋙ G)).inv =
      ((S.homologyData.left.map F).map G).homologyIso.inv :=
    (Iso.inv_eq_inv _ _).2 (homologyIso_map_comp_hom S F G)
  have hinv : ((S.map F).mapHomologyIso G).inv =
      G.map (S.homologyData.left.map F).homologyIso.hom ≫
        ((S.homologyData.left.map F).map G).homologyIso.inv :=
    congrArg Iso.inv ((S.homologyData.left.map F).mapHomologyIso_eq G)
  have hid : G.map (S.mapHomologyIso F).inv ≫
      G.map (S.homologyData.left.map F).homologyIso.hom =
      𝟙 (G.obj (S.homologyData.left.map F).H) :=
    (G.map_comp _ _).symm.trans
      ((congrArg G.map (S.homologyData.left.map F).homologyIso.inv_hom_id).trans (G.map_id _))
  refine hgoal.trans (Eq.trans ?_
    (congrArg (fun m => G.map (S.mapHomologyIso F).inv ≫ m) hinv).symm)
  exact ((congrArg (fun m => m ≫ ((S.homologyData.left.map F).map G).homologyIso.inv)
      hid).trans (id_comp _)).symm.trans (assoc _ _ _)

/-- **The composition law for `ShortComplex.mapHomologyIso`, read on `hom`.** -/
theorem mapHomologyIso_comp_hom :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  rw [← Iso.inv_comp_eq, ← Iso.eq_comp_inv, mapHomologyIso_comp_inv S F G,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, id_comp]

end ShortComplex

end CategoryTheory

end
