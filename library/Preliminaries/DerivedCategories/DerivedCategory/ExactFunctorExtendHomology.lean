/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorExtendHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Localization
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend

/-!
# An exact functor and the homology of the extension of a complex by zero

Let `G : B ⥤ D` be an exact functor of abelian categories, `M` a complex in `B` of shape `c`, and
`e : c.Embedding c'` an embedding of complex shapes.

## Main definitions

* `DCAG.DerivedIndexing.mapExactCyclesIso`, `DCAG.DerivedIndexing.mapExactHomologyIso`: the
  isomorphisms `Zʲ(G(M)) ≅ G(Zʲ(M))` and `Hʲ(G(M)) ≅ G(Hʲ(M))`.

## Main results

* `DCAG.DerivedIndexing.cyclesMap_mapExtendIso_hom_comp`,
  `DCAG.DerivedIndexing.homologyMap_mapExtendIso_hom_comp`: they agree for `M` and for the extension
  of `M` by zero to a complex of shape `c'`.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex

namespace DCAG.DerivedIndexing

universe v v' u u'

variable {B : Type u} {D : Type u'} [Category.{v} B] [Category.{v'} D] [Abelian B] [Abelian D]

/-- The isomorphisms of `CategoryTheory.ShortComplex.mapCyclesIso` and
`CategoryTheory.ShortComplex.mapHomologyIso` commute with the projections from the cycles to the
homology. -/
lemma homologyπ_mapHomologyIso_hom (S : ShortComplex B) (G : B ⥤ D) [G.Additive]
    [G.PreservesLeftHomologyOf S] :
    (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom =
      (S.mapCyclesIso G).hom ≫ G.map S.homologyπ := by
  have h := S.homologyData.left
  have h₁ : (S.map G).homologyπ ≫ (h.map G).homologyIso.hom = (h.map G).cyclesIso.hom ≫ G.map h.π :=
    (h.map G).homologyπ_comp_homologyIso_hom
  have h₂ : G.map h.π ≫ G.map h.homologyIso.inv = G.map h.cyclesIso.inv ≫ G.map S.homologyπ := by
    rw [← G.map_comp, h.π_comp_homologyIso_inv, G.map_comp]
  rw [h.mapHomologyIso_eq G, h.mapCyclesIso_eq G]
  exact (CommSq.horiz_comp ⟨h₁.symm⟩ ⟨h₂.symm⟩).w.symm

section Extend

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (G : B ⥤ D) [G.Additive] [G.PreservesHomology] (e : c.Embedding c')
  (M : HomologicalComplex B c) {j : ι} {j' : ι'}

/-- The isomorphism `Zⁱ(G(K)) ≅ G(Zⁱ(K))` for an exact functor `G`. -/
def mapExactCyclesIso (K : HomologicalComplex B c) (i : ι) :
    ((G.mapHomologicalComplex c).obj K).cycles i ≅ G.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso G

/-- The isomorphism `Hⁱ(G(K)) ≅ G(Hⁱ(K))` for an exact functor `G`. -/
def mapExactHomologyIso (K : HomologicalComplex B c) (i : ι) :
    ((G.mapHomologicalComplex c).obj K).homology i ≅ G.obj (K.homology i) :=
  (K.sc i).mapHomologyIso G

/-- The isomorphism `Zⁱ(G(K)) ≅ G(Zⁱ(K))` is compatible with the inclusions into `G(Kⁱ)`. -/
@[reassoc (attr := simp)]
lemma mapExactCyclesIso_hom_iCycles (K : HomologicalComplex B c) (i : ι) :
    (mapExactCyclesIso G K i).hom ≫ G.map (K.iCycles i) =
      ((G.mapHomologicalComplex c).obj K).iCycles i :=
  ShortComplex.mapCyclesIso_hom_iCycles (K.sc i) G

/-- The isomorphisms on cycles and on homology are compatible with the projections `Zⁱ ⟶ Hⁱ`. -/
@[reassoc (attr := simp)]
lemma homologyπ_mapExactHomologyIso_hom (K : HomologicalComplex B c) (i : ι) :
    ((G.mapHomologicalComplex c).obj K).homologyπ i ≫ (mapExactHomologyIso G K i).hom =
      (mapExactCyclesIso G K i).hom ≫ G.map (K.homologyπ i) :=
  homologyπ_mapHomologyIso_hom (K.sc i) G

include G in
/-- An exact functor carries the inclusion of the cycles to a monomorphism. -/
lemma mono_map_iCycles : Mono (G.map (M.iCycles j)) := by
  rw [(Iso.eq_inv_comp _).2 (mapExactCyclesIso_hom_iCycles G M j)]
  exact mono_comp _ _

/-- The isomorphisms `Z(G(M)) ≅ G(Z(M))` for `M` and for its extension by zero agree. -/
@[reassoc]
theorem cyclesMap_mapExtendIso_hom_comp (hj : e.f j = j') :
    cyclesMap (mapExtendIso G e M).hom j' ≫ (mapExactCyclesIso G (M.extend e) j').hom ≫
          G.map ((M.extendCyclesIso e hj).hom) =
      (((G.mapHomologicalComplex c).obj M).extendCyclesIso e hj).hom ≫
        (mapExactCyclesIso G M j).hom := by
  have := mono_map_iCycles G M (j := j)
  refine (cancel_mono (G.map (M.iCycles j))).mp ?_
  simp only [Category.assoc]
  rw [← G.map_comp, extendCyclesIso_hom_iCycles, G.map_comp]
  simp [mapExtendIso_hom_f_comp_map_extendXIso]

/-- The isomorphisms `H(G(M)) ≅ G(H(M))` for `M` and for its extension by zero agree. -/
theorem homologyMap_mapExtendIso_hom_comp (hj : e.f j = j') :
    homologyMap (mapExtendIso G e M).hom j' ≫ (mapExactHomologyIso G (M.extend e) j').hom ≫
          G.map ((M.extendHomologyIso e hj).hom) =
      (((G.mapHomologicalComplex c).obj M).extendHomologyIso e hj).hom ≫
        (mapExactHomologyIso G M j).hom := by
  refine (cancel_epi ((((G.mapHomologicalComplex c).obj M).extend e).homologyπ j')).mp ?_
  rw [homologyπ_naturality_assoc, homologyπ_mapExactHomologyIso_hom_assoc,
    homologyπ_extendHomologyIso_hom_assoc, homologyπ_mapExactHomologyIso_hom, ← G.map_comp,
    homologyπ_extendHomologyIso_hom, G.map_comp]
  exact cyclesMap_mapExtendIso_hom_comp_assoc G e M hj _

end Extend

end DCAG.DerivedIndexing

end
