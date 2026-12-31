/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ClosedMapIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CompactSubset.CohomologyOfClosedMap

/-!
# Injectivity of the comparison map for the cohomology of a subset

Let `Z` be a subset of a topological space `X`. If the canonical map

`DCAG.Topology.cohomologyOfClosedMap : colim_{U ⊇ Z open} H^p(U, F) ⟶ H^p(Z, F|_Z)`

is bijective for every sheaf `F` of abelian groups, then in degree `p + 1` it is injective.

## Main results

* `DCAG.Topology.injective_cohomologyOfClosedMap_succ`: the statement above, for the first term of a
  short exact sequence with injective middle term.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [SGA 4, Expose V bis, 4.1.3]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat Abelian
open DCAG.Cohomology.FreeYoneda

namespace DCAG.Topology

universe u

noncomputable section

variable {X : TopCat.{u}} (Z : Set X)

/-- Shrinking an open neighbourhood of `Z` induces a map of free abelian sheaves. -/
abbrev freeNhdsMap {U V : (OpenNhdsSet Z)ᵒᵖ} (a : U ⟶ V) :
    (freeYoneda (Opens.grothendieckTopology X)).obj V.unop.obj ⟶
      (freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj :=
  (freeYoneda (Opens.grothendieckTopology X)).map ((openNhdsSetInclusion Z).map a.unop)

section Diagram

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Every element of the colimit over the open neighbourhoods of `Z` is the class of an
`Ext`-class on one of them. -/
theorem exists_colimit_ι_ext (p : ℕ)
    (t : ToType (colimit (openNeighborhoodCohomology Z F p))) :
    ∃ (U : (OpenNhdsSet Z)ᵒᵖ)
      (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj) F p),
      colimit.ι (openNeighborhoodCohomology Z F p) U x = t :=
  exists_colimit_ι_openNeighborhoodCohomology Z F p t

/-- Two classes on open neighbourhoods of `Z` defining the same element of the colimit agree
after restriction to a smaller neighbourhood. -/
theorem exists_map_eq_of_colimit_ι_eq (p : ℕ) {U V : (OpenNhdsSet Z)ᵒᵖ}
    (x : ToType ((openNeighborhoodCohomology Z F p).obj U))
    (y : ToType ((openNeighborhoodCohomology Z F p).obj V))
    (h : colimit.ι (openNeighborhoodCohomology Z F p) U x =
      colimit.ι (openNeighborhoodCohomology Z F p) V y) :
    ∃ (W : (OpenNhdsSet Z)ᵒᵖ) (f : U ⟶ W) (g : V ⟶ W),
      (openNeighborhoodCohomology Z F p).map f x =
        (openNeighborhoodCohomology Z F p).map g y :=
  Concrete.colimit_exists_of_rep_eq.{u} _ x y h

/-- Two `Ext`-classes on open neighbourhoods of `Z` defining the same element of the colimit
agree after precomposition with the maps induced by the inclusions of a smaller neighbourhood. -/
theorem exists_comp_eq_of_colimit_ι_eq (p : ℕ) {U V : (OpenNhdsSet Z)ᵒᵖ}
    (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj) F p)
    (y : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj V.unop.obj) F p)
    (h : colimit.ι (openNeighborhoodCohomology Z F p) U x =
      colimit.ι (openNeighborhoodCohomology Z F p) V y) :
    ∃ (W : (OpenNhdsSet Z)ᵒᵖ) (f : U ⟶ W) (g : V ⟶ W),
      Ext.comp (Ext.mk₀ (freeNhdsMap Z f)) x (zero_add p) =
        Ext.comp (Ext.mk₀ (freeNhdsMap Z g)) y (zero_add p) :=
  exists_map_eq_of_colimit_ι_eq Z F p x y h

/-- A class vanishing on a smaller open neighbourhood of `Z` is zero in the colimit. -/
theorem colimit_ι_eq_zero_of_map_eq_zero (p : ℕ) {U W : (OpenNhdsSet Z)ᵒᵖ} (f : U ⟶ W)
    (x : ToType ((openNeighborhoodCohomology Z F p).obj U))
    (h : (openNeighborhoodCohomology Z F p).map f x = 0) :
    colimit.ι (openNeighborhoodCohomology Z F p) U x = 0 :=
  (((ConcreteCategory.congr_hom
      (colimit.w (openNeighborhoodCohomology Z F p) f) x).symm).trans
    (ConcreteCategory.comp_apply _ _ x)).trans
    ((congrArg (colimit.ι (openNeighborhoodCohomology Z F p) W) h).trans
      (map_zero (ConcreteCategory.hom (colimit.ι (openNeighborhoodCohomology Z F p) W))))

/-- An `Ext`-class on an open neighbourhood of `Z` whose precomposition with the map induced by
the inclusion of a smaller neighbourhood vanishes is zero in the colimit. -/
theorem colimit_ι_eq_zero_of_comp_eq_zero (p : ℕ) {U W : (OpenNhdsSet Z)ᵒᵖ} (f : U ⟶ W)
    (x : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj) F p)
    (h : Ext.comp (Ext.mk₀ (freeNhdsMap Z f)) x (zero_add p) = 0) :
    colimit.ι (openNeighborhoodCohomology Z F p) U x = 0 :=
  colimit_ι_eq_zero_of_map_eq_zero Z F p f x h

end Diagram

/-- Associativity of `Ext`-composition when the first factor is a degree-zero class. -/
private theorem mk₀_comp_comp_assoc {C : Type*} [Category C] [Abelian C] {A B D E : C}
    [HasExt.{u} C] (f : A ⟶ B) {a c n : ℕ} (β : Ext B D a) (γ : Ext D E c) (h : a + c = n) :
    (Ext.mk₀ f).comp (β.comp γ h) (zero_add n) = ((Ext.mk₀ f).comp β (zero_add a)).comp γ h :=
  (Ext.comp_assoc _ _ _ (zero_add a) h (by lia)).symm

section DimensionShift

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of Z)) AddCommGrpCat.{u})]
  (p : ℕ)
  (ih : ∀ G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u},
    Function.Bijective (cohomologyOfClosedMap Z G p))
  (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
  (hS : S.ShortExact) (hinj : Injective S.X₂)

include ih hS in
/-- Let the comparison map in degree `p` be bijective for every abelian sheaf on `X`, and let `b` be
a class of degree `p` of the third term of a short exact sequence, on an open neighbourhood of `Z`.
If the connecting homomorphism on `Z` maps its image to zero, then `b` comes from a class of the
second term on another neighbourhood, up to restriction to a smaller one. -/
private theorem exists_colimit_ι_eq_of_comp_extClass_eq_zero {U : (OpenNhdsSet Z)ᵒᵖ}
    (b : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj) S.X₃ p)
    (h : Ext.comp (cohomologyOfClosedMap Z S.X₃ p
        (colimit.ι (openNeighborhoodCohomology Z S.X₃ p) U b))
      (Ext.mapExactFunctor (restrictionFunctor X Z) hS.extClass) rfl = 0) :
    ∃ (V : (OpenNhdsSet Z)ᵒᵖ)
      (y : Ext.{u} ((freeYoneda (Opens.grothendieckTopology X)).obj V.unop.obj) S.X₂ p),
      colimit.ι (openNeighborhoodCohomology Z S.X₃ p) U b =
        colimit.ι (openNeighborhoodCohomology Z S.X₃ p) V
          (Ext.comp y (Ext.mk₀ S.g) (add_zero p)) := by
  have hLS : (S.map (restrictionFunctor X Z)).ShortExact :=
    hS.map_of_exact (restrictionFunctor X Z)
  rw [Ext.mapExactFunctor_extClass (restrictionFunctor X Z) hS] at h
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃
    ((freeYoneda (Opens.grothendieckTopology (TopCat.of Z))).obj ⊤) hLS _ rfl h
  obtain ⟨d, hd⟩ := (ih S.X₂).2 x₂
  obtain ⟨V, y, rfl⟩ := exists_colimit_ι_ext Z S.X₂ p d
  refine ⟨V, y, (ih S.X₃).1 (Eq.trans ?_
    (cohomologyOfClosedMap_ι_comp Z (Ext.mk₀ S.g) p p (add_zero p) V y).symm)⟩
  rw [hd, Ext.mapExactFunctor_mk₀]
  exact hx₂.symm

include ih hS hinj in
/-- If the comparison map in degree `p` is bijective for every abelian sheaf on `X`, then it is
injective in degree `p + 1` for the first term of a short exact sequence whose middle term is
injective. -/
theorem injective_cohomologyOfClosedMap_succ :
    Function.Injective (cohomologyOfClosedMap Z S.X₁ (p + 1)) := by
  have := hinj
  suffices hker : ∀ c : ToType (colimit (openNeighborhoodCohomology Z S.X₁ (p + 1))),
      cohomologyOfClosedMap Z S.X₁ (p + 1) c = 0 → c = 0 from
    (injective_iff_map_eq_zero
      (ConcreteCategory.hom (cohomologyOfClosedMap Z S.X₁ (p + 1)))).mpr hker
  intro c hc0
  obtain ⟨U, x, rfl⟩ := exists_colimit_ι_ext Z S.X₁ (p + 1) c
  have h1 : Ext.comp x (Ext.mk₀ S.f) (add_zero (p + 1)) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁
    ((freeYoneda (Opens.grothendieckTopology X)).obj U.unop.obj) hS x h1 rfl
  have h2 : Ext.comp (cohomologyOfClosedMap Z S.X₃ p
        (colimit.ι (openNeighborhoodCohomology Z S.X₃ p) U b))
      (Ext.mapExactFunctor (restrictionFunctor X Z) hS.extClass) rfl = 0 :=
    (cohomologyOfClosedMap_ι_comp Z hS.extClass p (p + 1) rfl U b).symm.trans
      ((congrArg (fun t ↦ cohomologyOfClosedMap Z S.X₁ (p + 1)
        (colimit.ι (openNeighborhoodCohomology Z S.X₁ (p + 1)) U t)) hb).trans hc0)
  obtain ⟨V, yV, h4⟩ := exists_colimit_ι_eq_of_comp_extClass_eq_zero Z p ih S hS b h2
  obtain ⟨W, g, f, hfg⟩ := exists_comp_eq_of_colimit_ι_eq Z S.X₃ p b _ h4
  refine colimit_ι_eq_zero_of_comp_eq_zero Z S.X₁ (p + 1) g x ?_
  have hy' : Ext.comp (Ext.comp yV (Ext.mk₀ S.g) (add_zero p)) hS.extClass rfl = 0 := by
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  rw [← hb, mk₀_comp_comp_assoc, hfg, ← mk₀_comp_comp_assoc, hy', Ext.comp_zero]

end DimensionShift

end

end DCAG.Topology

end
