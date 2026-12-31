/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/ReachMapFiniteTypePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Subobject.Basic
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SchemeTheory.MoreOnGroupoidSchemes.ReachMapCoproduct

/-!
# Surjectivity of `U' ×_U R ⟶ U` on finite type points

## Main results

* `AlgebraicGeometry.surjective_reachMap_sigmaDesc_of_finiteTypePoints`: for morphisms `q i : V i ⟶
  U` whose images contain the finite type points of `U`, `(∐ V i) ×_{U, t} R ⟶ U` is surjective.

## References

* [Stacks Project, Tag 01UA](https://stacks.math.columbia.edu/tag/01UA)
* [Stacks Project, Tag 0489](https://stacks.math.columbia.edu/tag/0489)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The image of a flat morphism locally of finite presentation is open. -/
theorem isOpen_range_of_flat_of_locallyOfFinitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [LocallyOfFinitePresentation f] : IsOpen (Set.range f.base) :=
  f.isOpenMap.isOpen_range

/-- Let `(U, R, s, t, c)` be a groupoid scheme and `q i : V i ⟶ U` morphisms such that `V i ×_{q i,
U, t} R ⟶ U` is flat and locally of finite presentation. If every finite type point of `U` is in the
image of some `q i`, then `(∐ V i) ×_{U, t} R ⟶ U` is surjective. -/
theorem surjective_reachMap_sigmaDesc_of_finiteTypePoints (G : GroupoidScheme S) {I : Type u}
    [Small.{u} I] {V : I → Scheme.{u}} (q : ∀ i, V i ⟶ G.objects.left)
    (hflat : ∀ i, Flat (pullback.snd (q i) G.target.left ≫ G.source.left))
    (hlfp : ∀ i, LocallyOfFinitePresentation
      (pullback.snd (q i) G.target.left ≫ G.source.left))
    (hft : ∀ x : G.objects.left, IsFiniteTypePoint x →
      ∃ (i : I) (y : V i), (q i) y = x) :
    Surjective (pullback.snd (Sigma.desc q) G.target.left ≫ G.source.left) := by
  let W : G.objects.left.Opens :=
    ⟨⋃ i, Set.range (pullback.snd (q i) G.target.left ≫ G.source.left).base,
      isOpen_iUnion fun i ↦
        @isOpen_range_of_flat_of_locallyOfFinitePresentation _ _ _ (hflat i) (hlfp i)⟩
  have hWtop : W = ⊤ := by
    refine Scheme.Opens.eq_top_of_finiteTypePoints_subset (fun x hx ↦ ?_)
    obtain ⟨i, y, hy⟩ := hft x hx
    obtain ⟨e, he⟩ := exists_section_comp_reachMap_eq G (q i)
    exact Set.mem_iUnion.2 ⟨i, e y, by rw [← Scheme.Hom.comp_apply, he, hy]⟩
  refine surjective_reachMap_of_jointly_covering G (Sigma.desc q) (Sigma.ι V) q
    (fun i ↦ Sigma.ι_comp_desc _ _) (fun x ↦ ?_)
  have hx : x ∈ (W : Set G.objects.left) := by simp [hWtop]
  exact Set.mem_iUnion.1 hx

end AlgebraicGeometry
