/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FlatProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flatness of the projection from a cofiltered limit of schemes

Let `D` be a cofiltered diagram of schemes whose transition morphisms are affine and flat, and
let `S' = lim D` be a limit of it. Then every projection `S' ⟶ D i` is flat.

Flatness is local on the target, so the claim may be checked over an affine open `U ⊆ D i`. Its
inverse image in `S'` is the limit of the inverse images of `U` in the schemes `D j` for
`j ⟶ i`, all of them affine, so the ring of functions on that inverse image is the filtered
colimit of the rings of functions on those inverse images, as algebras over `Γ(U)`. Each member
of that filtered system is a flat `Γ(U)`-algebra because the transition morphisms are flat, and
a filtered colimit of flat algebras is flat by the equational criterion for flatness: a relation
in the colimit comes from a relation at a finite stage, where it is trivial, and triviality is
preserved by the colimit maps.

## Implementation notes

The diagram of inverse images of an open subscheme, its limit cone and the limiting property are
those of `AlgebraicGeometry.opensDiagram`, `AlgebraicGeometry.opensCone` and
`AlgebraicGeometry.isLimitOpensCone`; only the passage from schemes to algebras is carried out
here. A cocone of commutative rings under a diagram of algebras is upgraded to a cocone of
algebras by transporting the algebra structure along one leg, which is legitimate because the
index category is filtered, so that any two legs agree after a further transition.

The statement for a general index category is deduced from the statement for a small one by
transporting along the equivalence with a small model, which is again cofiltered.

## References

* [Stacks Project, Tag 01YT](https://stacks.math.columbia.edu/tag/01YT)
* [Stacks Project, Tag 05UU](https://stacks.math.columbia.edu/tag/05UU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w v u a

namespace AlgebraicGeometry

/-! ### Filtered colimits of flat algebras -/

/-- The legs of a cocone of commutative algebras are compatible with the transition maps. -/
private theorem ι_app_map_apply {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] {F : J ⥤ CommAlgCat.{a} A} (c : Cocone F)
    {j k : J} (f : j ⟶ k) (a : F.obj j) :
    (c.ι.app k).hom ((F.map f).hom a) = (c.ι.app j).hom a := by
  simp

/-- Every element of the vertex of a colimit cocone of commutative algebras comes from a finite
stage: the elements that do form a subalgebra through which the colimit cocone factors. -/
theorem exists_lift_of_isColimit {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{a} A} {c : Cocone F} (hc : IsColimit c)
    (x : c.pt) : ∃ (j : J) (y : F.obj j), (c.ι.app j).hom y = x := by
  classical
  let S : Subalgebra A c.pt :=
    { carrier := {x | ∃ (j : J) (y : F.obj j), (c.ι.app j).hom y = x}
      zero_mem' := ⟨IsFiltered.nonempty.some, 0, by simp⟩
      one_mem' := ⟨IsFiltered.nonempty.some, 1, by simp⟩
      add_mem' := by
        rintro x y ⟨j, a, ha⟩ ⟨k, b, hb⟩
        refine ⟨IsFiltered.max j k, (F.map (IsFiltered.leftToMax j k)).hom a +
          (F.map (IsFiltered.rightToMax j k)).hom b, ?_⟩
        simp only [map_add, ι_app_map_apply, ha, hb]
      mul_mem' := by
        rintro x y ⟨j, a, ha⟩ ⟨k, b, hb⟩
        refine ⟨IsFiltered.max j k, (F.map (IsFiltered.leftToMax j k)).hom a *
          (F.map (IsFiltered.rightToMax j k)).hom b, ?_⟩
        simp only [map_mul, ι_app_map_apply, ha, hb]
      algebraMap_mem' := fun r =>
        ⟨IsFiltered.nonempty.some, algebraMap A (F.obj IsFiltered.nonempty.some) r,
          (c.ι.app IsFiltered.nonempty.some).hom.commutes r⟩ }
  let s : Cocone F :=
    { pt := CommAlgCat.of A S
      ι :=
        { app := fun j => CommAlgCat.ofHom <|
            (c.ι.app j).hom.codRestrict S (fun y => ⟨j, y, rfl⟩)
          naturality := by
            intro j k f
            ext y
            exact Subtype.ext (ConcreteCategory.congr_hom (c.w f) y) } }
  let d : c.pt ⟶ s.pt := hc.desc s
  have hid : d ≫ CommAlgCat.ofHom S.val = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    ext y
    simp [d, s]
  refine ⟨(d.hom x).property.choose, (d.hom x).property.choose_spec.choose, ?_⟩
  have hx := ConcreteCategory.congr_hom hid x
  change (d.hom x : c.pt) = x at hx
  exact (d.hom x).property.choose_spec.choose_spec.trans hx

/-- A finite family of elements of the vertex of a colimit cocone of commutative algebras comes
from a single finite stage. -/
theorem exists_fin_alg_lift {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{a} A} {c : Cocone F} (hc : IsColimit c)
    {n : ℕ} (x : Fin n → c.pt) :
    ∃ (j : J) (y : Fin n → F.obj j), ∀ i, (c.ι.app j).hom (y i) = x i := by
  induction n with
  | zero => exact ⟨IsFiltered.nonempty.some, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨j, y, hy⟩ := ih (fun i ↦ x i.castSucc)
      obtain ⟨k, z, hz⟩ := exists_lift_of_isColimit hc (x (Fin.last n))
      refine ⟨IsFiltered.max j k, Fin.lastCases ((F.map (IsFiltered.rightToMax j k)).hom z)
        (fun i ↦ (F.map (IsFiltered.leftToMax j k)).hom (y i)), ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · simpa [ι_app_map_apply] using hz
      · simpa [ι_app_map_apply] using hy q

/-- A filtered colimit of flat algebras is flat. By the equational criterion it suffices to make
every relation trivial: a relation in the colimit lifts to a finite stage, becomes a relation
after a further transition, is trivial there because that stage is flat, and its witnesses are
carried to the colimit. -/
theorem flat_of_isColimit {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{a} A) (c : Cocone F) (hc : IsColimit c)
    (hcD : IsColimit ((forget (CommAlgCat A)).mapCocone c))
    (hF : ∀ j, Module.Flat A (F.obj j)) : Module.Flat A c.pt := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x hx
  obtain ⟨j, y, hy⟩ := exists_fin_alg_lift hc x
  have hsum : (c.ι.app j).hom (∑ i, f i • y i) = 0 := by
    simpa [map_sum, hy] using hx
  obtain ⟨k, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcD
    (∑ i, f i • y i : F.obj j) (0 : F.obj j)).mp (by
      change (c.ι.app j).hom (∑ i, f i • y i) = (c.ι.app j).hom 0
      simpa only [map_zero] using hsum)
  let : Module.Flat A (F.obj k) := hF k
  have hg' : ∑ i, f i • (F.map g).hom (y i) = 0 := by
    change (F.map g).hom (∑ i, f i • y i) = (F.map g).hom 0 at hg
    simpa [map_sum] using hg
  obtain ⟨q, a, z, hza, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hg'
  refine ⟨q, a, fun r ↦ c.ι.app k (z r), ?_, ha⟩
  intro i
  calc
    x i = (c.ι.app j).hom (y i) := (hy i).symm
    _ = (c.ι.app k).hom ((F.map g).hom (y i)) := (ι_app_map_apply c g _).symm
    _ = ∑ r, a i r • (c.ι.app k).hom (z r) := by
      have hza' : (F.map g).hom (y i) = ∑ r, a i r • z r := hza i
      rw [hza']
      simp

end AlgebraicGeometry

end
