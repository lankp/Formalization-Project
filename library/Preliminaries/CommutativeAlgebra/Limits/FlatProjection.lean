/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FlatProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Filtered colimits of flat algebras

## Main results

* `AlgebraicGeometry.exists_lift_of_isColimit`, `AlgebraicGeometry.exists_fin_alg_lift`: finitely
  many elements of a filtered colimit of algebras come from one stage.
* `AlgebraicGeometry.flat_of_isColimit`: a filtered colimit of flat algebras is flat.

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

/-- Every element of a filtered colimit of commutative algebras comes from some stage. -/
theorem exists_lift_of_isColimit {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{a} A} {c : Cocone F} (hc : IsColimit c)
    (x : c.pt) : ∃ (j : J) (y : F.obj j), (c.ι.app j).hom y = x := by
  have : Nonempty J := IsFiltered.nonempty
  have hle {j k : J} (f : j ⟶ k) : (c.ι.app j).hom.range ≤ (c.ι.app k).hom.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(F.map f).hom y, ι_app_map_apply c f y⟩
  have hdir : Directed (α := Subalgebra A c.pt) (· ≤ ·) fun j ↦ (c.ι.app j).hom.range := by
    intro j k
    exact ⟨IsFiltered.max j k, hle (IsFiltered.leftToMax j k), hle (IsFiltered.rightToMax j k)⟩
  -- the union `S` of the images is a subalgebra, and `c.pt → S → c.pt` is the identity
  let S : Subalgebra A c.pt := ⨆ j, (c.ι.app j).hom.range
  let s : Cocone F :=
    { pt := CommAlgCat.of A S
      ι :=
        { app := fun j ↦ CommAlgCat.ofHom <| (c.ι.app j).hom.codRestrict S fun y ↦
            le_iSup (α := Subalgebra A c.pt) (fun j ↦ (c.ι.app j).hom.range) j ⟨y, rfl⟩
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
  have hx : (d.hom x : c.pt) = x := ConcreteCategory.congr_hom hid x
  have h : (d.hom x : c.pt) ∈ (S : Set c.pt) := (d.hom x).2
  rw [Subalgebra.coe_iSup_of_directed hdir, hx] at h
  simpa using h

/-- Finitely many elements of a filtered colimit of commutative algebras come from one stage. -/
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

/-- A filtered colimit of flat algebras is flat. -/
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
