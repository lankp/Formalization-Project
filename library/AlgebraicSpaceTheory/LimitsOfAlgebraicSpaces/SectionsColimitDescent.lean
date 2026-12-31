/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SectionsColimitDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import SchemeTheory.LimitsOfSchemes.AffineLimitGlobalSections

/-!
# Filtered colimits of sets, on elements

## Main definitions

* `DCAG.IsStagesColimit`: a set is the colimit of a directed system of sets.
* `AlgebraicGeometry.Space.LimitSituation.Stages`: the stages of a limit situation after the chosen
  one.

## Main results

* `DCAG.isStagesColimit_iff_ring`: the criterion for rings.
* `AlgebraicGeometry.isStagesColimit_appTop_of_isAffine_of_isLimit_of_directed`: the global
  sections of a limit of affine schemes are the colimit of those of the stages.

## References

* [Stacks Project, Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0)
* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w₁ w₂ w₃ w₄ v u

namespace DCAG

/-- `T` is the colimit of the sets `G i` with the transition maps `trans` along the maps `ι`. -/
structure IsStagesColimit {I : Type v} [Preorder I] {G : I → Type w₁} {T : Type w₂}
    (trans : ∀ i j : I, i ≤ j → G i → G j) (ι : ∀ i : I, G i → T) : Prop where
  /-- The maps to `T` are compatible with the transition maps. -/
  ι_trans : ∀ (i j : I) (h : i ≤ j) (s : G i), ι j (trans i j h s) = ι i s
  /-- Every element of `T` comes from some stage. -/
  exists_stage : ∀ t : T, ∃ (i : I) (s : G i), ι i s = t
  /-- Two elements of one stage with the same image in `T` agree at some later stage. -/
  exists_trans_eq : ∀ (i : I) (s s' : G i), ι i s = ι i s' →
    ∃ (j : I) (h : i ≤ j), trans i j h s = trans i j h s'

section Ring

variable {ι : Type v} [Preorder ι] {G : ι → Type w₁} [∀ i, CommRing (G i)]
  {A : Type w₂} [CommRing A] {f : ∀ i j, i ≤ j → G i →+* G j} {φ : ∀ i, G i →+* A}

/-- The maps to the colimit commute with the transition maps. -/
theorem IsStagesColimit.map_trans
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun i x ↦ φ i x))
    (i j : ι) (hij : i ≤ j) (x : G i) : φ j (f i j hij x) = φ i x :=
  h.ι_trans i j hij x

/-- Every element of the colimit comes from a stage. -/
theorem IsStagesColimit.exists_map_eq
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun i x ↦ φ i x))
    (a : A) : ∃ (i : ι) (x : G i), φ i x = a :=
  h.exists_stage a

/-- An element of a stage that is zero in the colimit is zero at a later stage. -/
theorem IsStagesColimit.exists_map_eq_zero
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun i x ↦ φ i x))
    (i : ι) (x : G i) (hx : φ i x = 0) : ∃ (j : ι) (hij : i ≤ j), f i j hij x = 0 := by
  obtain ⟨j, hij, hj⟩ := h.exists_trans_eq i x 0 (by rw [hx, map_zero])
  exact ⟨j, hij, by simpa only [map_zero] using hj⟩

/-- A ring `A` is the colimit of a system of rings if and only if the maps to `A` commute with the
transition maps, every element of `A` comes from a stage, and an element of a stage that is zero in
`A` is zero at a later stage. -/
theorem isStagesColimit_iff_ring :
    IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun i x ↦ φ i x) ↔
      ((∀ (i j : ι) (hij : i ≤ j) (x : G i), φ j (f i j hij x) = φ i x) ∧
        (∀ a : A, ∃ (i : ι) (x : G i), φ i x = a) ∧
        ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (hij : i ≤ j), f i j hij x = 0) := by
  refine ⟨fun h ↦ ⟨h.map_trans, h.exists_map_eq, h.exists_map_eq_zero⟩,
    fun ⟨hφ, hsurj, hzero⟩ ↦ ⟨hφ, hsurj, ?_⟩⟩
  intro i x y hxy
  obtain ⟨j, hij, hj⟩ := hzero i (x - y) (by rw [map_sub, hxy, sub_self])
  exact ⟨j, hij, sub_eq_zero.mp ((map_sub _ x y).symm.trans hj)⟩

end Ring

/-- If `T` is the colimit of the sets `G i`, then a set in bijection with `T` is the colimit of
sets in bijection with the `G i`, for compatible bijections. -/
theorem IsStagesColimit.of_equiv {I : Type v} [Preorder I]
    {G : I → Type w₁} {T : Type w₂} {G' : I → Type w₃} {T' : Type w₄}
    {trans : ∀ i j : I, i ≤ j → G i → G j} {ι : ∀ i : I, G i → T}
    (trans' : ∀ i j : I, i ≤ j → G' i → G' j) (ι' : ∀ i : I, G' i → T')
    (e : ∀ i : I, G' i ≃ G i) (eT : T' ≃ T)
    (he : ∀ (i j : I) (h : i ≤ j) (s : G' i), e j (trans' i j h s) = trans i j h (e i s))
    (heT : ∀ (i : I) (s : G' i), eT (ι' i s) = ι i (e i s))
    (hG : IsStagesColimit trans ι) : IsStagesColimit trans' ι' where
  ι_trans i j h s := eT.injective (by simp only [heT, he, hG.ι_trans])
  exists_stage t := by
    obtain ⟨i, s, hs⟩ := hG.exists_stage (eT t)
    exact ⟨i, (e i).symm s,
      eT.injective (by simpa only [heT, Equiv.apply_symm_apply] using hs)⟩
  exists_trans_eq i s s' hss := by
    obtain ⟨j, hij, hj⟩ := hG.exists_trans_eq i (e i s) (e i s')
      (by simp only [← heT]; exact congrArg eT hss)
    exact ⟨j, hij, (e j).injective (by simpa only [he] using hj)⟩

end DCAG

namespace AlgebraicGeometry

section AffineStructureSheaf

variable {α : Type u} [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α]
  (E : αᵒᵖ ⥤ Scheme.{u}) (c : Cone E) (hc : IsLimit c) [∀ a, IsAffine (E.obj a)]

include hc in
/-- The global sections of a directed limit of affine schemes are the colimit of the global
sections of the stages. -/
@[stacks 01Z0 "for the structure sheaf and affine schemes",
  ega "IV 8.5.4" "special case",
  sga "3 VIB 10.0" "(i), special case"]
theorem isStagesColimit_appTop_of_isAffine_of_isLimit_of_directed :
    DCAG.IsStagesColimit (G := fun a : α ↦ (Γ(E.obj (op a), ⊤) : Type u))
      (T := (Γ(c.pt, ⊤) : Type u))
      (fun (a b : α) (h : a ≤ b) x ↦ (E.map (homOfLE h).op).appTop.hom x)
      (fun (a : α) x ↦ (c.π.app (op a)).appTop.hom x) :=
  DCAG.isStagesColimit_iff_ring.2
    ⟨fun a b h x ↦ by rw [← elementwise_of% Scheme.Hom.comp_appTop, c.w (homOfLE h).op],
      exists_appTop_eq_of_isAffine_of_isLimit_of_directed E c hc,
      exists_ge_appTop_map_eq_zero_of_isAffine_of_isLimit_of_directed E c hc⟩

end AffineStructureSheaf

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

namespace LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (A : LimitSituation B S hS X)

/-- The stages after the chosen index. -/
abbrev Stages := {i : A.I // A.base ≤ i}

/-- The stages are not empty. -/
instance : Nonempty A.Stages := ⟨⟨A.base, le_rfl⟩⟩

/-- The stages are directed. -/
instance : IsDirected A.Stages (· ≤ ·) where
  directed i j := by
    obtain ⟨k, hik, hjk⟩ := A.isDirected.directed i.1 j.1
    exact ⟨⟨k, i.2.trans hik⟩, hik, hjk⟩

/-- The stage `Xᵢ` as an algebraic space over `S`. -/
def stage (i : A.I) : AlgebraicSpaces B S hS := ⟨A.system.obj (op i), A.isAlgebraicSpace i⟩

end LimitSituation

end AlgebraicGeometry.Space
