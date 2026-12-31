/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCompactColimit/Pointwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Filtered colimits of commutative rings on elements

## Main definitions

* `DCAG.QuasiCompactColimit.isColimitOfJointlySurjective`: a cocone of a filtered diagram of
  commutative rings is a colimit if its maps are jointly surjective and elements with the same image
  agree at a later index.
* `DCAG.QuasiCompactColimit.isColimitOfInjective`: the case of injective maps
* `DCAG.QuasiCompactColimit.isColimitOfFaithful`: colimits along a faithful functor, dual to
  `CategoryTheory.Limits.IsLimit.ofFaithful`

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₃ u₃ v u v' u'

namespace DCAG.QuasiCompactColimit

section Faithful

variable {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C] {F : J ⥤ C} {t : Cocone F}
  {D : Type u₃} [Category.{v₃} D]

/-- A cocone whose image under a faithful functor is a colimit is a colimit, if the maps from the
colimit of the image come from maps `desc`. -/
def isColimitOfFaithful (G : C ⥤ D) [G.Faithful]
    (ht : IsColimit (G.mapCocone t)) (desc : ∀ s : Cocone F, t.pt ⟶ s.pt)
    (h : ∀ s, G.map (desc s) = ht.desc (G.mapCocone s)) : IsColimit t where
  desc := desc
  fac s j := G.map_injective <| by
    rw [G.map_comp, h]
    exact ht.fac (G.mapCocone s) j
  uniq s m hm := G.map_injective <| by
    rw [h]
    refine ht.uniq (G.mapCocone s) (G.map m) fun j ↦ ?_
    rw [Functor.mapCocone_ι_app, Functor.mapCocone_ι_app, ← G.map_comp, hm j]

end Faithful

section Rings

variable {K : Type u'} [Category.{v'} K] [IsFiltered K] {F : K ⥤ CommRingCat.{u}}

/-- If the maps of a cocone of a filtered diagram are jointly surjective, then any two elements of
its point come from the same index. -/
theorem exists_rep₂ (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ (k : K) (y : F.obj k), c.ι.app k y = x) (x y : c.pt) :
    ∃ (k : K) (a : F.obj k) (b : F.obj k), c.ι.app k a = x ∧ c.ι.app k b = y := by
  obtain ⟨k, a, ha⟩ := hsurj x
  obtain ⟨l, b, hb⟩ := hsurj y
  refine ⟨IsFiltered.max k l, F.map (IsFiltered.leftToMax k l) a,
    F.map (IsFiltered.rightToMax k l) b, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, c.w (IsFiltered.leftToMax k l), ha]
  · rw [← ConcreteCategory.comp_apply, c.w (IsFiltered.rightToMax k l), hb]

variable (c : Cocone F)

/-- The underlying sets of a cocone are a colimit if its maps are jointly surjective and elements
with the same image agree at a later index. -/
def isColimitForget
    (hsurj : ∀ x : c.pt, ∃ (k : K) (y : F.obj k), c.ι.app k y = x)
    (hinj : ∀ (k : K) (x y : F.obj k), c.ι.app k x = c.ι.app k y →
      ∃ (l : K) (f : k ⟶ l), F.map f x = F.map f y) :
    IsColimit ((forget CommRingCat.{u}).mapCocone c) :=
  Types.FilteredColimit.isColimitOf' _ _
    (fun x ↦ by obtain ⟨k, y, hy⟩ := hsurj x; exact ⟨k, y, hy.symm⟩)
    fun k x y h ↦ hinj k x y h

variable (hT : IsColimit ((forget CommRingCat.{u}).mapCocone c))

/-- The map from the point of `c` to that of another cocone, if the underlying sets of `c` are a
colimit. -/
def descFun (s : Cocone F) : ToType c.pt → ToType s.pt :=
  fun x ↦ hT.desc ((forget CommRingCat.{u}).mapCocone s) x

omit [IsFiltered K] in
/-- The map `descFun c hT s` commutes with the maps of the cocones. -/
@[simp]
theorem descFun_ι (s : Cocone F) (k : K) (a : F.obj k) :
    descFun c hT s (c.ι.app k a) = s.ι.app k a := by
  have h := ConcreteCategory.congr_hom (hT.fac ((forget CommRingCat.{u}).mapCocone s) k) a
  simpa [descFun, ConcreteCategory.comp_apply] using h

variable (hsurj : ∀ x : c.pt, ∃ (k : K) (y : F.obj k), c.ι.app k y = x)

/-- The map `descFun c hT s` as a homomorphism of rings. -/
def descRingHom (s : Cocone F) : c.pt ⟶ s.pt :=
  ConcreteCategory.ofHom (C := CommRingCat)
    { toFun := descFun c hT s
      map_one' := by
        obtain ⟨k⟩ := IsFiltered.nonempty (C := K)
        have h1 : (1 : ToType c.pt) = c.ι.app k 1 := ((c.ι.app k).hom.map_one).symm
        rw [h1, descFun_ι]
        exact (s.ι.app k).hom.map_one
      map_mul' := fun x y ↦ by
        obtain ⟨k, a, b, hax, hby⟩ := exists_rep₂ c hsurj x y
        subst hax
        subst hby
        have hmul : c.ι.app k a * c.ι.app k b = c.ι.app k (a * b) :=
          ((c.ι.app k).hom.map_mul a b).symm
        rw [hmul]
        simp only [descFun_ι]
        exact (s.ι.app k).hom.map_mul a b
      map_zero' := by
        obtain ⟨k⟩ := IsFiltered.nonempty (C := K)
        have h0 : (0 : ToType c.pt) = c.ι.app k 0 := ((c.ι.app k).hom.map_zero).symm
        rw [h0, descFun_ι]
        exact (s.ι.app k).hom.map_zero
      map_add' := fun x y ↦ by
        obtain ⟨k, a, b, hax, hby⟩ := exists_rep₂ c hsurj x y
        subst hax
        subst hby
        have hadd : c.ι.app k a + c.ι.app k b = c.ι.app k (a + b) :=
          ((c.ι.app k).hom.map_add a b).symm
        rw [hadd]
        simp only [descFun_ι]
        exact (s.ι.app k).hom.map_add a b }

/-- A cocone of a filtered diagram of commutative rings is a colimit if its maps are jointly
surjective and elements with the same image agree at a later index. -/
def isColimitOfJointlySurjective
    (hinj : ∀ (k : K) (x y : F.obj k), c.ι.app k x = c.ι.app k y →
      ∃ (l : K) (f : k ⟶ l), F.map f x = F.map f y) :
    IsColimit c :=
  isColimitOfFaithful (forget CommRingCat.{u}) (isColimitForget c hsurj hinj)
    (descRingHom c (isColimitForget c hsurj hinj) hsurj) fun _ ↦ rfl

/-- A cocone of a filtered diagram of commutative rings is a colimit if its maps are injective and
jointly surjective. -/
def isColimitOfInjective (hmono : ∀ k : K, Function.Injective (c.ι.app k)) : IsColimit c :=
  isColimitOfJointlySurjective c hsurj fun k x y h ↦ ⟨k, 𝟙 k, by rw [hmono k h]⟩

end Rings

end DCAG.QuasiCompactColimit
