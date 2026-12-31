/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/VanKampenCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.LeftExact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coproducts of sets are van Kampen

A coproduct is *van Kampen* if a cocone over a diagram mapping to it is a colimit exactly when its
squares are cartesian. Mathlib has this for finite coproducts of sets; here the index type is
arbitrary. `CategoryTheory.isVanKampenColimit_of_evaluation` and
`CategoryTheory.IsVanKampenColimit.map_reflective` carry it to presheaves and sheaves. -/

@[expose] public section

universe w u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-- Every functor out of a discrete category equals a `CategoryTheory.Discrete.functor`. -/
private theorem Discrete.exists_eq_functor {C : Type*} [Category* C] {I : Type w}
    (F : Discrete I ⥤ C) : ∃ X : I → C, F = Discrete.functor X :=
  ⟨F.obj ∘ Discrete.mk,
    Functor.hext (fun _ ↦ rfl) (by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl : i = j⟩⟩; simp)⟩

/-- A colimiting cofan of types is van Kampen, for every index type. -/
@[sga "4 II 4.5.1"]
theorem isVanKampenColimit_of_isColimit_types
    {I : Type w} {X : I → Type u} {c : Cofan X} (hc : IsColimit c) :
    IsVanKampenColimit c := by
  have hcinj := Cofan.inj_injective_of_isColimit hc
  have hcdisj (i j : I) (x : X i) (y : X j) (h : Cofan.inj c i x = Cofan.inj c j y) : i = j :=
    Cofan.eq_of_inj_apply_eq_of_isColimit hc x y h
  intro F' c' α f he _
  obtain ⟨X', rfl⟩ := Discrete.exists_eq_functor F'
  have hsq (i : I) : Cofan.inj (f := X') c' i ≫ f = α.app ⟨i⟩ ≫ Cofan.inj c i :=
    (NatTrans.congr_app he ⟨i⟩).symm
  have hw : ∀ (i : I) (x : X' i),
      f (Cofan.inj (f := X') c' i x) = Cofan.inj c i (α.app ⟨i⟩ x) := fun i x ↦ by
    simpa using ConcreteCategory.congr_hom (hsq i) x
  have hfw : ∀ (i j : I) (x : X' i) (y : X' j),
      Cofan.inj (f := X') c' i x = Cofan.inj c' j y →
        Cofan.inj c i (α.app ⟨i⟩ x) = Cofan.inj c j (α.app ⟨j⟩ y) :=
    fun i j x y hxy ↦ ((hw i x).symm.trans (congrArg (fun z ↦ f z) hxy)).trans (hw j y)
  constructor
  · rintro ⟨hc'⟩ ⟨i⟩
    rw [Limits.Types.isPullback_iff]
    refine ⟨hsq i, fun x y h ↦ Cofan.inj_injective_of_isColimit hc' i h.1, fun z u hzu ↦ ?_⟩
    obtain ⟨j, y, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hc' z
    have key : Cofan.inj c j (α.app ⟨j⟩ y) = Cofan.inj c i u := (hw j y).symm.trans hzu
    obtain rfl : j = i := hcdisj j i _ u key
    exact ⟨y, rfl, hcinj j key⟩
  · intro h
    rw [← Cofan.isColimit_cofanTypes_iff]
    refine CofanTypes.isColimit_mk _ (fun z ↦ ?_) (fun i x y hxy ↦ ?_)
      (fun i j x y hxy ↦ hcdisj i j _ _ (hfw i j x y hxy))
    · obtain ⟨i, u, hu⟩ := Cofan.inj_jointly_surjective_of_isColimit hc (f z)
      obtain ⟨x, hx, -⟩ := Limits.Types.exists_of_isPullback (h ⟨i⟩) z u hu.symm
      exact ⟨i, x, hx⟩
    · exact Limits.Types.ext_of_isPullback (h ⟨i⟩) hxy (hcinj i (hfw i i x y hxy))

/-- A colimit cocone of types over a discrete category is van Kampen. -/
theorem isVanKampenColimit_of_isColimit_discreteTypes
    {I : Type w} {F : Discrete I ⥤ Type u} {c : Cocone F} (hc : IsColimit c) :
    IsVanKampenColimit c := by
  obtain ⟨X, rfl⟩ := Discrete.exists_eq_functor F
  exact isVanKampenColimit_of_isColimit_types hc

end CategoryTheory

end
