/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Unions of sequences of subobjects

An object is a sequential union of objects satisfying a property `P` if it is the colimit of a
sequence of subobjects satisfying `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.sequentialUnions`: the property of being such a union.
-/

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P : ObjectProperty C) {M N : C}

/-- An object is a **sequential union of objects satisfying `P`** if it is the colimit of a sequence
of subobjects satisfying `P`. -/
def sequentialUnions : ObjectProperty C := fun M ↦
  ∃ (S : ℕ ⥤ C) (c : Cocone S) (_ : IsColimit c), Nonempty (c.pt ≅ M) ∧
    ∀ s, P (S.obj s) ∧ Mono (c.ι.app s)

instance : P.sequentialUnions.IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ _ e ⟨S, c, hc, ⟨e'⟩, H⟩
    exact ⟨S, c, hc, ⟨e' ≪≫ e⟩, H⟩

variable {P} in
/-- A zero object is a sequential union of objects satisfying `P`, if `P` is closed under
isomorphisms and holds for some zero object. -/
theorem sequentialUnions_of_isZero [HasZeroMorphisms C] [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] (h : IsZero M) : P.sequentialUnions M :=
  ⟨(Functor.const ℕ).obj M, ⟨M, 𝟙 _⟩,
    { desc := fun _ ↦ 0
      fac := fun _ _ ↦ h.eq_of_src _ _
      uniq := fun _ _ _ ↦ h.eq_of_src _ _ }, ⟨Iso.refl _⟩,
    fun _ ↦ ⟨P.prop_of_isZero h, h.mono _⟩⟩

variable {P} in
/-- A sequential union is the chosen colimit of a sequence of monomorphisms. -/
theorem exists_colimit_of_sequentialUnions [HasColimitsOfShape ℕ C] (h : P.sequentialUnions M) :
    ∃ S : ℕ ⥤ C, Nonempty (colimit S ≅ M) ∧
      ∀ s, P (S.obj s) ∧ Mono (colimit.ι S s) ∧ Mono (S.map (homOfLE (Nat.le_succ s))) := by
  obtain ⟨S, c, hc, ⟨e⟩, H⟩ := h
  let i := (colimit.isColimit S).coconePointUniqueUpToIso hc
  have h (s : ℕ) : colimit.ι S s ≫ i.hom = c.ι.app s :=
    (colimit.isColimit S).comp_coconePointUniqueUpToIso_hom hc s
  have hι (s : ℕ) : Mono (colimit.ι S s) := by
    have := (H s).2
    rw [← h] at this
    exact mono_of_mono _ i.hom
  refine ⟨S, ⟨i ≪≫ e⟩, fun s ↦ ⟨(H s).1, hι s, ?_⟩⟩
  have := hι s
  rw [← colimit.w S (homOfLE (Nat.le_succ s))] at this
  exact mono_of_mono _ (colimit.ι S (s + 1))

/-- In an abelian category with exact sequential colimits, an object which is the smallest
subobject containing an increasing sequence of subobjects satisfying `P` is a sequential union. -/
theorem sequentialUnions_of_monotone {C : Type*} [Category* C] [Abelian C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] {P : ObjectProperty C} {M : C} {T : ℕ → Subobject M}
    (hT : Monotone T) (hP : ∀ n, P (T n : C)) (h : ∀ N : Subobject M, (∀ n, T n ≤ N) → N = ⊤) :
    P.sequentialUnions M := by
  have : IsConnected ℕ := IsFiltered.isConnected ℕ
  let S : ℕ ⥤ C := hT.functor ⋙ Subobject.underlying
  let α : S ⟶ (Functor.const ℕ).obj M := { app := fun n ↦ (T n).arrow }
  have : Mono α := NatTrans.mono_of_mono_app α
  let f : colimit S ⟶ M := colimit.desc S ⟨M, α⟩
  have hf (n : ℕ) : colimit.ι S n ≫ f = (T n).arrow := colimit.ι_desc _ _
  have : Mono f := colim.map_mono' α (colimit.isColimit S) (isColimitConstCocone ℕ M) f
    (by simpa using hf)
  have hle (n : ℕ) : T n ≤ Subobject.mk f :=
    Subobject.le_mk_of_comm (colimit.ι S n) (hf n)
  have : IsIso f := (Subobject.isIso_iff_mk_eq_top f).2 (h _ hle)
  exact ⟨S, colimit.cocone S, colimit.isColimit S, ⟨asIso f⟩, fun n ↦ ⟨hP n,
    have : Mono (colimit.ι S n ≫ f) := hf n ▸ inferInstance
    mono_of_mono (colimit.ι S n) f⟩⟩

end CategoryTheory.ObjectProperty
