/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Bounded objects are finitely built by their cohomology

Let `t` be a t-structure on a triangulated category `C`.  The `n`-th cohomology object of `X` with
respect to `t` is `τ^{≥ 0} τ^{≤ 0} (X⟦n⟧)`.  If `X` is bounded for `t`, then `X` belongs to the
smallest thick subcategory which contains its cohomology objects.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.cohomology`: the `n`-th cohomology functor of `t`.

## Main results

* `CategoryTheory.Triangulated.TStructure.triangEnvelopeIter_cohomology_truncLE`: if `X` is in
  degrees `≥ a`, then `τ^{≤ a + n} X` is built from the cohomology objects of `X` by `n`
  extensions.
* `CategoryTheory.Triangulated.TStructure.triangEnvelope_cohomology`: a bounded object is finitely
  built by its cohomology objects.
* `CategoryTheory.Triangulated.TStructure.triangEnvelope_singleton_cohomology`: it is finitely
  built by their direct sum.

## References

* [GVLMRP25] Lemma 2.5
-/

noncomputable section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The truncation triangles of `X` in degree `k` and of `X⟦k⟧` in degree `0` agree up to the shift
by `k`: `(τ^{≤ k} X)⟦k⟧ ≅ τ^{≤ 0} (X⟦k⟧)`. -/
theorem nonempty_shift_truncLE_iso (X : C) (k : ℤ) :
    Nonempty (((t.truncLE k).obj X)⟦k⟧ ≅ (t.truncLE 0).obj (X⟦k⟧)) := by
  obtain ⟨e, -⟩ := t.triangle_iso_exists
    (Triangle.shift_distinguished _ (t.triangleLEGT_distinguished k X) k)
    (t.triangleLEGT_distinguished 0 (X⟦k⟧)) (Iso.refl _) 0 1
    (t.isLE_shift ((t.truncLE k).obj X) k k 0) (t.isGE_shift ((t.truncGT k).obj X) (k + 1) k 1)
    (inferInstanceAs (t.IsLE ((t.truncLE 0).obj (X⟦k⟧)) 0))
    (inferInstanceAs (t.IsGE ((t.truncGT 0).obj (X⟦k⟧)) (0 + 1)))
  exact ⟨Triangle.π₁.mapIso e⟩

/-- `(τ^{≥ k} X)⟦k⟧ ≅ τ^{≥ 0} (X⟦k⟧)`. -/
theorem nonempty_shift_truncGE_iso (X : C) (k : ℤ) :
    Nonempty (((t.truncGE k).obj X)⟦k⟧ ≅ (t.truncGE 0).obj (X⟦k⟧)) := by
  obtain ⟨e, -⟩ := t.triangle_iso_exists
    (Triangle.shift_distinguished _ (t.triangleLEGE_distinguished (k - 1) k (by lia) X) k)
    (t.triangleLEGE_distinguished (-1) 0 (neg_add_cancel 1) (X⟦k⟧)) (Iso.refl _) (-1) 0
    (t.isLE_shift ((t.truncLE (k - 1)).obj X) (k - 1) k (-1))
    (t.isGE_shift ((t.truncGE k).obj X) k k 0)
    (inferInstanceAs (t.IsLE ((t.truncLE (-1)).obj (X⟦k⟧)) (-1)))
    (inferInstanceAs (t.IsGE ((t.truncGE 0).obj (X⟦k⟧)) 0))
  exact ⟨Triangle.π₃.mapIso e⟩

/-- A distinguished triangle may be replaced along isomorphisms of its first and third objects. -/
private theorem exists_distinguished_of_iso {T : Triangle C} (hT : T ∈ distTriang C) {A B : C}
    (e₁ : T.obj₁ ≅ A) (e₃ : T.obj₃ ≅ B) :
    ∃ (f : A ⟶ T.obj₂) (g : T.obj₂ ⟶ B) (d : B ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g d ∈ distTriang C :=
  ⟨e₁.inv ≫ T.mor₁, T.mor₂ ≫ e₃.hom, e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁.symm (Iso.refl _) e₃.symm
      (by simp) (by simp) (by simp [← Functor.map_comp]))⟩

/-- The `n`-th cohomology functor `X ↦ τ^{≥ 0} τ^{≤ 0} (X⟦n⟧)` of a t-structure. -/
def cohomology (n : ℤ) : C ⥤ C := shiftFunctor C n ⋙ t.truncGELE 0 0

/-- The `n`-th cohomology functor is `X ↦ τ^{≥ 0} τ^{≤ 0} (X⟦n⟧)`. -/
def cohomologyIso (n : ℤ) : t.cohomology n ≅ shiftFunctor C n ⋙ t.truncGELE 0 0 := Iso.refl _

/-- An object in degrees `≥ a` has no cohomology in degrees `< a`. -/
theorem isZero_cohomology_obj_of_isGE (X : C) (a i : ℤ) (h : i < a) [t.IsGE X a] :
    IsZero ((t.cohomology i).obj X) := by
  have := t.isGE_shift X a i (a - i)
  have := t.isGE_of_ge (X⟦i⟧) 1 (a - i)
  exact (t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 rfl (X⟦i⟧))

/-- An object in degrees `≤ b` has no cohomology in degrees `> b`. -/
theorem isZero_cohomology_obj_of_isLE (X : C) (b i : ℤ) (h : b < i) [t.IsLE X b] :
    IsZero ((t.cohomology i).obj X) := by
  have := t.isLE_shift X b i (b - i)
  have := t.isLE_of_le (X⟦i⟧) (b - i) (-1)
  exact t.isZero_truncGE_obj_of_isLE (-1) 0 rfl ((t.truncLE 0).obj (X⟦i⟧))

instance (X : C) (n : ℤ) : t.IsGE ((t.cohomology n).obj X) 0 :=
  inferInstanceAs (t.IsGE ((t.truncGELE 0 0).obj (X⟦n⟧)) 0)

/-- `τ^{≥ k} τ^{≤ k} X` is the cohomology object `H^k(X)`, placed in degree `k`. -/
theorem nonempty_truncGELE_iso_shift_cohomology (X : C) (k : ℤ) :
    Nonempty ((t.truncGELE k k).obj X ≅ ((t.cohomology k).obj X)⟦-k⟧) := by
  obtain ⟨e₁⟩ := t.nonempty_shift_truncGE_iso ((t.truncLE k).obj X) k
  obtain ⟨e₂⟩ := t.nonempty_shift_truncLE_iso X k
  exact ⟨(shiftShiftNeg _ k).symm ≪≫ (shiftFunctor C (-k)).mapIso (e₁ ≪≫ (t.truncGE 0).mapIso e₂)⟩

variable [IsTriangulated C]

instance (X : C) (n : ℤ) : t.IsLE ((t.cohomology n).obj X) 0 :=
  inferInstanceAs (t.IsLE ((t.truncGELE 0 0).obj (X⟦n⟧)) 0)

/-- The truncation triangle `τ^{≤ k - 1} X ⟶ τ^{≤ k} X ⟶ H^k(X)⟦-k⟧ ⟶ (τ^{≤ k - 1} X)⟦1⟧`. -/
theorem exists_distinguished_truncLE_cohomology (X : C) (k' k : ℤ) (h : k' + 1 = k) :
    ∃ (f : (t.truncLE k').obj X ⟶ (t.truncLE k).obj X)
      (g : (t.truncLE k).obj X ⟶ ((t.cohomology k).obj X)⟦-k⟧)
      (d : ((t.cohomology k).obj X)⟦-k⟧ ⟶ ((t.truncLE k').obj X)⟦(1 : ℤ)⟧),
        Triangle.mk f g d ∈ distTriang C := by
  have := t.isIso_truncLE_map_truncLEι_app k' k (by lia) X
  let e₁ := asIso ((t.truncLE k').map ((t.truncLEι k).app X))
  obtain ⟨e₃⟩ := t.nonempty_truncGELE_iso_shift_cohomology X k
  exact exists_distinguished_of_iso
    (t.triangleLEGE_distinguished k' k h ((t.truncLE k).obj X)) e₁ e₃

/-- If `X` is in degrees `≥ a`, then `τ^{≤ a + n} X` is built from the cohomology objects of `X` by
shifts, finite direct sums, direct summands and `n` extensions. -/
theorem triangEnvelopeIter_cohomology_truncLE (X : C) (a : ℤ) [t.IsGE X a] (n : ℕ) :
    (ObjectProperty.ofObj fun i : ℤ ↦ (t.cohomology i).obj X).triangEnvelopeIter n
      ((t.truncLE (a + n)).obj X) := by
  let P := ObjectProperty.ofObj fun i : ℤ ↦ (t.cohomology i).obj X
  have hP : ∀ k : ℤ, P.triangEnvelopeIter 0 (((t.cohomology k).obj X)⟦-k⟧) := fun k ↦
    (P.triangEnvelopeIter 0).le_shift (-k) _ (P.le_triangEnvelopeIter 0 _ (ofObj_apply _ k))
  induction n with
  | zero =>
    obtain ⟨f, g, d, hT⟩ := t.exists_distinguished_truncLE_cohomology X (a - 1) (a + (0 : ℕ))
      (by simp)
    have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1
      (t.isZero_truncLE_obj_of_isGE (a - 1) a (by lia) X)
    exact (P.triangEnvelopeIter 0).prop_of_iso (asIso g).symm (hP _)
  | succ n ih =>
    obtain ⟨f, g, d, hT⟩ := t.exists_distinguished_truncLE_cohomology X (a + n)
      (a + (n + 1 : ℕ)) (by push_cast; lia)
    rw [triangEnvelopeIter_succ']
    refine le_retractClosure _ _ ⟨_, _, f, g, d, hT, ih, ?_⟩
    simpa only [triangEnvelopeIter_zero] using hP (a + (n + 1 : ℕ))

/-- A bounded object is finitely built by its cohomology objects. -/
theorem triangEnvelope_cohomology {X : C} (hX : t.bounded X) :
    (ObjectProperty.ofObj fun i : ℤ ↦ (t.cohomology i).obj X).triangEnvelope X := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hX
  have := ha
  have := hb
  have : t.IsLE X (a + (b - a).toNat) := t.isLE_of_le X b _
  exact prop_of_iso _ (asIso ((t.truncLEι (a + (b - a).toNat)).app X))
    (triangEnvelopeIter_le_triangEnvelope _ _ _
      (t.triangEnvelopeIter_cohomology_truncLE X a (b - a).toNat))

/-- **Lemma 2.5** (`lem:bounded_t_structure_finitely_built_by_cohomology`): an object `X` which is
bounded for a t-structure is finitely built by the direct sum of its cohomology objects, that is, it
belongs to the smallest thick subcategory which contains this direct sum.

Source statement: "Let $\mathcal{T}$ be a triangulated category equipped with a bounded
$t$-structure $\tau$. Denote by $H^n_\tau$ the $n$-th cohomology functor with respect to $\tau$.
Then any object $E$ in $\mathcal{T}$ is finitely built by $\oplus_{n\in \mathbb{Z}} H^n_\tau (E)$."

The t-structure need not be bounded, only the object `X`; for a bounded t-structure every object is.
The direct sum is any colimit cofan `c`; it exists because only finitely many cohomology objects of
a bounded object are nonzero
(`CategoryTheory.Triangulated.TStructure.isZero_cohomology_obj_of_isGE`,
`CategoryTheory.Triangulated.TStructure.isZero_cohomology_obj_of_isLE`). -/
@[paper GVLMRP25 "lem:bounded_t_structure_finitely_built_by_cohomology"]
theorem triangEnvelope_singleton_cohomology {X : C} (hX : t.bounded X)
    {c : Cofan fun i : ℤ ↦ (t.cohomology i).obj X} (hc : IsColimit c) :
    (ObjectProperty.singleton c.pt).triangEnvelope X := by
  classical
  refine (triangEnvelope_le_iff _).2 ?_ X (t.triangEnvelope_cohomology hX)
  rintro _ ⟨i⟩
  refine prop_of_retract _ ⟨c.inj i, Cofan.IsColimit.desc hc fun j ↦
    if h : j = i then eqToHom (by rw [h]) else 0, ?_⟩ (le_triangEnvelope _ _ (by simp))
  simp

end CategoryTheory.Triangulated.TStructure
