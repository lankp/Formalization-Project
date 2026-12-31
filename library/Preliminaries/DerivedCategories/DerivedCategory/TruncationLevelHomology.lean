/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TruncationLevelHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.Tags.StacksAttribute

/-!
# Comparing two truncations of an object

For `a ≤ b` and an object `X` with a t-structure there are distinguished triangles

`τ^{<b} τ^{≥a} X ⟶ τ^{≥a} X ⟶ τ^{≥b} X ⟶` and `τ^{<a} X ⟶ τ^{<b} X ⟶ τ^{≥a} τ^{<b} X ⟶`.

In a derived category and for `b = a + 1`, the object `τ^{≥a} τ^{<b} X` is `H^a(X)` placed in
degree `a`.

## Main results

* `DCAG.TruncationLevel.exists_distTriang_truncGE`: the first triangle.  The second is Mathlib's
  `CategoryTheory.Triangulated.TStructure.triangleLTLTGELT_distinguished`.
* `DCAG.TruncationLevel.nonempty_iso_singleFunctor_truncLTGE`: the isomorphism
  `τ^{<a+1} τ^{≥a} X ≅ H^a(X)[-a]`.
* `DerivedCategory.exists_truncLESucc_triangle`, `DerivedCategory.exists_truncGESucc_triangle`: the
  triangles for two successive truncations.
* `CategoryTheory.Triangulated.TStructure.prop_of_prop_truncGELT`: a property closed under
  extensions holds for a bounded object if it holds for all `τ^{≥q} τ^{<q+1} X`.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 08J5](https://stacks.math.columbia.edu/tag/08J5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

universe w v u

section TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- For `a ≤ b` the canonical map `τ^{≥a} X ⟶ τ^{≥b} X` is the second map of a distinguished
triangle with first object `τ^{<b} τ^{≥a} X`. -/
theorem DCAG.TruncationLevel.exists_distTriang_truncGE (t : TStructure C) (a b : ℤ) (hab : a ≤ b)
    (X : C) : ∃ δ, Triangle.mk ((t.truncLTι b).app ((t.truncGE a).obj X))
      ((t.natTransTruncGEOfLE a b hab).app X) δ ∈ distTriang C := by
  have := t.isIso_truncGE_map_truncGEπ_app b a hab X
  have : t.IsGE ((t.truncGE b).obj ((t.truncGE a).obj X)) a := t.isGE_of_ge _ a b hab
  let e := asIso ((t.truncGE b).map ((t.truncGEπ a).app X))
  exact exists_distinguished_of_iso _ _ _ (t.triangleLTGE_distinguished b ((t.truncGE a).obj X))
    (Iso.refl _) (Iso.refl _) e
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((t.from_truncGE_obj_ext ((t.π_natTransTruncGEOfLE_app_assoc a b hab X _).trans
      (t.truncGEπ_naturality b _))).trans (Category.id_comp _).symm)

namespace CategoryTheory.Triangulated.TStructure

variable (t : TStructure C)

/-- For `q < b` the objects `τ^{≥q} τ^{<q+1} τ^{<b} X` and `τ^{≥q} τ^{<q+1} X` are isomorphic. -/
private def truncGELTTruncLTIso (X : C) (q b : ℤ) (h : q + 1 ≤ b) :
    (t.truncGELT q (q + 1)).obj ((t.truncLT b).obj X) ≅ (t.truncGELT q (q + 1)).obj X :=
  have := t.isIso_truncLT_map_truncLTι_app (q + 1) b h X
  (t.truncGE q).mapIso (asIso ((t.truncLT (q + 1)).map ((t.truncLTι b).app X)))

/-- For `X` in degrees `≤ b` the objects `τ^{≥b} τ^{<b+1} X` and `τ^{≥b} X` are isomorphic. -/
private def truncGELTIsoTruncGE (X : C) (b : ℤ) [t.IsLE X b] :
    (t.truncGELT b (b + 1)).obj X ≅ (t.truncGE b).obj X :=
  have := (t.isLE_iff_isIso_truncLTι_app b (b + 1) rfl X).1 inferInstance
  (t.truncGE b).mapIso (asIso ((t.truncLTι (b + 1)).app X))

/-- Let `P` be a property of objects closed under isomorphisms and extensions and `X` an object in
degrees `[a, a + n]`.  If `P` holds for `τ^{≥q} τ^{<q+1} X` for all `q` in `[a, a + n]`, then it
holds for `X`. -/
theorem prop_of_prop_truncGELT (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₂] (a : ℤ) (n : ℕ) (X : C) (hGE : t.IsGE X a) (hLE : t.IsLE X (a + n))
    (h : ∀ q, a ≤ q → q ≤ a + n → P ((t.truncGELT q (q + 1)).obj X)) : P X := by
  induction n generalizing X with
  | zero =>
    have : t.IsLE X a := by simpa using hLE
    exact P.prop_of_iso (t.truncGELTIsoTruncGE X a ≪≫ (asIso ((t.truncGEπ a).app X)).symm)
      (h a le_rfl (by simp))
  | succ n ih =>
    obtain ⟨b, hb⟩ : ∃ b, b = a + n + 1 := ⟨_, rfl⟩
    have : t.IsLE X b := by simpa [hb, add_assoc] using hLE
    refine P.ext_of_isTriangulatedClosed₂ _ (t.triangleLTGE_distinguished b X) ?_
      (P.prop_of_iso (t.truncGELTIsoTruncGE X b) (h b (by lia) (by push_cast; lia)))
    exact ih _ (inferInstanceAs (t.IsGE ((t.truncLT b).obj X) a))
      (t.isLE_truncLT_obj X b (a + n) (by lia)) fun q hq hq' ↦
      P.prop_of_iso (t.truncGELTTruncLTIso X q b (by lia)).symm (h q hq (by push_cast; lia))

end CategoryTheory.Triangulated.TStructure

end TStructure

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The truncation `τ^{<a+1} τ^{≥a} X` is isomorphic to `H^a(X)` placed in degree `a`. -/
theorem DCAG.TruncationLevel.nonempty_iso_singleFunctor_truncLTGE (a : ℤ) (X : DerivedCategory A) :
    Nonempty ((DerivedCategory.TStructure.t.truncLTGE a (a + 1)).obj X ≅
      (DerivedCategory.singleFunctor A a).obj ((DerivedCategory.homologyFunctor A a).obj X)) :=
  ⟨((DerivedCategory.TStructure.t.truncGELTIsoLTGE a (a + 1)).app X).symm ≪≫
    (DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor a).app X⟩

namespace DerivedCategory

/-- There is a distinguished triangle `τ^{≤a} E ⟶ τ^{≤a+1} E ⟶ H^{a+1}(E)[-a-1] ⟶ (τ^{≤a} E)[1]`
whose first map is the canonical one.

This is the second triangle of [Stacks, Tag 08J5] for the truncations of the t-structure. -/
theorem exists_truncLESucc_triangle (E : DerivedCategory A) (a : ℤ) :
    ∃ (g : (TStructure.t.truncLE (a + 1)).obj E ⟶
        (singleFunctor A (a + 1)).obj ((homologyFunctor A (a + 1)).obj E))
      (δ : (singleFunctor A (a + 1)).obj ((homologyFunctor A (a + 1)).obj E) ⟶
        ((TStructure.t.truncLE a).obj E)⟦(1 : ℤ)⟧),
      Triangle.mk ((TStructure.t.natTransTruncLEOfLE a (a + 1) (by lia)).app E) g δ ∈
        distTriang (DerivedCategory A) := by
  let T := (TStructure.t.triangleLTLTGELT (a + 1) (a + 1 + 1) (by lia)).obj E
  let e : T.obj₃ ≅ _ := (truncGELTIsoHomologyFunctorCompSingleFunctor (a + 1)).app E
  exact ⟨T.mor₂ ≫ e.hom, exists_distinguished_of_iso T.mor₁ (T.mor₂ ≫ e.hom) T
    (TStructure.t.triangleLTLTGELT_distinguished (a + 1) (a + 1 + 1) (by lia) E) (Iso.refl _)
    (Iso.refl _) e.symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.assoc _ _ _).trans ((congrArg (T.mor₂ ≫ ·) e.hom_inv_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))⟩

/-- There is a distinguished triangle `H^a(E)[-a] ⟶ τ^{≥a} E ⟶ τ^{≥a+1} E ⟶ (H^a(E)[-a])[1]`
whose second map is the canonical one.

This is the third triangle of [Stacks, Tag 08J5] for the truncations of the t-structure. -/
theorem exists_truncGESucc_triangle (E : DerivedCategory A) (a : ℤ) :
    ∃ (f : (singleFunctor A a).obj ((homologyFunctor A a).obj E) ⟶
        (TStructure.t.truncGE a).obj E)
      (δ : (TStructure.t.truncGE (a + 1)).obj E ⟶
        ((singleFunctor A a).obj ((homologyFunctor A a).obj E))⟦(1 : ℤ)⟧),
      Triangle.mk f ((TStructure.t.natTransTruncGEOfLE a (a + 1) (by lia)).app E) δ ∈
        distTriang (DerivedCategory A) := by
  obtain ⟨δ, hT⟩ := DCAG.TruncationLevel.exists_distTriang_truncGE TStructure.t a (a + 1)
    (by lia) E
  obtain ⟨e⟩ := DCAG.TruncationLevel.nonempty_iso_singleFunctor_truncLTGE a E
  exact ⟨e.inv ≫ (TStructure.t.truncLTι (a + 1)).app _, exists_distinguished_of_iso _ _ _ hT e.symm
    (Iso.refl _) (Iso.refl _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)⟩

end DerivedCategory

end
