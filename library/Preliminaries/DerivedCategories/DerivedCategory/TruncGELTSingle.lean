/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TruncGELTSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology

/-!
# The cohomology of a truncation

The canonical maps `τ^{<c} X ⟶ X ⟶ τ^{≥c} X` are isomorphisms on `Hⁱ` for `i < c` and for `c ≤ i`.
Hence `τ^{≥q} τ^{<q+1} X` is `H^q(X)` placed in degree `q`, naturally in `X`.  All statements are
given on `D(C)` and on `D⁺(C)`.

## Main definitions

* `DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor`: the isomorphism
  `τ^{≥q} τ^{<q+1} ≅ H^q(-)[-q]` of functors on `D(C)`.
* `DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor`: the same on `D⁺(C)`.
* `DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq`: the isomorphism
  `H^{p+q}(Φ(M[-q])) ≅ H^p(Φ(M[0]))` for a functor `Φ : D⁺(A) ⥤ D⁺(B)` that commutes with the shift.

## Main results

* `DerivedCategory.isIso_homologyMap_truncLTι_app`,
  `DerivedCategory.isIso_homologyMap_truncLEι_app`,
  `DerivedCategory.isIso_homologyMap_truncGEπ_app`: the canonical maps are isomorphisms on
  cohomology in the degrees that the truncation keeps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v v' u u'

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The map `τ^{<c} X ⟶ X` is an isomorphism on `Hⁱ` for `i < c`. -/
lemma isIso_homologyMap_truncLTι_app (c i : ℤ) (hi : i < c) (X : DerivedCategory C) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncLTι c).app X)) :=
  isIso_homologyMap_mor₁_of_isGE₃ _ (TStructure.t.triangleLTGE_distinguished c X) i c
    (inferInstanceAs (TStructure.t.IsGE _ c)) hi

/-- The map `τ^{≤c} X ⟶ X` is an isomorphism on `Hⁱ` for `i ≤ c`. -/
lemma isIso_homologyMap_truncLEι_app (c i : ℤ) (hi : i ≤ c) (X : DerivedCategory C) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncLEι c).app X)) :=
  isIso_homologyMap_truncLTι_app (c + 1) i (by lia) X

/-- The map `X ⟶ τ^{≥c} X` is an isomorphism on `Hⁱ` for `c ≤ i`. -/
lemma isIso_homologyMap_truncGEπ_app (c i : ℤ) (hi : c ≤ i) (X : DerivedCategory C) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ c).app X)) :=
  isIso_homologyMap_mor₂_of_isLE₁ _ (TStructure.t.triangleLTGE_distinguished c X) i (c - 1)
    (inferInstanceAs (TStructure.t.IsLE _ (c - 1))) (by lia)

/-- The isomorphism `Hⁱ(τ^{<c} X) ≅ Hⁱ(X)` for `i < c`, natural in `X`. -/
def truncLTCompHomologyFunctorIso (c i : ℤ) (hi : i < c) :
    TStructure.t.truncLT c ⋙ homologyFunctor C i ≅ homologyFunctor C i :=
  haveI : ∀ X : DerivedCategory C, IsIso ((Functor.whiskerRight (TStructure.t.truncLTι c)
      (homologyFunctor C i)).app X) := isIso_homologyMap_truncLTι_app c i hi
  haveI := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (TStructure.t.truncLTι c) (homologyFunctor C i))
  asIso (Functor.whiskerRight (TStructure.t.truncLTι c) (homologyFunctor C i)) ≪≫
    (homologyFunctor C i).leftUnitor

/-- The isomorphism `Hⁱ(X) ≅ Hⁱ(τ^{≥c} X)` for `c ≤ i`, natural in `X`. -/
def truncGECompHomologyFunctorIso (c i : ℤ) (hi : c ≤ i) :
    homologyFunctor C i ≅ TStructure.t.truncGE c ⋙ homologyFunctor C i :=
  haveI : ∀ X : DerivedCategory C, IsIso ((Functor.whiskerRight (TStructure.t.truncGEπ c)
      (homologyFunctor C i)).app X) := isIso_homologyMap_truncGEπ_app c i hi
  haveI := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (TStructure.t.truncGEπ c) (homologyFunctor C i))
  (homologyFunctor C i).leftUnitor.symm ≪≫
    asIso (Functor.whiskerRight (TStructure.t.truncGEπ c) (homologyFunctor C i))

/-- The isomorphism `H^q(τ^{≥q} τ^{<q+1} X) ≅ H^q(X)`, natural in `X`. -/
def truncGELTCompHomologyFunctorIso (q : ℤ) :
    TStructure.t.truncGELT q (q + 1) ⋙ homologyFunctor C q ≅ homologyFunctor C q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (truncGECompHomologyFunctorIso q q le_rfl).symm ≪≫
      truncLTCompHomologyFunctorIso (q + 1) q (by omega)

/-- The isomorphism `τ^{≥q} τ^{<q+1} X ≅ H^q(X)[-q]`, natural in `X`. -/
def truncGELTIsoHomologyFunctorCompSingleFunctor (q : ℤ) :
    TStructure.t.truncGELT q (q + 1) ≅ homologyFunctor C q ⋙ singleFunctor C q := by
  have hG : ∀ X : DerivedCategory C,
      (singleFunctor C q).essImage ((TStructure.t.truncGELT q (q + 1)).obj X) := by
    intro X
    have : ((TStructure.t.truncGELT q (q + 1)).obj X).IsLE q := by
      have h : TStructure.t.IsLE ((TStructure.t.truncGELT q (q + 1)).obj X) (q + 1 - 1) :=
        inferInstance
      simpa using h
    obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
      ((TStructure.t.truncGELT q (q + 1)).obj X) q
    exact ⟨Y, ⟨e.symm⟩⟩
  let L := Functor.essImage.liftFunctor (TStructure.t.truncGELT q (q + 1)) (singleFunctor C q) hG
  let e₁ : L ⋙ singleFunctor C q ≅ TStructure.t.truncGELT q (q + 1) :=
    Functor.essImage.liftFunctorCompIso _ _ hG
  let e₂ : L ≅ homologyFunctor C q :=
    L.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft L (singleFunctorCompHomologyFunctorIso C q).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e₁ (homologyFunctor C q) ≪≫
            truncGELTCompHomologyFunctorIso q
  exact e₁.symm ≪≫ Functor.isoWhiskerRight e₂ (singleFunctor C q)

namespace Plus

/-- The functor `M ↦ M[-q]` from `C` to `D⁺(C)` is faithful. -/
instance (q : ℤ) : (singleFunctor C q).Faithful :=
  haveI : (singleFunctor C q ⋙ Plus.ι).Faithful :=
    inferInstanceAs (DerivedCategory.singleFunctor C q).Faithful
  Functor.Faithful.of_comp _ Plus.ι

/-- The functor `M ↦ M[-q]` from `C` to `D⁺(C)` is full. -/
instance (q : ℤ) : (singleFunctor C q).Full :=
  haveI : (singleFunctor C q ⋙ Plus.ι).Full :=
    inferInstanceAs (DerivedCategory.singleFunctor C q).Full
  Functor.Full.of_comp_faithful _ Plus.ι

/-- The isomorphism `H^q(M[-q]) ≅ M` on `D⁺(C)`, natural in `M`. -/
def singleFunctorCompHomologyFunctorIso (q : ℤ) :
    singleFunctor C q ⋙ homologyFunctor C q ≅ 𝟭 C :=
  DerivedCategory.singleFunctorCompHomologyFunctorIso C q

/-- The map `τ^{<c} X ⟶ X` of `D⁺(C)` is an isomorphism on `Hⁱ` for `i < c`. -/
lemma isIso_homologyMap_truncLTι_app (c i : ℤ) (hi : i < c) (X : Plus C) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncLTι c).app X)) :=
  (homologyFunctor C 0).isIso_shift_map_mor₁ _ (TStructure.t.triangleLTGE_distinguished c X) i
    (isZero_homology_of_isGE _ c i hi) (isZero_homology_of_isGE _ c (i - 1) (by lia))

/-- The map `X ⟶ τ^{≥c} X` of `D⁺(C)` is an isomorphism on `Hⁱ` for `c ≤ i`. -/
lemma isIso_homologyMap_truncGEπ_app (c i : ℤ) (hi : c ≤ i) (X : Plus C) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ c).app X)) :=
  (homologyFunctor C 0).isIso_shift_map_mor₂ _ (TStructure.t.triangleLTGE_distinguished c X) i
    (isZero_homology_of_isLE _ (c - 1) i (by lia))
    (isZero_homology_of_isLE _ (c - 1) (i + 1) (by lia))

/-- The isomorphism `Hⁱ(τ^{<c} X) ≅ Hⁱ(X)` for `i < c`, natural in `X` in `D⁺(C)`. -/
def truncLTCompHomologyFunctorIso (c i : ℤ) (hi : i < c) :
    TStructure.t.truncLT c ⋙ homologyFunctor C i ≅ homologyFunctor C i :=
  haveI : ∀ X : Plus C, IsIso ((Functor.whiskerRight (TStructure.t.truncLTι c)
      (homologyFunctor C i)).app X) := isIso_homologyMap_truncLTι_app c i hi
  haveI := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (TStructure.t.truncLTι c) (homologyFunctor C i))
  asIso (Functor.whiskerRight (TStructure.t.truncLTι c) (homologyFunctor C i)) ≪≫
    (homologyFunctor C i).leftUnitor

/-- The isomorphism `Hⁱ(X) ≅ Hⁱ(τ^{≥c} X)` for `c ≤ i`, natural in `X` in `D⁺(C)`. -/
def truncGECompHomologyFunctorIso (c i : ℤ) (hi : c ≤ i) :
    homologyFunctor C i ≅ TStructure.t.truncGE c ⋙ homologyFunctor C i :=
  haveI : ∀ X : Plus C, IsIso ((Functor.whiskerRight (TStructure.t.truncGEπ c)
      (homologyFunctor C i)).app X) := isIso_homologyMap_truncGEπ_app c i hi
  haveI := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (TStructure.t.truncGEπ c) (homologyFunctor C i))
  (homologyFunctor C i).leftUnitor.symm ≪≫
    asIso (Functor.whiskerRight (TStructure.t.truncGEπ c) (homologyFunctor C i))

/-- The isomorphism `H^q(τ^{≥q} τ^{<q+1} X) ≅ H^q(X)`, natural in `X` in `D⁺(C)`. -/
def truncGELTCompHomologyFunctorIso (q : ℤ) :
    TStructure.t.truncGELT q (q + 1) ⋙ homologyFunctor C q ≅ homologyFunctor C q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (truncGECompHomologyFunctorIso q q le_rfl).symm ≪≫
      truncLTCompHomologyFunctorIso (q + 1) q (by omega)

/-- The isomorphism `τ^{≥q} τ^{<q+1} X ≅ H^q(X)[-q]`, natural in `X` in `D⁺(C)`. -/
def truncGELTIsoHomologyFunctorCompSingleFunctor (q : ℤ) :
    TStructure.t.truncGELT q (q + 1) ≅ homologyFunctor C q ⋙ singleFunctor C q := by
  have hG : ∀ X : Plus C,
      (singleFunctor C q).essImage ((TStructure.t.truncGELT q (q + 1)).obj X) := by
    intro X
    have : ((TStructure.t.truncGELT q (q + 1)).obj X).IsLE q := by
      have h : TStructure.t.IsLE ((TStructure.t.truncGELT q (q + 1)).obj X) (q + 1 - 1) :=
        inferInstance
      simpa using h
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (Plus.ι.obj ((TStructure.t.truncGELT q (q + 1)).obj X)) q
    exact ⟨Y, ⟨Plus.ι.preimageIso e.symm⟩⟩
  let L := Functor.essImage.liftFunctor (TStructure.t.truncGELT q (q + 1)) (singleFunctor C q) hG
  let e₁ : L ⋙ singleFunctor C q ≅ TStructure.t.truncGELT q (q + 1) :=
    Functor.essImage.liftFunctorCompIso _ _ hG
  let e₂ : L ≅ homologyFunctor C q :=
    L.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft L (singleFunctorCompHomologyFunctorIso q).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e₁ (homologyFunctor C q) ≪≫
            truncGELTCompHomologyFunctorIso q
  exact e₁.symm ≪≫ Functor.isoWhiskerRight e₂ (singleFunctor C q)

section Shift

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

/-- Let `Φ : D⁺(A) ⥤ D⁺(B)` be a functor that commutes with the shift and `p + q = r`.  This is the
isomorphism `H^r(Φ(M[-q])) ≅ H^p(Φ(M[0]))`, natural in `M`. -/
def singleFunctorCompHomologyFunctorShiftIsoOfEq (Φ : Plus A ⥤ Plus B) [Φ.CommShift ℤ]
    (p q r : ℤ) (hr : p + q = r) :
    singleFunctor A q ⋙ Φ ⋙ homologyFunctor B r ≅
      singleFunctor A 0 ⋙ Φ ⋙ homologyFunctor B p :=
  Functor.isoWhiskerRight ((singleFunctors A).shiftIso (-q) q 0 (by omega)).symm
      (Φ ⋙ homologyFunctor B r) ≪≫
    Functor.isoWhiskerLeft (singleFunctor A 0)
      (Functor.isoWhiskerRight (Φ.commShiftIso (-q)) (homologyFunctor B r)) ≪≫
      Functor.isoWhiskerLeft (singleFunctor A 0) (Functor.isoWhiskerLeft Φ
        ((homologyFunctor B 0).shiftIso (-q) r p (by omega)))

/-- The isomorphism `H^{p+q}(Φ(M[-q])) ≅ H^p(Φ(M[0]))`, natural in `M`. -/
def singleFunctorCompHomologyFunctorShiftIso (Φ : Plus A ⥤ Plus B) [Φ.CommShift ℤ] (p q : ℤ) :
    singleFunctor A q ⋙ Φ ⋙ homologyFunctor B (p + q) ≅
      singleFunctor A 0 ⋙ Φ ⋙ homologyFunctor B p :=
  singleFunctorCompHomologyFunctorShiftIsoOfEq Φ p q (p + q) rfl

end Shift

end Plus

end DerivedCategory

end
