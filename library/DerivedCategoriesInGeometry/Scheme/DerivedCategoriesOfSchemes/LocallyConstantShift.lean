/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DisjointOpenCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift.Defs
public import Preliminaries.Tags.Attribute

/-!
# The shift of a sheaf by a locally constant function

Let $\mathcal{L}$ be a sheaf of modules on a scheme $Z$ and $\varsigma$ a locally constant function
on $Z$ with integer values. The complex $\mathcal{L}[\varsigma]$ has zero differentials, and its
term in degree $-i$ is the submodule of $\mathcal{L}$ of the sections with support in the open and
closed subset $\varsigma^{-1}(i)$. Its restriction to $\varsigma^{-1}(i)$ is the restriction of
$\mathcal{L}[i]$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso`: the
  restriction to a level set.
* `AlgebraicGeometry.Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq`: the case of a
  constant function.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback

universe u

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- A complex with only one nonzero term is that term placed in its degree. -/
theorem nonempty_iso_single {J : Type*} [DecidableEq J] {c : ComplexShape J}
    (K : HomologicalComplex C c) (j : J) (h : ∀ i, i ≠ j → IsZero (K.X i)) (hc : ¬ c.Rel j j) :
    Nonempty (K ≅ (single C c j).obj (K.X j)) := by
  let φ : K ⟶ (single C c j).obj (K.X j) := mkHomToSingle (𝟙 _) fun i hi ↦
    (h i fun e ↦ hc (e ▸ hi)).eq_of_src _ _
  have (i : J) : IsIso (φ.f i) := by
    by_cases hi : i = j
    · subst hi
      rw [mkHomToSingle_f]
      infer_instance
    · exact ⟨0, (h i hi).eq_of_src _ _, (isZero_single_obj_X c j _ i hi).eq_of_src _ _⟩
  have := Hom.isIso_of_components φ
  exact ⟨asIso φ⟩

end HomologicalComplex

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 100000] HasDerivedCategory.standard

variable {Z : Scheme.{u}} (L : Z.Modules) (s : LocallyConstant Z ℤ)

/-- A point `z` lies in $\varsigma^{-1}(i)$ exactly if $\varsigma(z) = i$. -/
@[simp]
theorem mem_levelSet {i : ℤ} {z : Z} : z ∈ levelSet s i ↔ s z = i := Iff.rfl

/-- The sets $\varsigma^{-1}(i)$ and $\varsigma^{-1}(j)$ are disjoint for $i \ne j$. -/
theorem disjoint_levelSet {i j : ℤ} (h : i ≠ j) :
    Disjoint (levelSet s i : Set Z) (levelSet s j) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)

/-- **Notation 3.5 (restriction to a level set)**.

Source statement: "For every integer $i$, the derived pullbacks of $\mathcal{L}[\varsigma]$ and
$\mathcal{L}[i]$ along the inclusion of the open subscheme $\varsigma^{-1}(i)$ into $Z$ are equal."

The restriction of $\mathcal{L}[\varsigma]$ to $\varsigma^{-1}(i)$ is the shift by $i$ of the
restriction of $\mathcal{L}$.  The equality of derived pullbacks is an isomorphism in
$D(\varsigma^{-1}(i))$; for $\mathcal{L}[i]$ it is `derivedPullbackSingleShiftIso`. -/
@[paper Lan26n "3.5" "(restriction to a level set)"]
theorem nonempty_derivedPullback_locallyConstantShift_iso (i : ℤ) :
    Nonempty ((derivedPullback (levelSet s i).ι).obj (locallyConstantShift L s) ≅
      ((DerivedCategory.singleFunctor _ 0).obj ((restrictFunctor (levelSet s i).ι).obj L))⟦i⟧) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = -n := ⟨-i, by simp⟩
  let r := restrictFunctor (levelSet s (-n)).ι
  let K := (r.mapHomologicalComplex (ComplexShape.up ℤ)).obj (locallyConstantShiftComplex L s)
  obtain ⟨e⟩ := K.nonempty_iso_single n (fun j hj ↦
    isZero_restrict_pushforward_of_disjoint_range _ _
      (by simpa using disjoint_levelSet s (by simpa using hj.symm)) _) (by simp)
  have : IsIso (restrictAdjunction (levelSet s (-n)).ι).counit := inferInstance
  let e₁ : K.X n ≅ r.obj L := (asIso (restrictAdjunction (levelSet s (-n)).ι).counit).app (r.obj L)
  let e₂ : (derivedPullback (levelSet s (-n)).ι).obj (locallyConstantShift L s) ≅
      r.mapDerivedCategory.obj (locallyConstantShift L s) :=
    (derivedPullbackIsoMapDerivedCategoryRestrict (levelSet s (-n)).ι).app _
  let e₃ : r.mapDerivedCategory.obj (locallyConstantShift L s) ≅ DerivedCategory.Q.obj K :=
    r.mapDerivedCategoryFactors.app (locallyConstantShiftComplex L s)
  let e₄ : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor _ n).obj (K.X n) :=
    DerivedCategory.Q.mapIso e ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ n).symm.app (K.X n)
  exact ⟨e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ (DerivedCategory.singleFunctor _ n).mapIso e₁ ≪≫
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by lia)).app (r.obj L)).symm⟩

/-- The restriction of $\mathcal{L}[i]$ to an open subscheme. -/
def derivedPullbackSingleShiftIso (U : Z.Opens) (i : ℤ) :
    (derivedPullback U.ι).obj (((DerivedCategory.singleFunctor _ 0).obj L)⟦i⟧) ≅
      ((DerivedCategory.singleFunctor _ 0).obj ((restrictFunctor U.ι).obj L))⟦i⟧ :=
  (derivedPullbackIsoMapDerivedCategoryRestrict U.ι).app _ ≪≫
    ((restrictFunctor U.ι).mapDerivedCategory.commShiftIso i).app _ ≪≫
    (shiftFunctor _ i).mapIso
      (((restrictFunctor U.ι).mapDerivedCategorySingleFunctor 0).app L)

/-- **Notation 3.5 (constant function)**.

Source statement: "In particular, if $\varsigma$ is constant with value $i$, then
$\mathcal{L}[\varsigma] = \mathcal{L}[i]$."

If $\varsigma$ is constant with value $i$, then
$\mathcal{L}[\varsigma] \cong \mathcal{L}[i]$.  The equality is an isomorphism in $D(Z)$. -/
@[paper Lan26n "3.5" "(constant function)"]
theorem nonempty_locallyConstantShift_iso_of_forall_eq {i : ℤ} (h : ∀ z, s z = i) :
    Nonempty (locallyConstantShift L s ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦i⟧) :=
  nonempty_iso_of_forall_derivedPullback_iso (I := Unit) (fun _ ↦ (levelSet s i).ι)
    (fun x ↦ ⟨(), ⟨x, h x⟩, rfl⟩) (fun _ _ h ↦ (h rfl).elim) fun _ ↦
      ⟨(nonempty_derivedPullback_locallyConstantShift_iso L s i).some ≪≫
        (derivedPullbackSingleShiftIso L _ i).symm⟩

end AlgebraicGeometry.Scheme.Modules
