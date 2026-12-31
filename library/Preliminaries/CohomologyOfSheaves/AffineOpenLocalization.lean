/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineOpenLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion

/-!
# Pseudo-coherence and restriction to a smaller open subscheme

Let `W ≤ A` be open subschemes of a scheme `X`. Restriction to `W` agrees with restriction to `A`
followed by restriction to `W` as an open subscheme of `A`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictFunctorOfLEIso` and
  `AlgebraicGeometry.Scheme.Modules.derivedRestrictOfLEObjIso`: this comparison for modules and on
  derived categories.

## Main results

* `AlgebraicGeometry.exists_fin_basicOpen_le_cover`: an affine open subscheme of an affine scheme
  `X` is covered by finitely many standard opens of `X`.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_isoOfLE`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- An affine open subscheme `A` of an affine scheme `X` is covered by finitely many standard opens
of `X` contained in `A`. -/
theorem exists_fin_basicOpen_le_cover {X : Scheme.{u}} [IsAffine X] (A : X.Opens)
    [IsAffine A.toScheme] :
    ∃ (N : ℕ) (b : Fin N → Γ(X, ⊤)), (∀ j, X.basicOpen (b j) ≤ A) ∧
      (⨆ j, A.ι ⁻¹ᵁ X.basicOpen (b j)) = ⊤ := by
  have hcover : (Set.univ : Set A.toScheme) ⊆
      ⋃ b : {b : Γ(X, ⊤) // X.basicOpen b ≤ A}, (A.ι ⁻¹ᵁ X.basicOpen b.1).1 := by
    intro x _
    obtain ⟨b, hbA, hxb⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := A) x (Opens.mem_top _)
    exact Set.mem_iUnion.2 ⟨⟨b, hbA⟩, hxb⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : {b : Γ(X, ⊤) // X.basicOpen b ≤ A} ↦ (A.ι ⁻¹ᵁ X.basicOpen b.1).1)
    (fun b ↦ (A.ι ⁻¹ᵁ X.basicOpen b.1).2) hcover
  refine ⟨t.card, fun j ↦ (t.equivFin.symm j).1.1, fun j ↦ (t.equivFin.symm j).1.2, ?_⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨i, hi⟩, by simpa using hx⟩

namespace Scheme.Modules

/-- Pushforward along an isomorphism of schemes is restriction along its inverse. -/
def pushforwardIsoRestrictInv {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k] :
    pushforward k ≅ restrictFunctor (inv k) :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (pushforward k) (restrictFunctorCompInvIso k).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorAdjCounitIso k) (restrictFunctor (inv k)) ≪≫
    Functor.leftUnitor _

/-- Restriction along an isomorphism `k` of schemes, followed by pushforward along `k`, is the
identity. -/
def restrictFunctorCompPushforwardIso {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k] :
    restrictFunctor k ⋙ pushforward k ≅ 𝟭 Z.Modules :=
  Functor.isoWhiskerLeft (restrictFunctor k) (pushforwardIsoRestrictInv k) ≪≫
    restrictFunctorCompInvIso k

/-- For open subschemes `W ≤ A` of `X`, restriction to `A`, then to `ι_A⁻¹W`, followed by
pushforward along the isomorphism `ι_A⁻¹W ≅ W`, is restriction to `W`. -/
def restrictFunctorOfLEIso {X : Scheme.{u}} {A W : X.Opens} (h : W ≤ A) :
    restrictFunctor A.ι ⋙
        (restrictFunctor (A.ι ⁻¹ᵁ W).ι ⋙ pushforward (Scheme.Opens.isoOfLE h).hom) ≅
      restrictFunctor W.ι :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((restrictFunctorComp (A.ι ⁻¹ᵁ W).ι A.ι).symm ≪≫
      restrictFunctorCongr (Scheme.Opens.isoOfLE_hom_ι h).symm ≪≫
      restrictFunctorComp (Scheme.Opens.isoOfLE h).hom W.ι)
      (pushforward (Scheme.Opens.isoOfLE h).hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (restrictFunctor W.ι)
      (restrictFunctorCompPushforwardIso (Scheme.Opens.isoOfLE h).hom) ≪≫
    Functor.rightUnitor _

/-- The comparison `restrictFunctorOfLEIso` at an object of the derived category. -/
def derivedRestrictOfLEObjIso {X : Scheme.{u}} {A W : X.Opens} (h : W ≤ A)
    (E : DerivedCategory X.Modules) :
    (pushforward (Scheme.Opens.isoOfLE h).hom).mapDerivedCategory.obj
        ((restrictFunctor (A.ι ⁻¹ᵁ W).ι).mapDerivedCategory.obj
          ((restrictFunctor A.ι).mapDerivedCategory.obj E)) ≅
      (restrictFunctor W.ι).mapDerivedCategory.obj E :=
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (restrictFunctor (A.ι ⁻¹ᵁ W).ι)
      (pushforward (Scheme.Opens.isoOfLE h).hom)).symm.app
      ((restrictFunctor A.ι).mapDerivedCategory.obj E) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (restrictFunctorOfLEIso h)).app E

/-- Let `W ≤ A` be open subschemes of `X` and `l : W ⟶ Y` a closed immersion. If the derived
pushforward of `E|_W` along `l` is `m`-pseudo-coherent, then so is the derived pushforward of
`(E|_A)|_{ι_A⁻¹W}` along `ι_A⁻¹W ≅ W ⟶ Y`. -/
theorem isPseudoCoherentFromAfterPushforward_isoOfLE {X Y : Scheme.{u}} {A W : X.Opens}
    (h : W ≤ A) (l : W.toScheme ⟶ Y) [IsClosedImmersion l] (E : DerivedCategory X.Modules)
    (m : ℤ)
    (hl : IsPseudoCoherentFromAfterPushforward l
      ((restrictFunctor W.ι).mapDerivedCategory.obj E) m) :
    IsPseudoCoherentFromAfterPushforward ((Scheme.Opens.isoOfLE h).hom ≫ l)
      ((restrictFunctor (A.ι ⁻¹ᵁ W).ι).mapDerivedCategory.obj
        ((restrictFunctor A.ι).mapDerivedCategory.obj E)) m :=
  (isPseudoCoherentFromAfterPushforward_precomp_isIso_iff _ l _ m).2
    (hl.of_iso l (derivedRestrictOfLEObjIso h E).symm)

end Scheme.Modules

end AlgebraicGeometry

end
