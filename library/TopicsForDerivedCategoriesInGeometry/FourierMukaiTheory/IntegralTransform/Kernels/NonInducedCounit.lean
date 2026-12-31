/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.DiagonalSumCounit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.NonInducedUnit
public import TriangulatedCategories.Mates.AdjunctionUnitsBicategory

/-!
# Counits, automorphisms and mates that are not induced by morphisms of kernels

Let `X` be the algebraic space represented by a smooth proper curve over a field, `K` the kernel of
`𝟭 ⊕ [1]` and `Kʳ` that of `𝟭 ⊕ [-1]`.  A transformation `ζ : 𝟭 ⟶ [1]` of `D^b_coh(X)` that is not
induced by a morphism of kernels defines an adjunction `Φ_K ⊣ Φ_{Kʳ}` whose unit is not induced by
one (`FourierMukaiTheory/IntegralTransform/Kernels/NonInducedUnit.lean`, [GL26, Example-Claim C.4]).
Its counit is not induced by a morphism of kernels either, nor is the automorphism of `Φ_{Kʳ}` that
relates it to the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`. In particular the kernels
`K` and `Kʳ` do not determine the unit, the counit or the mates of an adjunction.

## Main results

* `DCAG.IntegralTransform.exists_adjunction_counit_ne`: the counit, with its components.
* `DCAG.IntegralTransform.exists_twist_ne`: the automorphism.
* `DCAG.IntegralTransform.exists_adjunctions_ne`: units, counits and mates depend on the
  adjunction.

## References

* [GL26] Example-Claim C.4 (`cmp:ex:unit`), Remark C.5 (`cmp:rem:enhanced`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace
open scoped CategoryTheory.Bicategory

namespace DCAG.IntegralTransform

open DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
-- The zero morphisms of `D^b_coh` are those of its preadditive structure, as in the lemmas on
-- additive functors.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [local instance] shiftFunctorSignedCommShift

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The twisted adjunction -/

section Twisted

variable {Y Z : AlgebraicSpaces B S hS} {f : Y ⟶ Z} (hf : IsProperHom f)
  {ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ)}
  [NatTrans.CommShift ζ ℤ]
  (hζ : ∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧, ζ ≠ (diagDbIso hf).inv ≫
    transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1) w ≫
      (diagShiftDbIso hf 1).hom)

/-- **The unit of the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]` is induced by a
morphism of kernels.** -/
theorem exists_transformHomBaseAdjunction_unit_eq :
    ∃ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
      (transformHomBaseAdjunction hf).unit = (transformHomDiagIso hf).inv ≫
        transformHom₂ (preservesDbCoh_diagKernel f hf)
          (preservesDbCoh_diagCompositeKernel hf 1 (-1)) u ≫
            (transformHomCompositeIso hf 1 (-1) (by simp)).hom :=
  ⟨_, Triang.Hom₂.ext (diagSumBaseAdjunction_unit hf)⟩

include hζ

/-- **If `ζ` is not induced by a morphism of kernels, neither is the counit of the twisted
adjunction.** -/
theorem transformHomAdjunction_counit_ne (v : diagCompositeKernel f (-1) 1 ⟶ diagKernel f) :
    (transformHomAdjunction hf ζ).counit ≠
      (transformHomCompositeIso hf (-1) 1 (by simp)).inv ≫
        transformHom₂ (preservesDbCoh_diagCompositeKernel hf (-1) 1)
          (preservesDbCoh_diagKernel f hf) v ≫ (transformHomDiagIso hf).hom :=
  fun h ↦ diagSumAdjunction_counit_ne hf hζ v (congr_arg Triang.Hom₂.τ h)

/-- **If `ζ` is not induced by a morphism of kernels, neither is the automorphism `τ`** of
`Φ_{Kʳ}`. -/
theorem transformHomAut_hom_ne
    (v : diagKernel f ⊞ (diagKernel f)⟦(-1 : ℤ)⟧ ⟶ diagKernel f ⊞ (diagKernel f)⟦(-1 : ℤ)⟧) :
    (transformHomAut hf ζ).hom ≠ transformHom₂ (preservesDbCoh_diagSum hf (-1))
      (preservesDbCoh_diagSum hf (-1)) v :=
  fun h ↦ diagSumAut_hom_ne hf hζ v (by rw [← transformHomAut_hom_τ, h, transformHom₂_τ])

/-- If `ζ` is not induced by a morphism of kernels, the twisted adjunction has another unit than the
direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`. -/
theorem transformHomBaseAdjunction_unit_ne :
    (transformHomBaseAdjunction hf).unit ≠ (transformHomAdjunction hf ζ).unit := by
  obtain ⟨u, hu⟩ := exists_transformHomBaseAdjunction_unit_eq hf
  exact fun h ↦ transformHomAdjunction_unit_ne hf hζ u (h.symm.trans hu)

end Twisted

/-! ### The counit and the automorphism in the 2-category of triangulated categories -/

section Bicategory

variable {T : Type*} [Bicategory T] {a b : T} {l : a ⟶ b} {r : b ⟶ a}
  {adj adj' : Bicategory.Adjunction l r}

private theorem unit_eq_of_counit_eq (h : adj.counit = adj'.counit) : adj.unit = adj'.unit := by
  have h' := (Bicategorical.counit_eq_iff adj adj' (Iso.refl _)).1 (by simpa using h.symm)
  simpa using ((Bicategorical.unit_eq_iff _ _ (Iso.refl _)).2 h').symm

private theorem unit_eq_of_conjugateEquiv_id_eq (h : Bicategory.conjugateEquiv adj adj' (𝟙 l) =
    Bicategory.conjugateEquiv adj adj (𝟙 l)) : adj.unit = adj'.unit := by
  have h' := Bicategorical.unit_comp_whiskerLeft_conjugateEquiv adj adj' (𝟙 _)
  rw [h, Bicategory.conjugateEquiv_id] at h'
  simpa using h'

end Bicategory

variable {k : Type u} [Field k] {P T : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) (q : T ⟶ P)
  [IsCurve k ((BigFppfOver.toScheme B S hS).map q ≫ p)]
  [Smooth ((BigFppfOver.toScheme B S hS).map q ≫ p)]
  [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map q ≫ p)] [IsIso p]

/-- **Remark C.5** (`cmp:rem:enhanced`), the counit. For the algebraic space `X` represented by a
smooth proper curve over a field there are a transformation `ζ : 𝟭 ⟶ [1]` of `D^b_coh(X)` that
commutes with the shifts and is not induced by a morphism of kernels, and an adjunction
`Φ_K ⊣ Φ_{Kʳ}` in `Triang` whose counit has the components `(1_A, -ζ_{A[-1]}, 0, 1_A)` under
`Φ_K Φ_{Kʳ} ≅ 𝟭 ⊕ [-1] ⊕ [1] ⊕ 𝟭`, such that neither its unit nor its counit is induced by a
morphism of kernels.

Source statement: "Additionally, the counit $\epsilon^\prime$ cannot be induced by a morphism of
kernels. Under $\Phi_K\Phi_{K^r}\cong\operatorname{id}\oplus[-1]\oplus[1]\oplus\operatorname{id}$,
its components are $\epsilon^\prime_A=(1_A,-(\zeta_p)_{A[-1]},0,1_A)$."

The components are given by composition with the inclusions of the four summands. The summands
`A⟦-1⟧⟦1⟧` and `A` are identified by the canonical isomorphism, which is the last component. -/
@[paper GL26 "cmp:rem:enhanced" "counit not induced by a morphism of kernels"]
theorem exists_adjunction_counit_ne :
    letI f := schemeSpaceMap (hS := hS) q
    letI hf : IsProperHom f := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
    letI D := (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory
    letI bF := diagSumBicone hf 1
    letI bG := diagSumBicone hf (-1)
    letI e := shiftFunctorCompIsoId D (-1 : ℤ) 1 (by simp)
    ∃ (ζ : 𝟭 D ⟶ shiftFunctor D (1 : ℤ)) (adj : Bicategory.Adjunction
        (transformHom (preservesDbCoh_diagSum hf 1))
        (transformHom (preservesDbCoh_diagSum hf (-1)))),
      NatTrans.CommShift ζ ℤ ∧
      (∀ w, ζ ≠ (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel f hf)
        (preservesDbCoh_diagKernel_shift f hf 1) w ≫ (diagShiftDbIso hf 1).hom) ∧
      (∀ A : D, bG.inl.app A ≫ bF.inl.app (bG.pt.obj A) ≫ adj.counit.τ.app A = 𝟙 A ∧
        bG.inr.app A ≫ bF.inl.app (bG.pt.obj A) ≫ adj.counit.τ.app A =
          -(ζ.app (A⟦(-1 : ℤ)⟧) ≫ e.hom.app A) ∧
        (bG.inl.app A)⟦(1 : ℤ)⟧' ≫ bF.inr.app (bG.pt.obj A) ≫ adj.counit.τ.app A = 0 ∧
        (bG.inr.app A)⟦(1 : ℤ)⟧' ≫ bF.inr.app (bG.pt.obj A) ≫ adj.counit.τ.app A =
          e.hom.app A) ∧
      (∀ u, adj.unit ≠ (transformHomDiagIso hf).inv ≫ transformHom₂
        (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagCompositeKernel hf 1 (-1)) u ≫
          (transformHomCompositeIso hf 1 (-1) (by simp)).hom) ∧
      ∀ v, adj.counit ≠ (transformHomCompositeIso hf (-1) 1 (by simp)).inv ≫ transformHom₂
        (preservesDbCoh_diagCompositeKernel hf (-1) 1) (preservesDbCoh_diagKernel f hf) v ≫
          (transformHomDiagIso hf).hom := by
  have hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
  obtain ⟨ζ, _, h⟩ := exists_natTrans_shift_one_ne p q
  exact ⟨ζ, transformHomAdjunction hf ζ, ‹_›, h, diagSumAdjunction_counit_components hf ζ,
    transformHomAdjunction_unit_ne hf h, transformHomAdjunction_counit_ne hf h⟩

/-- **Remark C.5** (`cmp:rem:enhanced`), the automorphism `τ`. For the algebraic space `X`
represented by a smooth proper curve over a field there are an adjunction `Φ_K ⊣ Φ_{Kʳ}` in
`Triang` and an automorphism `τ` of `Φ_{Kʳ}` such that the unit of the adjunction is induced by a
morphism of kernels, the unit of the adjunction twisted by `τ` ([GL26, Lemma C.1 (1)]) is not, and
`τ` is not. So having a unit induced by a morphism of kernels is not invariant under isomorphisms
of adjunctions.

Source statement: "In $\mathbf{Triang}$, the adjunctions defined by $(\eta,\epsilon)$ and
$(\eta^\prime,\epsilon^\prime)$ are isomorphic. Yet, the automorphism $\tau$ relating them is not
induced by a morphism of kernels."

That the unit $\eta$ is induced by a morphism of kernels, and the last sentence above, are stated in
the proof of Example-Claim C.4 (`cmp:ex:unit`). -/
@[paper GL26 "cmp:rem:enhanced" "automorphism not induced by a morphism of kernels"]
theorem exists_twist_ne :
    letI f := schemeSpaceMap (hS := hS) q
    letI hf : IsProperHom f := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
    letI induced := fun u ↦ (transformHomDiagIso hf).inv ≫ transformHom₂
      (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagCompositeKernel hf 1 (-1)) u ≫
        (transformHomCompositeIso hf 1 (-1) (by simp)).hom
    ∃ (adj : Bicategory.Adjunction (transformHom (preservesDbCoh_diagSum hf 1))
        (transformHom (preservesDbCoh_diagSum hf (-1))))
      (τ : transformHom (preservesDbCoh_diagSum hf (-1)) ≅
        transformHom (preservesDbCoh_diagSum hf (-1))),
      (∃ u, adj.unit = induced u) ∧ (∀ u, (Bicategorical.twist adj τ).unit ≠ induced u) ∧
        ∀ v, τ.hom ≠ transformHom₂ (preservesDbCoh_diagSum hf (-1))
          (preservesDbCoh_diagSum hf (-1)) v := by
  have hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
  obtain ⟨ζ, _, h⟩ := exists_natTrans_shift_one_ne p q
  exact ⟨transformHomBaseAdjunction hf, transformHomAut hf ζ,
    exists_transformHomBaseAdjunction_unit_eq hf,
    transformHomAdjunction_eq hf ζ ▸ transformHomAdjunction_unit_ne hf h,
    transformHomAut_hom_ne hf h⟩

/-- **Remark C.5** (`cmp:rem:enhanced`), kernels do not determine units, counits or mates. For the
algebraic space `X` represented by a smooth proper curve over a field there are two adjunctions
`Φ_K ⊣ Φ_{Kʳ}` in `Triang` with different units and different counits, and the conjugate of the
identity of `Φ_K` for the two of them is not the one for the first alone.

Source statement: "Moreover, kernels alone do not determine units, counits, or mates in
$\mathbf{Triang}$." -/
@[paper GL26 "cmp:rem:enhanced" "kernels do not determine units, counits or mates"]
theorem exists_adjunctions_ne :
    letI hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
    ∃ adj adj' : Bicategory.Adjunction (transformHom (preservesDbCoh_diagSum hf 1))
        (transformHom (preservesDbCoh_diagSum hf (-1))),
      adj.unit ≠ adj'.unit ∧ adj.counit ≠ adj'.counit ∧
        Bicategory.conjugateEquiv adj adj' (𝟙 _) ≠ Bicategory.conjugateEquiv adj adj (𝟙 _) := by
  have hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
  obtain ⟨ζ, _, h⟩ := exists_natTrans_shift_one_ne p q
  have h₁ := transformHomBaseAdjunction_unit_ne hf h
  exact ⟨transformHomBaseAdjunction hf, transformHomAdjunction hf ζ, h₁,
    fun h₂ ↦ h₁ (unit_eq_of_counit_eq h₂), fun h₂ ↦ h₁ (unit_eq_of_conjugateEquiv_id_eq h₂)⟩

end DCAG.IntegralTransform
