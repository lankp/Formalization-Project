/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/BaseChangeComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeInG

/-!
# Functoriality of the base change of the relative `Proj`

Let `q : S'' ⟶ S'` and `g : S' ⟶ S` be morphisms of schemes and `𝒜`, `𝒜'` and `𝒜''` quasi-coherent
graded algebras on `S`, `S'` and `S''` with compatible isomorphisms of `𝒜'` and `𝒜''` with the
pullbacks of `𝒜`. Then the composite `Proj_{S''}(𝒜'') ⟶ Proj_{S'}(𝒜') ⟶ Proj_S(𝒜)` is the morphism
for `q ≫ g`.

## Main definitions

* `CompBaseChangeIndex`: the triples of affine opens `W''` of `S''`, `W'` of `S'` and `W` of `S`
  with `W'' ⊆ q⁻¹W'` and `W' ⊆ g⁻¹W`.
* `compBaseChangeCover`: the cover of `Proj_{S''}(𝒜'')` by the `Proj 𝒜''(W'')` for the triples of
  affine opens.

## Main results

* `exists_compBaseChangeIndex`: every point of `S''` lies in the first member of such a triple.
* `relativeProjBaseChange_congr`: equal homomorphisms `g^* 𝒜 ⟶ 𝒜'` induce equal morphisms of the
  relative `Proj`.
* `chartBaseChangeHom_comp`: over a triple of affine opens, the composite of the morphisms for `q`
  and `g` is the morphism for `q ≫ g`.
* `relativeProjBaseChange_comp`: the composite of the morphisms of the relative `Proj` for `q` and
  `g` is the morphism for `q ≫ g`, if in each degree `Θ` corresponds to `q^*Φ` followed by `Ψ`.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open HomogeneousIdeal

universe u

namespace DCAG.RelativeProj.Situation

open DCAG.AlgebraicGeometry.ModuleLimits

variable {s s' s'' : Situation.{u}} (g : s'.base ⟶ s.base) (q : s''.base ⟶ s'.base)

/-! ### Triples of affine opens -/

/-- The triples of affine opens `W''` of `S''`, `W'` of `S'` and `W` of `S` with `W'' ⊆ q⁻¹W'` and
`W' ⊆ g⁻¹W`. -/
abbrev CompBaseChangeIndex (g : s'.base ⟶ s.base) (q : s''.base ⟶ s'.base) : Type u :=
  {t : s''.base.affineOpens × s'.base.affineOpens × s.base.affineOpens //
    t.1.1 ≤ q ⁻¹ᵁ t.2.1.1 ∧ t.2.1.1 ≤ g ⁻¹ᵁ t.2.2.1}

/-- For such a triple, `W'' ⊆ (q ≫ g)⁻¹W`. -/
theorem CompBaseChangeIndex.le_preimage_comp (t : CompBaseChangeIndex g q) :
    t.1.1.1 ≤ (q ≫ g) ⁻¹ᵁ t.1.2.2.1 := by
  rw [Scheme.Hom.comp_preimage]
  exact fun z hz ↦ t.2.2 (t.2.1 hz)

/-- Every point of `S''` lies in the first member of such a triple. -/
theorem exists_compBaseChangeIndex (y : s''.base) :
    ∃ t : CompBaseChangeIndex g q, y ∈ t.1.1.1 := by
  obtain ⟨W, hW, hgy, -⟩ := Opens.isBasis_iff_nbhd.mp s.base.isBasis_affineOpens
    (show g.base (q.base y) ∈ (⊤ : s.base.Opens) from trivial)
  obtain ⟨W', hW', hqy, hle'⟩ := Opens.isBasis_iff_nbhd.mp s'.base.isBasis_affineOpens
    (show q.base y ∈ g ⁻¹ᵁ W from hgy)
  obtain ⟨W'', hW'', hy, hle''⟩ := Opens.isBasis_iff_nbhd.mp s''.base.isBasis_affineOpens
    (show y ∈ q ⁻¹ᵁ W' from hqy)
  exact ⟨⟨(⟨W'', hW''⟩, ⟨W', hW'⟩, ⟨W, hW⟩), hle'', hle'⟩, hy⟩

/-! ### The cover -/

/-- The cover of `Proj_{S''}(𝒜'')` by the `Proj 𝒜''(W'')` for the triples of affine opens. -/
def compBaseChangeCover : (relativeProj s'').OpenCover :=
  Scheme.Cover.mkOfCovers (CompBaseChangeIndex g q)
    (fun t ↦ Proj (s''.sectionRingGrading t.1.1.1)) (fun t ↦ relativeProjChart s'' t.1.1)
    (fun x ↦ by
      obtain ⟨t, hy⟩ := exists_compBaseChangeIndex g q (relativeProjToBase s'' x)
      obtain ⟨y, hyx⟩ := (mem_opensRange_relativeProjChart s'' t.1.1 x).mpr hy
      exact ⟨t, y, hyx⟩)

/-- The morphisms of the cover are the `Proj 𝒜''(W'') ⟶ Proj_{S''}(𝒜'')`. -/
@[simp] theorem compBaseChangeCover_f (t : CompBaseChangeIndex g q) :
    (compBaseChangeCover g q).f t = relativeProjChart s'' t.1.1 := rfl

/-- Equal homomorphisms `g^* 𝒜 ⟶ 𝒜'` induce equal morphisms of the relative `Proj`. -/
theorem relativeProjBaseChange_congr {Φ₁ Φ₂ : SheafOfModules.GradedAlgebra.UnitalHom
      (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra}
    (hΦ₁ : ∀ m : ℕ, IsIso (Φ₁.app (m : ℤ))) (hΦ₂ : ∀ m : ℕ, IsIso (Φ₂.app (m : ℤ)))
    (e : Φ₁ = Φ₂) :
    relativeProjBaseChange g Φ₁ hΦ₁ = relativeProjBaseChange g Φ₂ hΦ₂ := by
  subst e; rfl

/-! ### The morphism over an affine open -/

variable (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)
  (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ)))

/-- For affine opens `W' ⊆ g⁻¹W`, the restriction of `Proj_{S'}(𝒜') ⟶ Proj_S(𝒜)` to `Proj 𝒜'(W')` is
the morphism through `Proj 𝒜(W)`. -/
theorem relativeProjChart_comp_relativeProjBaseChange' (W : s.base.affineOpens)
    (W' : s'.base.affineOpens) (h : W'.1 ≤ g ⁻¹ᵁ W.1) :
    relativeProjChart s' W' ≫ relativeProjBaseChange g Φ hΦ = chartBaseChangeHom g Φ hΦ W W' h :=
  relativeProjChart_comp_relativeProjBaseChange g Φ hΦ ⟨(W', W), h⟩

/-! ### The composite -/

section Comp

variable (Ψ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback q s'.algebra) s''.algebra)
  (hΨ : ∀ m : ℕ, IsIso (Ψ.app (m : ℤ)))
  (Θ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback (q ≫ g) s.algebra) s''.algebra)

variable (hΘ : ∀ m : ℕ, IsIso (Θ.app (m : ℤ)))
  (hcomp : ∀ n : ℕ, canHom q g (q ≫ g) rfl (s.algebra.piece (n : ℤ)) ≫ Θ.app (n : ℤ) =
    (Scheme.Modules.pullback q).map (Φ.app (n : ℤ)) ≫ Ψ.app (n : ℤ))

include hcomp in
/-- Over a triple of affine opens, the composite of the morphisms for `q` and `g` is the morphism
for `q ≫ g`. -/
theorem chartBaseChangeHom_comp (W : s.base.affineOpens) (W' : s'.base.affineOpens)
    (W'' : s''.base.affineOpens) (h : W'.1 ≤ g ⁻¹ᵁ W.1) (h' : W''.1 ≤ q ⁻¹ᵁ W'.1)
    (h'' : W''.1 ≤ (q ≫ g) ⁻¹ᵁ W.1) :
    AlgebraicGeometry.Proj.map (gradedBaseChange q Ψ W'.1 W''.1 h')
          (irrelevant_le_gradedBaseChange q Ψ W' W'' h' hΨ) ≫
        chartBaseChangeHom g Φ hΦ W W' h =
      chartBaseChangeHom (q ≫ g) Θ hΘ W W'' h'' := by
  rw [chartBaseChangeHom, chartBaseChangeHom, ← Category.assoc,
    ← AlgebraicGeometry.Proj.map_comp,
    AlgebraicGeometry.Proj.map_congr
      (gradedBaseChange_comp g q Φ Ψ Θ W.1 W'.1 W''.1 h h' h''
        (fun n a ↦ pieceSectionHom_comp g q Φ Ψ Θ n (hcomp n) W.1 W'.1 W''.1 h h' h'' a)) _
      (irrelevant_le_gradedBaseChange (q ≫ g) Θ W W'' h'' hΘ)]

include hcomp in
/-- The composite of the morphisms of the relative `Proj` for `q` and `g` and the morphism for `q ≫
g` are equal on `Proj 𝒜''(W'')`. -/
theorem relativeProjChart_comp_relativeProjBaseChange_comp (t : CompBaseChangeIndex g q) :
    relativeProjChart s'' t.1.1 ≫ relativeProjBaseChange q Ψ hΨ ≫
        relativeProjBaseChange g Φ hΦ =
      relativeProjChart s'' t.1.1 ≫ relativeProjBaseChange (q ≫ g) Θ hΘ := by
  rw [← Category.assoc,
    relativeProjChart_comp_relativeProjBaseChange' q Ψ hΨ t.1.2.1 t.1.1 t.2.1,
    chartBaseChangeHom, Category.assoc,
    relativeProjChart_comp_relativeProjBaseChange' g Φ hΦ t.1.2.2 t.1.2.1 t.2.2,
    chartBaseChangeHom_comp g q Φ hΦ Ψ hΨ Θ hΘ hcomp t.1.2.2 t.1.2.1 t.1.1 t.2.2 t.2.1
      (CompBaseChangeIndex.le_preimage_comp g q t),
    relativeProjChart_comp_relativeProjBaseChange' (q ≫ g) Θ hΘ t.1.2.2 t.1.1
      (CompBaseChangeIndex.le_preimage_comp g q t)]

include hcomp in
/-- The composite of the morphisms of the relative `Proj` for `q` and `g` is the morphism for `q ≫
g`, if in each degree `Θ` corresponds to `q^*Φ` followed by `Ψ`. -/
theorem relativeProjBaseChange_comp :
    relativeProjBaseChange q Ψ hΨ ≫ relativeProjBaseChange g Φ hΦ =
      relativeProjBaseChange (q ≫ g) Θ hΘ :=
  (compBaseChangeCover g q).hom_ext _ _ fun t ↦
    relativeProjChart_comp_relativeProjBaseChange_comp g q Φ hΦ Ψ hΨ Θ hΘ hcomp t

end Comp

end DCAG.RelativeProj.Situation

end
