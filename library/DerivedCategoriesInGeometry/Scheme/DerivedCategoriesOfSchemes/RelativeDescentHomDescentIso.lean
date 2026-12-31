/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentHomDescentIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic

/-!
# Descent of derived morphisms and isomorphisms of the second argument

For a relative descent situation [Stacks, Tag 0DI6] and objects `K₀`, `L₀` of `D(𝒪_{X₀})`, descent
of derived morphisms says that `colim Hom(Kᵢ, Lᵢ) ⟶ Hom(K, L)` is bijective, where `Kᵢ`, `Lᵢ`, `K`,
`L` are the derived pullbacks to `Xᵢ` and `X`.  The maps of this system are natural in `L₀`, so the
property depends on `L₀` only up to isomorphism.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.descent_iff_of_bijective`: descent for two isomorphic
  systems of sets.
* `DCAG.DerivedPullback.schemeFactorHom_comp_map`: the map `Hom(Lg^*K, Lg^*L) ⟶ Hom(Lk^*K, Lk^*L)`
  of a factorisation `f ≫ g = k` is natural in `L`.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_of_iso`: descent of derived morphisms is
  invariant under an isomorphism of the second argument.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedAdjunction)

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace DCAG.DerivedPullback

/-! ### Naturality of the factorisation map in its target -/

section RingedSpaces

variable {X Y Z : RingedSpace.{u, u}}

/-- For morphisms `f ≫ g = k` of ringed spaces, the map `Hom(Lg^*K, Lg^*L) ⟶ Hom(Lk^*K, Lk^*L)` is
natural in `L`. -/
theorem factorHom_comp_map (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L L' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) (ε : L ⟶ L')
    (φ : (derivedPullback g).obj K ⟶ (derivedPullback g).obj L) :
    factorHom f g k h K L' (φ ≫ (derivedPullback g).map ε) =
      factorHom f g k h K L φ ≫ (derivedPullback k).map ε := by
  have nat := (factorIso f g k h).hom.naturality ε
  simp only [Functor.comp_map] at nat
  simp only [factorHom, Iso.homCongr_apply, Functor.map_comp, Category.assoc, Iso.app_hom,
    Iso.app_inv]
  rw [nat]

end RingedSpaces

section Schemes

variable {X Y Z : Scheme.{u}}

/-- **For morphisms `f ≫ g = k` of schemes, the map `Hom(Lg^*K, Lg^*L) ⟶ Hom(Lk^*K, Lk^*L)` is
natural in `L`.** -/
theorem schemeFactorHom_comp_map (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L L' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (ε : L ⟶ L')
    (φ : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    schemeFactorHom f g k h K L' (φ ≫ (derivedPullback g.toLRSHom.toShHom).map ε) =
      schemeFactorHom f g k h K L φ ≫ (derivedPullback k.toLRSHom.toShHom).map ε :=
  factorHom_comp_map f.toLRSHom.toShHom g.toLRSHom.toShHom k.toLRSHom.toShHom
    (congrArg (fun m : X ⟶ Z ↦ m.toLRSHom.toShHom) h) K L L' ε φ

end Schemes

end DCAG.DerivedPullback

namespace AlgebraicGeometry.RelativeDescentSituation

/-! ### Descent for isomorphic systems of sets -/

/-- **Descent for isomorphic systems of sets.**  Let `F i : A i ⟶ B i` and `Finf : Ainf ⟶ Binf` be
bijections that commute with the transition maps and with the maps `A i ⟶ Ainf`, `B i ⟶ Binf` of two
systems of sets.  Then each element of `Ainf` comes from some `A i`, and elements of `A i` with
equal images in `Ainf` have equal images in some `A j`, if and only if the same holds for `B`. -/
theorem descent_iff_of_bijective {ι : Type*} (r : ι → ι → Prop) {A B : ι → Type*}
    {Ainf Binf : Type*}
    (tA : ∀ {i j}, r i j → A i → A j) (cA : ∀ i, A i → Ainf)
    (tB : ∀ {i j}, r i j → B i → B j) (cB : ∀ i, B i → Binf)
    (F : ∀ i, A i → B i) (Finf : Ainf → Binf) (hF : ∀ i, Function.Bijective (F i))
    (hFinf : Function.Bijective Finf)
    (ht : ∀ {i j} (h : r i j) (x : A i), tB h (F i x) = F j (tA h x))
    (hc : ∀ i (x : A i), cB i (F i x) = Finf (cA i x)) :
    ((∀ y, ∃ i x, cA i x = y) ∧
        ∀ i (x x' : A i), cA i x = cA i x' → ∃ j, ∃ h : r i j, tA h x = tA h x') ↔
      ((∀ y, ∃ i x, cB i x = y) ∧
        ∀ i (x x' : B i), cB i x = cB i x' → ∃ j, ∃ h : r i j, tB h x = tB h x') := by
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun y ↦ ?_, fun i b b' hb ↦ ?_⟩
    · obtain ⟨x0, rfl⟩ := hFinf.surjective y
      obtain ⟨i, x, rfl⟩ := hs x0
      exact ⟨i, F i x, hc i x⟩
    · obtain ⟨a, rfl⟩ := (hF i).surjective b
      obtain ⟨a', rfl⟩ := (hF i).surjective b'
      obtain ⟨j, h, hj⟩ := hi i a a' (hFinf.injective (by rw [← hc, ← hc, hb]))
      exact ⟨j, h, by rw [ht, ht, hj]⟩
  · rintro ⟨hs, hi⟩
    refine ⟨fun y ↦ ?_, fun i a a' ha ↦ ?_⟩
    · obtain ⟨i, b, hb⟩ := hs (Finf y)
      obtain ⟨a, rfl⟩ := (hF i).surjective b
      exact ⟨i, a, hFinf.injective (by rw [← hc, hb])⟩
    · obtain ⟨j, h, hj⟩ := hi i (F i a) (F i a') (by rw [hc, hc, ha])
      exact ⟨j, h, (hF j).injective (by rw [← ht, ← ht, hj])⟩

/-! ### Isomorphisms of the second argument -/

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)
  (K₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

variable {L L' : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace))}

/-- The transition maps `Hom(Kᵢ, Lᵢ) ⟶ Hom(Kⱼ, Lⱼ)` are natural in the second argument. -/
theorem homTransition_comp_map (ε : L ⟶ L') {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L) :
    D.homTransition K₀ L' h
        (φ ≫ (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).map ε) =
      D.homTransition K₀ L h φ ≫
        (derivedPullback (D.toFixedStage j).toLRSHom.toShHom).map ε :=
  DCAG.DerivedPullback.schemeFactorHom_comp_map (D.transition h) (D.toFixedStage i)
    (D.toFixedStage j) (D.transition_comp_toFixedStage h) K₀ L L' ε φ

/-- The comparison maps `Hom(Kᵢ, Lᵢ) ⟶ Hom(K, L)` are natural in the second argument. -/
theorem homComparison_comp_map (ε : L ⟶ L') (i : D.LaterIndex)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K₀ ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L) :
    D.homComparison K₀ L' i (φ ≫ (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).map ε) =
      D.homComparison K₀ L i φ ≫ (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).map ε :=
  DCAG.DerivedPullback.schemeFactorHom_comp_map (D.projection i) (D.toFixedStage i)
    D.limitToFixedStage (D.projection_comp_toFixedStage i) K₀ L L' ε φ

/-- **Descent of derived morphisms (`HomDescent`: `colim Hom(K_i, L_i) ⟶ Hom(K, L)` is bijective) is
invariant under an isomorphism of the second argument.** -/
theorem homDescent_of_iso (e : L ≅ L') (hd : D.HomDescent K₀ L) : D.HomDescent K₀ L' := by
  obtain ⟨hsurj, hinj⟩ := hd
  refine ⟨fun ψ ↦ ?_, fun i φ φ' hφ ↦ ?_⟩
  · obtain ⟨i, φ, hφ⟩ :=
      hsurj (ψ ≫ (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).map e.inv)
    refine ⟨i, φ ≫ (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).map e.hom, ?_⟩
    rw [D.homComparison_comp_map K₀ e.hom i φ, hφ]
    simp
  · obtain ⟨j, hij, hj⟩ :=
      hinj i (φ ≫ (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).map e.inv)
        (φ' ≫ (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).map e.inv) (by
          rw [D.homComparison_comp_map K₀ e.inv i φ, D.homComparison_comp_map K₀ e.inv i φ', hφ])
    refine ⟨j, hij, ?_⟩
    have := congrArg
      (fun χ ↦ χ ≫ (derivedPullback (D.toFixedStage j).toLRSHom.toShHom).map e.hom) hj
    simpa [D.homTransition_comp_map K₀ e.inv hij] using this

end AlgebraicGeometry.RelativeDescentSituation

end
