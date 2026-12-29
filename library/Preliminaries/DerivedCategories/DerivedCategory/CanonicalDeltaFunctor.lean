/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/CanonicalDeltaFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.DerivedCategories.Functor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms in the derived category between single degrees

## Main results

* `hom_eq_zero_of_isLE_isGE`: a morphism from an object of `D^{≤ n}` to one of `D^{≥ n}` is zero if
  it is zero on `Hⁿ`.
* `isIso_homology_mor₁`: the first morphism of a distinguished triangle is an isomorphism on `Hⁿ` if
  `Hⁿ⁻¹` and `Hⁿ` of the third object vanish.
* `isIso_homology_mor₂`: the second morphism is an isomorphism on `Hⁿ` if `Hⁿ` and `Hⁿ⁺¹` of the
  first object vanish.

## References

* [Stacks Project, Tag 0152](https://stacks.math.columbia.edu/tag/0152)
* [Stacks Project, Tag 0153](https://stacks.math.columbia.edu/tag/0153)
* [Stacks Project, Tag 0154](https://stacks.math.columbia.edu/tag/0154)
* [Stacks Project, Tag 08Q2](https://stacks.math.columbia.edu/tag/08Q2)
-/

section

@[expose] public section
end

end

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-! ### The covariant case

The covariant statement is proved by induction on `n`, from a base case (`covariant_base`: the
truncation map `ιTruncLE 0` is an isomorphism in `D(A)` under hypothesis (1)) and an inductive
step (`covariant_step`: a factorization through `τ_{≤-n}` propagates, after composing with a map
whose `H^{-n}` vanishes, to a factorization through `τ_{≤-(n+1)}`). -/

section CovariantStepHelpers

open CategoryTheory.Triangulated Limits Pretriangulated

/-- **Heart detection.** If `X` and `Y` both lie in the heart of the canonical
t-structure at degree `n` (i.e. are `IsLE n` and `IsGE n`), then a morphism
`f : X ⟶ Y` in `D(A)` that vanishes on `H^n` is itself zero.  Proof: both objects
are isomorphic to `(single n)`-objects, and `single n` is fully faithful with
`single n ⋙ H^n ≅ 𝟭`. -/
theorem heart_hom_eq_zero (X Y : DerivedCategory A) (n : ℤ)
    [X.IsLE n] [X.IsGE n] [Y.IsLE n] [Y.IsGE n]
    (f : X ⟶ Y) (hf : (DerivedCategory.homologyFunctor A n).map f = 0) : f = 0 := by
  obtain ⟨x, ⟨ex⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  obtain ⟨y, ⟨ey⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y n
  rw [show f = ex.hom ≫ (ex.inv ≫ f ≫ ey.hom) ≫ ey.inv by simp]
  obtain ⟨φ₀, hφ₀⟩ := (DerivedCategory.singleFunctor A n).map_surjective (ex.inv ≫ f ≫ ey.hom)
  have hH : (DerivedCategory.homologyFunctor A n).map ((DerivedCategory.singleFunctor A n).map
      φ₀) = 0 := by
    simp [hφ₀, hf]
  have key : φ₀ = 0 := by
    have iso := DerivedCategory.singleFunctorCompHomologyFunctorIso A n
    have hnat := iso.hom.naturality φ₀
    simp only [Functor.comp_map, Functor.id_map, hH] at hnat
    have h0 : iso.hom.app x ≫ φ₀ = 0 := by simpa using hnat.symm
    exact (cancel_epi (iso.hom.app x)).mp (by simpa using h0)
  rw [← hφ₀, key]
  simp

/-- In a distinguished triangle, `H^n(mor₂)` is an isomorphism provided `H^n` and
`H^{n+1}` of the first object vanish (homology long exact sequence). -/
theorem isIso_homology_mor₂ (T : Pretriangulated.Triangle (DerivedCategory A))
    (hT : T ∈ distinguishedTriangles) (n : ℤ)
    (h1 : IsZero ((DerivedCategory.homologyFunctor A n).obj T.obj₁))
    (h3 : IsZero ((DerivedCategory.homologyFunctor A (n + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.homologyFunctor A n).map T.mor₂) := by
  rw [← DerivedCategory.shift_homologyFunctor A n] at h1 ⊢
  rw [← DerivedCategory.shift_homologyFunctor A (n+1)] at h3
  have e2 := (DerivedCategory.homologyFunctor A 0).homologySequence_exact₂ T hT n
  have e3 := (DerivedCategory.homologyFunctor A 0).homologySequence_exact₃ T hT n (n+1) rfl
  have hmono : Mono (((DerivedCategory.homologyFunctor A 0).shift n).map T.mor₂) :=
    e2.mono_g (IsZero.eq_zero_of_src h1 _)
  have hepi : Epi (((DerivedCategory.homologyFunctor A 0).shift n).map T.mor₂) :=
    e3.epi_f (IsZero.eq_zero_of_tgt h3 _)
  exact isIso_of_mono_of_epi _

/-- In a distinguished triangle, `H^n(mor₁)` is an isomorphism provided `H^n` and
`H^{n-1}` of the third object vanish. -/
theorem isIso_homology_mor₁ (T : Pretriangulated.Triangle (DerivedCategory A))
    (hT : T ∈ distinguishedTriangles) (n : ℤ)
    (h2 : IsZero ((DerivedCategory.homologyFunctor A n).obj T.obj₃))
    (h0 : IsZero ((DerivedCategory.homologyFunctor A (n - 1)).obj T.obj₃)) :
    IsIso ((DerivedCategory.homologyFunctor A n).map T.mor₁) := by
  rw [← DerivedCategory.shift_homologyFunctor A n] at h2 ⊢
  rw [← DerivedCategory.shift_homologyFunctor A (n-1)] at h0
  have e2 := (DerivedCategory.homologyFunctor A 0).homologySequence_exact₂ T hT n
  have e1 := (DerivedCategory.homologyFunctor A 0).homologySequence_exact₁ T hT (n-1) n (by omega)
  have hepi : Epi (((DerivedCategory.homologyFunctor A 0).shift n).map T.mor₁) :=
    e2.epi_f (IsZero.eq_zero_of_tgt h2 _)
  have hmono : Mono (((DerivedCategory.homologyFunctor A 0).shift n).map T.mor₁) :=
    e1.mono_g (IsZero.eq_zero_of_src h0 _)
  exact isIso_of_mono_of_epi _

/-- **General single-degree detection.** A morphism `f : X ⟶ Y` in `D(A)` with
`X` in `D^{≤n}` (`IsLE n`) and `Y` in `D^{≥n}` (`IsGE n`) that vanishes on `H^n`
is zero.  We truncate `X` and `Y` at `n` to reduce to the heart, where
`heart_hom_eq_zero` applies; the truncation maps are isomorphisms on `H^n`. -/
theorem hom_eq_zero_of_isLE_isGE (X Y : DerivedCategory A) (n : ℤ)
    [X.IsLE n] [Y.IsGE n] (f : X ⟶ Y)
    (hf : (DerivedCategory.homologyFunctor A n).map f = 0) : f = 0 := by
  have hTx := DerivedCategory.TStructure.t.triangleLEGE_distinguished (n-1) n (by omega) X
  have hTy := DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n+1) (by omega) Y
  have i1 : DerivedCategory.TStructure.t.IsLE ((DerivedCategory.TStructure.t.triangleLEGE (n-1) n
      (by omega)).obj X).obj₁ (n-1) :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsLE ((DerivedCategory.TStructure.t.truncLE
        (n-1)).obj X) (n-1))
  have i3le : DerivedCategory.TStructure.t.IsLE ((DerivedCategory.TStructure.t.triangleLEGE (n-1)
      n (by omega)).obj X).obj₃ n :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsLE ((DerivedCategory.TStructure.t.truncGE
        n).obj X) n)
  have i3ge : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.triangleLEGE (n-1)
      n (by omega)).obj X).obj₃ n :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.truncGE
        n).obj X) n)
  have j1le : DerivedCategory.TStructure.t.IsLE ((DerivedCategory.TStructure.t.triangleLEGE n
      (n+1) (by omega)).obj Y).obj₁ n :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsLE ((DerivedCategory.TStructure.t.truncLE
        n).obj Y) n)
  have j1ge : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.triangleLEGE n
      (n+1) (by omega)).obj Y).obj₁ n :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.truncLE
        n).obj Y) n)
  have j3ge : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.triangleLEGE n
      (n+1) (by omega)).obj Y).obj₃ (n+1) :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.truncGE
        (n+1)).obj Y) (n+1))
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.yoneda_exact₂ _ hTx f
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ (n-1) n (by omega) i1 ‹_›)
  obtain ⟨g', hg'⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hTy g
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ n (n+1) (by omega) i3le j3ge)
  have isoTx : IsIso ((DerivedCategory.homologyFunctor A n).map
      ((DerivedCategory.TStructure.t.triangleLEGE (n-1) n (by omega)).obj X).mor₂) :=
    isIso_homology_mor₂ _ hTx n (DerivedCategory.isZero_of_isLE _ (n-1) n (by omega))
      (DerivedCategory.isZero_of_isLE _ (n-1) (n+1) (by omega))
  have isoTy : IsIso ((DerivedCategory.homologyFunctor A n).map
      ((DerivedCategory.TStructure.t.triangleLEGE n (n+1) (by omega)).obj Y).mor₁) :=
    isIso_homology_mor₁ _ hTy n (DerivedCategory.isZero_of_isGE _ (n+1) n (by omega))
      (DerivedCategory.isZero_of_isGE _ (n+1) (n-1) (by omega))
  have hHg' : (DerivedCategory.homologyFunctor A n).map g' = 0 := by
    rw [hg, hg'] at hf
    simp only [Functor.map_comp] at hf
    rw [← cancel_epi ((DerivedCategory.homologyFunctor A n).map
        ((DerivedCategory.TStructure.t.triangleLEGE (n-1) n (by omega)).obj X).mor₂), comp_zero,
      ← cancel_mono ((DerivedCategory.homologyFunctor A n).map
        ((DerivedCategory.TStructure.t.triangleLEGE n (n+1) (by omega)).obj Y).mor₁), zero_comp]
    simpa [Category.assoc] using hf
  simp [hg, hg', heart_hom_eq_zero _ _ n g' hHg']

/-- `H^i(Q f)` is an isomorphism when `f` is a quasi-isomorphism at `i`. -/
private theorem isIso_H_Q_map_of_quasiIsoAt {K L : CochainComplex A ℤ} (f : K ⟶ L) (i : ℤ)
    (hq : QuasiIsoAt f i) :
    IsIso ((DerivedCategory.homologyFunctor A i).map (DerivedCategory.Q.map f)) := by
  rw [quasiIsoAt_iff_isIso_homologyMap] at hq
  have hnat := DerivedCategory.homologyFunctorFactors_hom_naturality f i
  have : IsIso ((DerivedCategory.homologyFunctor A i).map (DerivedCategory.Q.map f) ≫
      (DerivedCategory.homologyFunctorFactors A i).hom.app L) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.homologyFunctorFactors A i).hom.app L)

/-- `H^i(Q(ιTruncLE a))` is an isomorphism for `i ≤ a` (the truncation map is a
quasi-isomorphism there). -/
@[sga "4 XVII 1.1.14"]
theorem isIso_H_Q_ιTruncLE (K : CochainComplex A ℤ) (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor A i).map (DerivedCategory.Q.map (K.ιTruncLE a))) := by
  exact isIso_H_Q_map_of_quasiIsoAt _ i (CochainComplex.quasiIsoAt_ιTruncLE K a i hi)

end CovariantStepHelpers

/-! ### The contravariant case

The duals of the two lemmas above, with `τ_{≤}` ↦ `τ_{≥}`, `ι` ↦ `π` and degrees negated,
proved through the dual truncation triangle `τ_{≤n} K → K → τ_{≥n+1} K → [1]`. -/

end

end
