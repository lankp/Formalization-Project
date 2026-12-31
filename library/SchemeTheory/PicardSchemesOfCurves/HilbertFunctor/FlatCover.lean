/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorFpqcSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of the file; names of
modules, texts.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.Flat.FaithfullyFlatSections
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Basic

/-!
# Hilbert families are determined on a flat cover

## Main results

* `DCAG.Hilbert.hilbertFamily_ext_of_baseChange_eq`: two Hilbert families over $T$ that agree after
  base change along each member of a jointly surjective family of flat morphisms to $T$ are equal.
  This is the uniqueness in the sheaf property of the Hilbert functor for the fpqc topology.

## References

* [Stacks Project, Tag 0B95](https://stacks.math.columbia.edu/tag/0B95)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- In a cartesian square, a point of one factor whose image is in the image of the other factor
comes from the fibre product. -/
theorem exists_fst_eq_of_isPullback {P A B D : Scheme.{u}} {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ D}
    {g : B ⟶ D} (sq : IsPullback p₁ p₂ f g) (a : A) (b : B) (h : f a = g b) :
    ∃ x : P, p₁ x = a :=
  (exists_preimage_of_isPullback sq a b h).imp fun _ hx ↦ hx.1

end AlgebraicGeometry.Scheme

namespace DCAG.Hilbert

/-! ### Ideal sheaves and flat covers -/

/-- A section of the structure sheaf whose inverse images under a jointly surjective family of flat
morphisms vanish is zero. -/
private theorem eq_zero_of_app_eq_zero_of_flat_family {Z : Scheme.{u}} {ι : Type*}
    {V : ι → Scheme.{u}} (q : ∀ i, V i ⟶ Z) (hflat : ∀ i, Flat (q i))
    (hsurj : ∀ z : Z, ∃ i, ∃ y : V i, q i y = z) (U : Z.Opens) {s : Γ(Z, U)}
    (h : ∀ i, ((q i).app U).hom s = 0) : s = 0 := by
  have key (i : ι) (y : V i) (hy : q i y ∈ U) : Z.presheaf.germ U (q i y) hy s = 0 := by
    have := hflat i
    refine (q i).stalkMap_injective_of_flat y ?_
    rw [map_zero, Scheme.Hom.germ_stalkMap_apply, h i, map_zero]
  refine TopCat.Presheaf.section_ext Z.sheaf U s 0 fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := hsurj x
  rw [map_zero]
  exact key i y hx

/-- The intersection of the kernels of a jointly surjective family of flat morphisms is zero. -/
private theorem iInf_ker_eq_bot {Z : Scheme.{u}} {ι : Type*} {V : ι → Scheme.{u}}
    (q : ∀ i, V i ⟶ Z) (hflat : ∀ i, Flat (q i))
    (hsurj : ∀ z : Z, ∃ i, ∃ y : V i, q i y = z) : ⨅ i, (q i).ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : Z.affineOpens ↦ U)
    (iSup_affineOpens_eq_top Z) fun U ↦ ?_
  simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  refine le_antisymm (fun s hs ↦ ?_) bot_le
  exact Ideal.mem_bot.mpr (eq_zero_of_app_eq_zero_of_flat_family q hflat hsurj U.1 fun i ↦
    (q i).ideal_ker_le U (Scheme.IdealSheafData.le_def.mp (iInf_le (fun i ↦ (q i).ker) i) U hs))

/-- The base change of a jointly surjective family of flat morphisms is one. -/
private theorem flat_and_surj_of_isPullback {W W' : Scheme.{u}} {ι : Type*}
    {V P : ι → Scheme.{u}} {f : W' ⟶ W} {q : ∀ i, V i ⟶ W} {p : ∀ i, P i ⟶ W'}
    {r : ∀ i, P i ⟶ V i} (sq : ∀ i, IsPullback (p i) (r i) f (q i)) (hflat : ∀ i, Flat (q i))
    (hsurj : ∀ w : W, ∃ i, ∃ y : V i, q i y = w) :
    (∀ i, Flat (p i)) ∧ ∀ w : W', ∃ i, ∃ y : P i, p i y = w := by
  refine ⟨fun i ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback (sq i).flip (hflat i),
    fun w ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hsurj (f w)
  exact ⟨i, Scheme.exists_fst_eq_of_isPullback (sq i) w y hy.symm⟩

/-- An ideal sheaf is the intersection of the direct images of its inverse images under a jointly
surjective family of flat morphisms. -/
private theorem iInf_map_comap_eq_self {W : Scheme.{u}} {ι : Type*} {V : ι → Scheme.{u}}
    (q : ∀ i, V i ⟶ W) (hflat : ∀ i, Flat (q i))
    (hsurj : ∀ w : W, ∃ i, ∃ y : V i, q i y = w) (I : W.IdealSheafData) :
    ⨅ i, (I.comap (q i)).map (q i) = I := by
  have key (i : ι) : (I.comap (q i)).map (q i) =
      (pullback.snd (q i) I.subschemeι).ker.map I.subschemeι := by
    calc (I.comap (q i)).map (q i)
        = ((I.comap (q i)).subschemeι ≫ q i).ker := by
          rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι]
      _ = ((I.comapIso (q i)).hom ≫
            pullback.snd (q i) I.subschemeι ≫ I.subschemeι).ker := by
          rw [← Scheme.IdealSheafData.comapIso_hom_fst I (q i), Category.assoc,
            pullback.condition]
      _ = (pullback.snd (q i) I.subschemeι ≫ I.subschemeι).ker :=
          Scheme.Hom.ker_comp_of_isIso _ _
      _ = (pullback.snd (q i) I.subschemeι).ker.map I.subschemeι :=
          (Scheme.IdealSheafData.map_ker _ _).symm
  obtain ⟨hflat', hsurj'⟩ := flat_and_surj_of_isPullback
    (fun i ↦ (IsPullback.of_hasPullback (q i) I.subschemeι).flip) hflat hsurj
  calc ⨅ i, (I.comap (q i)).map (q i)
      = ⨅ i, (pullback.snd (q i) I.subschemeι).ker.map I.subschemeι := by simp_rw [key]
    _ = (⨅ i, (pullback.snd (q i) I.subschemeι).ker).map I.subschemeι :=
        ((Scheme.IdealSheafData.map_gc I.subschemeι).u_iInf).symm
    _ = (⊥ : I.subscheme.IdealSheafData).map I.subschemeι := by
        rw [iInf_ker_eq_bot _ hflat' hsurj']
    _ = I := by rw [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]

/-- Two ideal sheaves with the same inverse images under a jointly surjective family of flat
morphisms are equal. -/
private theorem idealSheafData_ext_of_comap_eq {W : Scheme.{u}} {ι : Type*}
    {V : ι → Scheme.{u}} (q : ∀ i, V i ⟶ W) (hflat : ∀ i, Flat (q i))
    (hsurj : ∀ w : W, ∃ i, ∃ y : V i, q i y = w) {I J : W.IdealSheafData}
    (h : ∀ i, I.comap (q i) = J.comap (q i)) : I = J := by
  rw [← iInf_map_comap_eq_self q hflat hsurj I, ← iInf_map_comap_eq_self q hflat hsurj J]
  exact iInf_congr fun i ↦ by rw [h i]

/-! ### Hilbert families and flat covers -/

/-- **Two Hilbert families over `T` are equal if their base changes along each member of a jointly
surjective family of flat morphisms to `T` are.** -/
theorem hilbertFamily_ext_of_baseChange_eq {S : Scheme.{u}} (X : Over S) {T : Over S} {d : ℕ}
    {ι : Type*} {Y : ι → Over S} (g : ∀ i, Y i ⟶ T) (hflat : ∀ i, Flat (g i).left)
    (hsurj : ∀ t : T.left, ∃ i, ∃ y : (Y i).left, (g i).left y = t)
    {Z W : HilbertFamily X T d} (h : ∀ i, baseChange X (g i) Z = baseChange X (g i) W) :
    Z = W := by
  obtain ⟨hflat', hsurj'⟩ := flat_and_surj_of_isPullback
    (fun i ↦ isPullback_familyBaseChangeMap X (g i)) (fun i ↦ hflat i) hsurj
  exact HilbertFamily.ext (idealSheafData_ext_of_comap_eq
    (fun i ↦ familyBaseChangeMap X (g i)) hflat' hsurj'
    (fun i ↦ by rw [← baseChange_ideal, ← baseChange_ideal, h i]))

end DCAG.Hilbert

end
