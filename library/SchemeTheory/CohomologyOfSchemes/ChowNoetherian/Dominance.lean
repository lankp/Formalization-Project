/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowNoetherian/Dominance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Scheme-theoretically dominant morphisms

A morphism is scheme-theoretically dominant if its scheme-theoretic image is the whole target.

## Main results

* `AlgebraicGeometry.eq_of_comp_isSchemeTheoreticallyDominant`: two morphisms over `S` to a
  separated scheme over `S` are equal if they are after composition with a scheme-theoretically
  dominant morphism.
* `AlgebraicGeometry.isIso_pullbackLift_of_isProper_of_isDominant`: a proper morphism that factors
  on a dense open through an open immersion gives an isomorphism to the fibre product.
* `AlgebraicGeometry.surjective_of_isProper_of_dense_section`: a proper morphism with a section over
  a dense open is surjective.

## References

* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
* [Stacks Project, Tag 01R9](https://stacks.math.columbia.edu/tag/01R9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {X Y Z S : Scheme.{u}}

/-- If `b` is an open immersion and `a ≫ b` is quasi-compact and scheme-theoretically dominant, then
so is `a`. -/
theorem IsSchemeTheoreticallyDominant.of_comp_isOpenImmersion (a : X ⟶ Y) (b : Y ⟶ Z)
    [IsOpenImmersion b] [QuasiCompact (a ≫ b)] [IsSchemeTheoreticallyDominant (a ≫ b)] :
    IsSchemeTheoreticallyDominant a := by
  have H : Set.range (a ≫ b) ⊆ Set.range b := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, rfl⟩
  have ht : IsOpenImmersion.lift b (a ≫ b) H = a := (cancel_mono b).mp (by simp)
  exact .of_isPullback (ht ▸ (IsOpenImmersion.isPullback_lift_id (a ≫ b) b H).flip)

/-- If `a : T ⟶ V` is scheme-theoretically dominant, `q : X ⟶ S` is separated, and `f g : V ⟶ X`
agree over `S` and after composition with `a`, then `f = g`. -/
theorem eq_of_comp_isSchemeTheoreticallyDominant {T V : Scheme.{u}} (a : T ⟶ V)
    [IsSchemeTheoreticallyDominant a] (f g : V ⟶ X) (q : X ⟶ S) [IsSeparated q]
    (hbase : f ≫ q = g ≫ q) (heq : a ≫ f = a ≫ g) : f = g := by
  let F : Over.mk (f ≫ q) ⟶ Over.mk q := Over.homMk f
  let G : Over.mk (f ≫ q) ⟶ Over.mk q := Over.homMk g hbase.symm
  let e := equalizer.ι F G
  let a' : Over.mk (a ≫ f ≫ q) ⟶ Over.mk (f ≫ q) := Over.homMk a
  let t := equalizer.lift (f := F) (g := G) a' (by ext; exact heq)
  have ht : t.left ≫ e.left = a :=
    congrArg (fun φ ↦ φ.left) (equalizer.lift_ι a' _)
  have hk : e.left.ker = ⊥ := le_bot_iff.mp <| calc
    e.left.ker ≤ (t.left ≫ e.left).ker := Scheme.Hom.le_ker_comp _ _
    _ = ⊥ := by rw [ht, a.ker_eq_bot]
  have : IsSeparated (Over.mk q).hom := inferInstanceAs (IsSeparated q)
  have : IsClosedImmersion e.left := isClosedImmersion_equalizer_ι_left F G
  have : IsIso e.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  have : IsIso ((Over.forget S).map e) := this
  have : IsIso e := isIso_of_reflects_iso e (Over.forget S)
  exact congrArg Over.Hom.left ((cancel_epi e).mp (equalizer.condition F G))

/-- If `a : V ⟶ Y` is a dominant open immersion, `b : V ⟶ U` is proper, `i : U ⟶ X` is an open
immersion, `p : Y ⟶ X` is separated and `a ≫ p = b ≫ i`, then the induced map `V ⟶ Y ×_X U` is an
isomorphism. -/
theorem isIso_pullbackLift_of_isProper_of_isDominant {V U : Scheme.{u}} (a : V ⟶ Y) (b : V ⟶ U)
    (i : U ⟶ X) (p : Y ⟶ X) [IsOpenImmersion a] [IsDominant a] [IsOpenImmersion i] [IsProper b]
    [IsSeparated p] (h : a ≫ p = b ≫ i) : IsIso (pullback.lift a b h) := by
  let t := pullback.lift a b h
  have ht : t ≫ pullback.fst p i = a := pullback.lift_fst _ _ _
  have : IsOpenImmersion (t ≫ pullback.fst p i) := ht ▸ inferInstance
  have : IsOpenImmersion t := IsOpenImmersion.of_comp t (pullback.fst p i)
  have : IsProper (t ≫ pullback.snd p i) := by
    change IsProper (pullback.lift a b h ≫ pullback.snd p i)
    rw [pullback.lift_snd]
    infer_instance
  have : IsProper t := IsProper.of_comp t (pullback.snd p i)
  have : IsDominant t := by
    constructor
    rw [denseRange_iff_closure_range,
      (pullback.fst p i).isEmbedding.closure_eq_preimage_closure_image]
    have he : pullback.fst p i '' Set.range t = Set.range a := by
      rw [← Set.range_comp]
      exact congrArg (fun φ : V ⟶ Y ↦ Set.range φ) ht
    rw [he, a.denseRange.closure_range, Set.preimage_univ]
  have : Surjective t := inferInstance
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  ext x
  simp

/-- Let `π : Y ⟶ X` be proper and `U` a dense open of `X`. If `s : U ⟶ Y` satisfies `s ≫ π = U.ι`,
then `π` is surjective. -/
theorem surjective_of_isProper_of_dense_section (π : Y ⟶ X) [IsProper π] (U : X.Opens)
    (s : U.toScheme ⟶ Y) (hπ : s ≫ π = U.ι) (hU : Dense (U : Set X)) : Surjective π := by
  have : IsDominant (s ≫ π) := hπ ▸ Opens.isDominant_ι hU
  have : IsDominant π := .of_comp s π
  infer_instance

end AlgebraicGeometry
