/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/RankFpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.Descent.FpqcPlumbing
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
import Preliminaries.Tags.EgaSgaAttribute
/-!
# Descent of finite locally free morphisms of a given rank

## Main definitions

* `RingHom.FiniteLocallyFreeOfRank`: a ring homomorphism whose target is finite locally free of rank
  `d` over its source.

## Main results

* `Module.IsFiniteLocallyFreeOfRank.of_baseChange`: a module is finite locally free of rank `d` if
  its base change to a faithfully flat algebra is.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_descendsAlong_surjective_inf_flat_inf_quasiCompact`: a
  morphism is finite locally free of rank `d` if its base change under a surjective, flat and
  quasi-compact morphism is.

## References

* [Stacks Project, Tag 02L5](https://stacks.math.columbia.edu/tag/02L5)
* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry TensorProduct DCAG.Descent

universe u v w

/-! ### Faithfully flat descent for modules -/

/-- Let `S` be a faithfully flat `R`-algebra. An `R`-module `M` is finite locally free of rank `d`
if `S ⊗ M` is a finite locally free `S`-module of rank `d`. -/
@[ega "IV 2.5.2" "(iv), special case",
  sga "1 VIII 1.11" "special case",
  sga "4½ Arcata 1.4.2" "more general"]
theorem Module.IsFiniteLocallyFreeOfRank.of_baseChange {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] (S : Type w) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {d : ℕ}
    (h : Module.IsFiniteLocallyFreeOfRank S (TensorProduct R S M) d) :
    Module.IsFiniteLocallyFreeOfRank R M d := by
  have hfinS : Module.Finite S (TensorProduct R S M) := h.finite
  have hfin : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  obtain ⟨hprev, htop⟩ := (Module.finiteLocallyFreeOfRank_fittingIdeal_tfae
    (R := S) (M := TensorProduct R S M) d).out 1 2 |>.mp h
  have hbc (k : ℕ) : Module.fittingIdeal (R := S) (M := TensorProduct R S M) (k : ℤ) =
      Ideal.map (algebraMap R S) (Module.fittingIdeal (R := R) (M := M) (k : ℤ)) :=
    (Module.fittingIdeal_basic_properties.{u, v, v, w} (R := R) (M := M)).2.2.1 S k
  refine ((Module.finiteLocallyFreeOfRank_fittingIdeal_tfae (R := R) (M := M) d).out 2 1).mp
    (And.intro ?_ (by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Module.fittingIdeal _), ← hbc d,
        htop, Ideal.comap_top]))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Module.fittingIdeal]
  · have hindex : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by lia
    rw [hindex] at hprev ⊢
    exact (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)).mp
      ((hbc (d - 1)).symm.trans hprev)

/-! ### The ring-homomorphism property -/

/-- A ring homomorphism is *finite locally free of rank `d`* if its target is a finite locally free
module of rank `d` over its source. -/
def RingHom.FiniteLocallyFreeOfRank (d : ℕ) {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : Prop :=
  letI : Algebra R S := φ.toAlgebra
  Module.IsFiniteLocallyFreeOfRank R S d

/-- The structure map of an `R`-algebra `S` is finite locally free of rank `d` if and only if `S` is
a finite locally free `R`-module of rank `d`. -/
theorem RingHom.finiteLocallyFreeOfRank_algebraMap_iff (d : ℕ) {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] :
    RingHom.FiniteLocallyFreeOfRank d (algebraMap R S) ↔
      Module.IsFiniteLocallyFreeOfRank R S d := by
  rw [RingHom.FiniteLocallyFreeOfRank, toAlgebra_algebraMap]

/-- A ring homomorphism is finite locally free of rank `d` if its base change under a faithfully
flat homomorphism is. -/
theorem RingHom.FiniteLocallyFreeOfRank.codescendsAlong_faithfullyFlat (d : ℕ) :
    RingHom.CodescendsAlong (RingHom.FiniteLocallyFreeOfRank.{u} d) RingHom.FaithfullyFlat := by
  intro R S R' S' _ _ _ _ _ _ _ _ _ _ _ _ hff hP
  have _ : Module.FaithfullyFlat R R' := RingHom.faithfullyFlat_algebraMap_iff.mp hff
  exact (RingHom.finiteLocallyFreeOfRank_algebraMap_iff d).mpr
    (Module.IsFiniteLocallyFreeOfRank.of_baseChange R'
      (.of_linearEquiv
        (Algebra.IsPushout.symm ‹Algebra.IsPushout R S R' S'›).equiv.symm.toLinearEquiv
        ((RingHom.finiteLocallyFreeOfRank_algebraMap_iff d).mp hP)))

namespace DCAG.Morphisms

/-! ### Descent for morphisms of schemes -/

/-- The ring map of a surjective flat morphism of affine schemes is faithfully flat. -/
private lemma faithfullyFlat_of_surjective_inf_flat {A B : CommRingCat.{u}} {ψ : A ⟶ B}
    (h : (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}) (Spec.map ψ)) :
    RingHom.FaithfullyFlat ψ.hom := by
  obtain ⟨hs, hfl⟩ := h
  have _ : Surjective (Spec.map ψ) := hs
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨?_, (Spec.map ψ).surjective⟩
  rwa [HasRingHomProperty.Spec_iff (P := @Flat)] at hfl

/-- A morphism `Spec S ⟶ Spec R` is finite locally free of rank `d` if and only if the ring map is.
-/
private lemma isFiniteLocallyFreeOfRank_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) (d : ℕ) :
    IsFiniteLocallyFreeOfRank (Spec.map φ) d ↔ RingHom.FiniteLocallyFreeOfRank d φ.hom := by
  let algG : Algebra ↑R ↑Γ(Spec S, ⊤) :=
    ((Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop).hom.toAlgebra
  let algS : Algebra ↑R ↑S := φ.hom.toAlgebra
  have hcomp : (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ := by
    simp
  let e : ↑Γ(Spec S, ⊤) ≃ₐ[↑R] ↑S :=
    AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv)
      fun r ↦ congrArg (fun ψ : R ⟶ S ↦ ψ.hom r) hcomp
  rw [isFiniteLocallyFreeOfRank_iff, and_iff_right (inferInstance : IsAffineHom (Spec.map φ)),
    sheafOfModules_isFiniteLocallyFreeOfRank_iff_module (Spec.map φ) d]
  exact ⟨.of_linearEquiv e.toLinearEquiv, .of_linearEquiv e.symm.toLinearEquiv⟩

/-- A morphism `Y ⟶ Spec R` is finite locally free of rank `d` if its base change under a surjective
flat morphism `Spec S ⟶ Spec R` is. -/
@[sga "1 VIII 5.7" "special case"]
private lemma isFiniteLocallyFreeOfRank_of_pullback_fst (d : ℕ) {R S : CommRingCat.{u}}
    {Y : Scheme.{u}} (φ : R ⟶ S) (g : Y ⟶ Spec R)
    (hφ : (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}) (Spec.map φ))
    (hf : IsFiniteLocallyFreeOfRank.property.{u} d (pullback.fst (Spec.map φ) g)) :
    IsFiniteLocallyFreeOfRank.property.{u} d g := by
  have := isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  have hYaff : IsAffine Y := by
    have _ : IsAffineHom g := MorphismProperty.of_pullback_fst_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨hφ, inferInstance⟩
      ((IsFiniteLocallyFreeOfRank.property_iff _ d).mp hf).toIsAffineHom
    exact isAffine_of_isAffineHom g
  wlog hY : ∃ T, Y = Spec T generalizing Y
  · rw [← (IsFiniteLocallyFreeOfRank.property.{u} d).cancel_left_of_respectsIso Y.isoSpec.inv]
    have heq : pullback.fst (Spec.map φ) (Y.isoSpec.inv ≫ g) =
        pullback.map _ _ _ _ (𝟙 _) Y.isoSpec.inv (𝟙 _) (by simp) (by simp) ≫
          pullback.fst (Spec.map φ) g := (pullback.lift_fst _ _ _).symm
    refine this _ ?_ inferInstance ⟨_, rfl⟩
    rwa [heq, (IsFiniteLocallyFreeOfRank.property.{u} d).cancel_left_of_respectsIso]
  obtain ⟨T, rfl⟩ := hY
  exact of_pullback_fst_Spec_of_codescendsAlong _ _
    (RingHom.FiniteLocallyFreeOfRank.codescendsAlong_faithfullyFlat d)
    (fun h ↦ faithfullyFlat_of_surjective_inf_flat h)
    (fun {_ _ ψ} ↦ isFiniteLocallyFreeOfRank_SpecMap_iff ψ d) hφ hf

/-- A morphism is finite locally free of rank `d` if its base change under a surjective, flat and
quasi-compact morphism is. -/
@[sga "1 VIII 5.7" "special case"]
instance isFiniteLocallyFreeOfRank_descendsAlong_surjective_inf_flat_inf_quasiCompact (d : ℕ) :
    MorphismProperty.DescendsAlong (IsFiniteLocallyFreeOfRank.property.{u} d)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := isStableUnderBaseChange_surjective_inf_flat.{u}
  have := isStableUnderComposition_surjective_inf_flat.{u}
  have := isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  exact IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
    (IsFiniteLocallyFreeOfRank.property.{u} d) (@Surjective ⊓ @Flat)
    isLocalIso_inf_surjective_le_surjective_inf_flat
    fun φ g hφ hf ↦ isFiniteLocallyFreeOfRank_of_pullback_fst d φ g hφ hf

end DCAG.Morphisms

end
