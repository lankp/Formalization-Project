/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/RankComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.Module
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldTarget

/-!
# The rank of a composition of finite locally free morphisms

## Main results

* `DCAG.Morphisms.IsFiniteLocallyFreeOfRank.comp`: a composition of finite locally free morphisms of
  ranks `r` and `s` has rank `r s`.
* `Module.IsFiniteLocallyFreeOfRank.finite_and_finrank_eq_mul`: the dimension over a field `k` of a
  finite locally free module over a finite `k`-algebra.

## References

* [Stacks Project, Tag 02KC](https://stacks.math.columbia.edu/tag/02KC)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace Module

/-- Let `B` be a finite algebra over a field `k` and `A` a finite locally free `B`-module of rank
`r`. Then `dim_k A = r dim_k B`. -/
theorem IsFiniteLocallyFreeOfRank.finite_and_finrank_eq_mul {k B A : Type u} [Field k]
    [CommRing B] [Algebra k B] [AddCommGroup A] [Module B A] [Module k A] [IsScalarTower k B A]
    [Module.Finite k B] {r : ℕ} (h : Module.IsFiniteLocallyFreeOfRank B A r) :
    Module.Finite k A ∧ Module.finrank k A = r * Module.finrank k B := by
  have hfin : Module.Finite B A := h.finite
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton A := Module.subsingleton B A
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, mul_zero]
  have hfl : Module.IsFiniteLocallyFree B A := by
    obtain ⟨ι, f, hspan, hb⟩ := h
    exact ⟨ι, f, hspan, fun i ↦ ⟨Module.Free.of_basis (hb i).some,
      Module.Finite.of_basis (hb i).some⟩⟩
  have hproj : Module.Projective B A :=
    ((Module.isFiniteLocallyFree_iff_finite_projective B A).mp hfl).2
  have hflat : Module.Flat B A := Module.Flat.of_projective
  have hart : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq B A r fun P ↦ by
    have : P.asIdeal.IsMaximal := P.2
    let : Field (B ⧸ P.asIdeal) := Ideal.Quotient.field _
    exact Module.IsFiniteLocallyFreeOfRank.finrank_eq (K := B ⧸ P.asIdeal) (h.baseChange _)
  have : Module.Free B A := Module.Free.of_basis b
  refine ⟨Module.Finite.trans B A, ?_⟩
  rw [← Module.finrank_mul_finrank k B A, Module.finrank_eq_card_basis b, Fintype.card_fin,
    mul_comm]

end Module

namespace DCAG.Morphisms

/-- The statement of `IsFiniteLocallyFreeOfRank.comp` for the spectrum of a field as target. -/
theorem isFiniteLocallyFreeOfRank_comp_of_specTarget {K : Type u} [Field K] {W T : Scheme.{u}}
    (p : W ⟶ T) (p₀ : T ⟶ Spec (.of K)) (r s : ℕ) [hp : IsFiniteLocallyFreeOfRank p r]
    [h₀ : IsFiniteLocallyFreeOfRank p₀ s] :
    IsFiniteLocallyFreeOfRank (p ≫ p₀) (r * s) := by
  have : IsAffineHom p₀ := h₀.toIsAffineHom
  have : IsAffineHom p := hp.toIsAffineHom
  have : IsAffine T := isAffine_of_isAffineHom p₀
  let : Algebra K ↑Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p₀.appTop).hom.toAlgebra
  let : Algebra ↑Γ(T, ⊤) ↑Γ(W, ⊤) := p.appTop.hom.toAlgebra
  let : Algebra K ↑Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ (p ≫ p₀).appTop).hom.toAlgebra
  have : IsScalarTower K ↑Γ(T, ⊤) ↑Γ(W, ⊤) := .of_algebraMap_eq fun x =>
    congrArg (fun k => k.hom ((Scheme.ΓSpecIso (.of K)).inv.hom x)) (Scheme.Hom.comp_appTop p p₀)
  obtain ⟨hTfin, hTrank⟩ :=
    (isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget p₀ s rfl).mp h₀
  have hmod : Module.IsFiniteLocallyFreeOfRank ↑Γ(T, ⊤) ↑Γ(W, ⊤) r :=
    (isFiniteLocallyFreeOfRank_iff_module_of_isAffine p r rfl).mp hp
  obtain ⟨hWfin, hWrank⟩ :=
    Module.IsFiniteLocallyFreeOfRank.finite_and_finrank_eq_mul (k := K) hmod
  refine (isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget (p ≫ p₀) (r * s) rfl).mpr
    ⟨hWfin, ?_⟩
  rw [hWrank, hTrank]

/-- If `f` is finite locally free of rank `r` and `g` of rank `s`, then `f ≫ g` is finite locally
free of rank `r s`. -/
theorem IsFiniteLocallyFreeOfRank.comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (r s : ℕ)
    [hf : IsFiniteLocallyFreeOfRank f r] [hg : IsFiniteLocallyFreeOfRank g s] :
    IsFiniteLocallyFreeOfRank (f ≫ g) (r * s) := by
  have hflf : IsFiniteLocallyFree (f ≫ g) := by
    have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r
    have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree g s
    infer_instance
  obtain ⟨_, _, -⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation (f ≫ g)).mp hflf
  rw [isFiniteLocallyFreeOfRank_iff_forall_finrank_eq (f ≫ g) (r * s)]
  intro z
  obtain ⟨t₀⟩ : Nonempty (Spec (Z.residueField z)) := inferInstance
  let i := Z.fromSpecResidueField z
  have t := IsPullback.of_hasPullback g i
  have sq := IsPullback.of_hasPullback f (pullback.fst g i)
  have hg' : IsFiniteLocallyFreeOfRank (pullback.snd g i) s := .of_isPullback t
  have hf' : IsFiniteLocallyFreeOfRank (pullback.snd f (pullback.fst g i)) r := .of_isPullback sq
  have hcomp : IsFiniteLocallyFreeOfRank
      (pullback.snd f (pullback.fst g i) ≫ pullback.snd g i) (r * s) :=
    isFiniteLocallyFreeOfRank_comp_of_specTarget (K := (Z.residueField z : Type u)) _ _ r s
  obtain ⟨_, _, -⟩ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
    (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ (r * s) (h := hcomp))
  have key := Scheme.Hom.finrank_of_isPullback _ _ (f ≫ g) i (sq.paste_vert t) t₀
  rw [Z.fromSpecResidueField_apply z t₀] at key
  rw [← key, (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ (r * s)).mp hcomp t₀]

end DCAG.Morphisms

end
