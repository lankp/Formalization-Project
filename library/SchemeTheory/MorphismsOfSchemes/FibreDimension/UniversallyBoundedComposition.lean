/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/UniversallyBoundedComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Artinian.FibreDimensionBound
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldTarget

/-!
# Bounded degrees of fibres and compositions

* `AlgebraicGeometry.boundsFiberDegrees_comp`: the product of bounds for the degrees of the fibres
  of two morphisms is one for those of their composition.

## References

* [Stacks Project, Tag 03J6](https://stacks.math.columbia.edu/tag/03J6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A finite locally free scheme over a field is finite and discrete. -/
@[ega "I 6.4.4" "(e) ⇒ (c′) and (b)", ega "II 6.1.7" "special case"]
private lemma finite_and_discreteTopology_of_isFiniteLocallyFreeOfRank {K : Type u} [Field K]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K)) (r : ℕ)
    (h : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r) : Finite Z ∧ DiscreteTopology Z := by
  have : IsAffineHom p := h.toIsAffineHom
  have : IsAffine Z := isAffine_of_isAffineHom p
  let : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  obtain ⟨hfin, -⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget p r rfl).mp h
  have : IsArtinianRing ↑Γ(Z, ⊤) := IsArtinianRing.of_finite K ↑Γ(Z, ⊤)
  have hdim : Ring.KrullDimLE 0 ↑Γ(Z, ⊤) :=
    Ring.krullDimLE_zero_iff.mpr fun I hI ↦ (IsArtinianRing.isPrime_iff_isMaximal I).mp hI
  have hdisc : DiscreteTopology (PrimeSpectrum ↑Γ(Z, ⊤)) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr ⟨inferInstance, hdim⟩
  have : Finite (Spec Γ(Z, ⊤) : Scheme.{u}) := inferInstanceAs (Finite (PrimeSpectrum ↑Γ(Z, ⊤)))
  exact ⟨Finite.of_equiv _ Z.isoSpec.hom.homeomorph.toEquiv.symm,
    Z.isoSpec.hom.homeomorph.discreteTopology_iff.mpr hdisc⟩

/-- A map with finite fibres to a finite set has a finite source. -/
private lemma finite_of_finite_fibers {A B : Type*} [Finite B] (f : A → B)
    (hf : ∀ b, Finite {a // f a = b}) : Finite A :=
  Finite.of_equiv (Σ b : B, {a // f a = b}) (Equiv.sigmaFiberEquiv f)

/-- The source of a morphism with discrete fibres to a discrete scheme is discrete. -/
private lemma discreteTopology_of_discreteTopology_fibers {X Y : Scheme.{u}} (p : X ⟶ Y)
    [DiscreteTopology Y] (h : ∀ y, DiscreteTopology (p.fiber y)) : DiscreteTopology X := by
  apply isDiscrete_univ_iff.mp
  simpa using (IsDiscrete.univ (X := Y)).preimage' p.continuous.continuousOn
    fun y ↦ isDiscrete_iff_discreteTopology.mpr
      ((p.fiberHomeo y).discreteTopology_iff.mp (h y))

/-- The source of a morphism with finite discrete fibres to a finite discrete scheme is affine. -/
private lemma isAffine_of_finite_discrete_fibers {X Y : Scheme.{u}} (p : X ⟶ Y) [Finite Y]
    [DiscreteTopology Y] (hfin : ∀ y, Finite (p.fiber y))
    (hdisc : ∀ y, DiscreteTopology (p.fiber y)) : IsAffine X := by
  have : Finite X := finite_of_finite_fibers p fun y ↦ by
    have : Finite (p.fiber y) := hfin y
    exact Finite.of_equiv (p.fiber y) (p.fiberHomeo y).toEquiv
  have : DiscreteTopology X := discreteTopology_of_discreteTopology_fibers p hdisc
  infer_instance

/-- A bound for the degrees of the fibres of a morphism of affine schemes is one for those of the
morphism of the spectra of the global sections. -/
private lemma boundsFiberDegrees_specMap_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (p : X ⟶ Y) (n : ℤ) (h : BoundsFiberDegrees p n) :
    BoundsFiberDegrees (Spec.map p.appTop) n :=
  boundsFiberDegrees_of_isPullback
    (IsPullback.of_horiz_isIso (CommSq.mk (by
      rw [Iso.inv_comp_eq, ← Category.assoc, Scheme.isoSpec_hom_naturality p, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]))) h

/-- If the degrees of the fibres of `Spec A ⟶ Spec B` are at most `n`, the fibre of `A` at every
maximal ideal of `B` has dimension at most `n`. -/
private lemma finite_and_finrank_fiber_le_of_boundsFiberDegrees {B A : Type u} [CommRing B]
    [CommRing A] [Algebra B A] (n : ℕ)
    (h : BoundsFiberDegrees (Spec.map (CommRingCat.ofHom (algebraMap B A))) (n : ℤ))
    (m : MaximalSpectrum B) :
    Module.Finite m.asIdeal.ResidueField (m.asIdeal.Fiber A) ∧
      Module.finrank m.asIdeal.ResidueField (m.asIdeal.Fiber A) ≤ n := by
  obtain ⟨r, hr, hrank⟩ := (boundsFiberDegrees_iff_field_baseChange _ (n : ℤ)).mp h
    m.asIdeal.ResidueField
    (Spec.map (CommRingCat.ofHom (algebraMap B m.asIdeal.ResidueField)))
  have h1 : DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r
      ((pullbackSpecIso B m.asIdeal.ResidueField A).inv ≫ pullback.fst _ _) :=
    MorphismProperty.RespectsIso.precomp _ _ _ hrank
  rw [pullbackSpecIso_inv_fst'] at h1
  obtain ⟨hfin, hfr⟩ :=
    ((DCAG.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module
      m.asIdeal.ResidueField (m.asIdeal.Fiber A) r).mp h1).finite_and_finrank_eq
  exact ⟨hfin, by rw [hfr]; exact_mod_cast hr⟩

/-- Let the degrees of the fibres of `p : W ⟶ T` be at most `n`, with `W` affine and `T` finite
locally free of rank `s` over a field. Then `W` is finite locally free over the field, of rank at
most `n s`. -/
private lemma exists_isFiniteLocallyFreeOfRank_comp {K : Type u} [Field K] {W T : Scheme.{u}}
    [IsAffine W] (p : W ⟶ T) (p₀ : T ⟶ Spec (.of K)) (n s : ℕ)
    (h₀ : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p₀ s)
    (hp : BoundsFiberDegrees p (n : ℤ)) :
    ∃ r ≤ n * s, DCAG.Morphisms.IsFiniteLocallyFreeOfRank (p ≫ p₀) r := by
  have : IsAffineHom p₀ := h₀.toIsAffineHom
  have : IsAffine T := isAffine_of_isAffineHom p₀
  let : Algebra K ↑Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p₀.appTop).hom.toAlgebra
  let : Algebra ↑Γ(T, ⊤) ↑Γ(W, ⊤) := p.appTop.hom.toAlgebra
  let : Algebra K ↑Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ (p ≫ p₀).appTop).hom.toAlgebra
  have : IsScalarTower K ↑Γ(T, ⊤) ↑Γ(W, ⊤) := .of_algebraMap_eq fun x =>
    congrArg (fun k => k.hom ((Scheme.ΓSpecIso (.of K)).inv.hom x)) (Scheme.Hom.comp_appTop p p₀)
  obtain ⟨hTfin, hTrank⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget p₀ s rfl).mp h₀
  have hpSpec : BoundsFiberDegrees
      (Spec.map (CommRingCat.ofHom (algebraMap ↑Γ(T, ⊤) ↑Γ(W, ⊤)))) (n : ℤ) :=
    boundsFiberDegrees_specMap_appTop p (n : ℤ) hp
  obtain ⟨hWfin, hWle⟩ := Algebra.finite_and_finrank_le_of_finrank_fiber_le (k := K)
    (B := ↑Γ(T, ⊤)) (A := ↑Γ(W, ⊤)) n
    fun mm ↦ finite_and_finrank_fiber_le_of_boundsFiberDegrees n hpSpec mm
  exact ⟨Module.finrank K ↑Γ(W, ⊤), by rw [← hTrank]; exact hWle,
    (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget (p ≫ p₀) _
      rfl).mpr ⟨hWfin, rfl⟩⟩

/-- **Stacks 03J6.** If the degrees of the fibres of `f` are at most `n ≥ 0` and those of the fibres
of `g` at most `m`, those of the fibres of `f ≫ g` are at most `n m`. -/
@[stacks 03J6]
theorem boundsFiberDegrees_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n m : ℤ)
    (hn : 0 ≤ n) (hf : BoundsFiberDegrees f n) (hg : BoundsFiberDegrees g m) :
    BoundsFiberDegrees (f ≫ g) (n * m) := by
  intro z
  obtain ⟨s, hs, hgs⟩ := hg z
  have hgsI : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (g.fiberToSpecResidueField z) s := hgs
  obtain ⟨hTfinite, hTdiscrete⟩ :=
    finite_and_discreteTopology_of_isFiniteLocallyFreeOfRank (g.fiberToSpecResidueField z) s hgsI
  have hp : BoundsFiberDegrees (pullback.snd f (g.fiberι z)) n :=
    boundsFiberDegrees_of_isPullback (IsPullback.of_hasPullback f (g.fiberι z)) hf
  have hpN : BoundsFiberDegrees (pullback.snd f (g.fiberι z)) ((n.toNat : ℕ) : ℤ) := by
    rwa [Int.toNat_of_nonneg hn]
  have hfib (t : (g.fiber z : Scheme.{u})) :
      Finite ((pullback.snd f (g.fiberι z)).fiber t) ∧
        DiscreteTopology ((pullback.snd f (g.fiberι z)).fiber t) := by
    obtain ⟨r, -, hr⟩ := hp t
    exact finite_and_discreteTopology_of_isFiniteLocallyFreeOfRank
      ((pullback.snd f (g.fiberι z)).fiberToSpecResidueField t) r hr
  have : IsAffine (pullback f (g.fiberι z)) :=
    isAffine_of_finite_discrete_fibers (pullback.snd f (g.fiberι z))
      (fun t ↦ (hfib t).1) fun t ↦ (hfib t).2
  obtain ⟨r, hrle, hrank⟩ := exists_isFiniteLocallyFreeOfRank_comp
    (pullback.snd f (g.fiberι z)) (g.fiberToSpecResidueField z) n.toNat s hgsI hpN
  refine ⟨r, ?_, ?_⟩
  · calc
      (r : ℤ) ≤ (n.toNat : ℤ) * (s : ℤ) := by exact_mod_cast hrle
      _ ≤ n * m := by rw [Int.toNat_of_nonneg hn]; exact mul_le_mul_of_nonneg_left hs hn
  · have h1 : DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r
        ((pullbackRightPullbackFstIso g (Z.fromSpecResidueField z) f).inv ≫
          pullback.snd f (pullback.fst g (Z.fromSpecResidueField z)) ≫
            pullback.snd g (Z.fromSpecResidueField z)) :=
      MorphismProperty.RespectsIso.precomp _ _ _ hrank
    rwa [pullbackRightPullbackFstIso_inv_snd_snd] at h1

end AlgebraicGeometry

end
