/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/MorphismProperty/StandardFpqcRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.MorphismProperty.RingHomPi
public import SchemeTheory.TopologiesOnSchemes.Fpqc.StandardRefinement

/-!
# Standard fpqc refinements over an affine open

Over an affine open `V` of the target, an fpqc covering of a scheme has a finite refinement by
affine schemes that are flat over `V` and open in members of the covering.  The map from the
sections over `V` to the product of their coordinate rings is faithfully flat.

## Main results

* `AlgebraicGeometry.exists_standardFpqcCovering_over_affineOpen`: the statement above.
* `AlgebraicGeometry.exists_comap_appTop_eq`: a family of morphisms of affine schemes that is
  surjective together is so on the prime spectra of the global sections.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- For morphisms `g i : T i ⟶ R` of affine schemes whose images cover `R`, every prime ideal of
`Γ(R, ⊤)` is the preimage of a prime ideal of some `Γ(T i, ⊤)`. -/
lemma exists_comap_appTop_eq {R : Scheme.{u}} [IsAffine R] {I : Type v}
    {T : I → Scheme.{u}} [∀ i, IsAffine (T i)] (g : ∀ i, T i ⟶ R)
    (hg : (⋃ i, Set.range (g i)) = Set.univ) (p : PrimeSpectrum Γ(R, ⊤)) :
    ∃ (i : I) (q : PrimeSpectrum Γ(T i, ⊤)), PrimeSpectrum.comap ((g i).appTop.hom) q = p := by
  have hx : R.isoSpec.inv.base p ∈ ⋃ i, Set.range (g i) := hg ▸ trivial
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, (T i).isoSpec.hom.base z, ?_⟩
  have hnat := congrArg (fun k : Scheme.Hom (T i) (Spec Γ(R, ⊤)) ↦ k.base z)
    (Scheme.isoSpec_hom_naturality (g i))
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, Scheme.Hom.comp_apply,
    Spec.map_base] at hnat
  change PrimeSpectrum.comap ((g i).appTop.hom) ((T i).isoSpec.hom.base z) =
    R.isoSpec.hom.base ((g i).base z) at hnat
  rw [hz] at hnat
  have hp : R.isoSpec.hom.base (R.isoSpec.inv.base p) = p :=
    Scheme.inv_hom_apply R.isoSpec p
  rwa [hp] at hnat

/-- Let `U` be an fpqc covering of `S` and `V` an affine open of `S`.  There are finitely many
affine schemes `Spec (A k)`, flat over `V` and together surjective to it, with open immersions over
`S` into members of `U`, such that the ring map from the sections of `V` to `∏ A k` is faithfully
flat. See also [SGA, 3 VIB 11.9.1]. -/
theorem exists_standardFpqcCovering_over_affineOpen {S : Scheme.{u}}
    (U : PreZeroHypercover.{v} S) (hU : U.presieve₀ ∈ Scheme.fpqcPrecoverage S)
    (V : S.affineOpens) :
    ∃ (n : ℕ) (A : Fin n → CommRingCat.{u}) (g : ∀ k, Spec (A k) ⟶ V.1.toScheme)
      (a : Fin n → U.I₀) (t : ∀ k, Spec (A k) ⟶ U.X (a k)),
      (∀ k, Flat (g k)) ∧
      (⋃ k, Set.range (g k)) = Set.univ ∧
      (∀ k, IsOpenImmersion (t k)) ∧
      (∀ k, t k ≫ U.f (a k) = g k ≫ V.1.ι) ∧
      (RingHom.pi fun k ↦ (g k).appTop.hom).FaithfullyFlat := by
  classical
  have hVaff : IsAffine (V.1.toScheme) := V.2
  obtain ⟨W, refinement, hWfin, -, hWopen⟩ :=
    exists_finite_affineCover_flat_refinement_over_affineOpen U hU V
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W.I₀
  have hjs : Scheme.JointlySurjective (Scheme.precoverage (@Flat.{u})) :=
    Scheme.instJointlySurjectivePrecoverage ..
  have hcov : (⋃ k : Fin n, Set.range (W.f (e.symm k))) = Set.univ :=
    (W.reindex e.symm).cover.iUnion_range
  let h (k : Fin n) : Spec (W.X (e.symm k)) ⟶ pullback V.1.ι (U.f (refinement.s₀ (e.symm k))) :=
    refinement.h₀ (e.symm k)
  have hh (k : Fin n) : IsOpenImmersion (h k) := hWopen (e.symm k)
  have hfst (k : Fin n) : h k ≫ pullback.fst _ _ = W.f (e.symm k) := refinement.w₀ (e.symm k)
  refine ⟨n, fun k ↦ W.X (e.symm k), fun k ↦ W.f (e.symm k), fun k ↦ refinement.s₀ (e.symm k),
    fun k ↦ h k ≫ pullback.snd _ _, fun k ↦ W.map_prop _, hcov, fun k ↦ inferInstance,
    fun k ↦ ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hfst]
  · have hflat : ∀ k : Fin n, ((W.f (e.symm k)).appTop.hom).Flat := fun k ↦ by
      have : Flat (W.f (e.symm k)) := W.map_prop _
      exact Scheme.Hom.flat_appTop (W.f (e.symm k))
    exact RingHom.FaithfullyFlat.pi
      (S := fun k ↦ (Γ(Spec (W.X (e.symm k)), ⊤) : Type u))
      (fun k ↦ (W.f (e.symm k)).appTop.hom) hflat
      (exists_comap_appTop_eq (fun k ↦ W.f (e.symm k)) hcov)

end AlgebraicGeometry
