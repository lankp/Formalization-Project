/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/DifferentialsLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative differentials of a smooth morphism

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_relativeDifferentials`: for a smooth morphism `X
  ⟶ S`, the module `Ω_{X/S}` is finite locally free.
* `AlgebraicGeometry.exists_restrict_relativeDifferentials_iso_free`: over affine opens with
  standard smooth ring map of relative dimension `n` it is free of rank `n`.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- Let `U` and `V` be affine opens of `X` and `S` with `f(U) ⊆ V`. If the ring map `Γ(S, V) → Γ(X,
U)` is standard smooth of relative dimension `n`, the restriction of `Ω_{X/S}` to `U` is free of
rank `n`. -/
theorem exists_restrict_relativeDifferentials_iso_free
    (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) {n : ℕ}
    (hstd : (f.appLE V U hUV).hom.IsStandardSmoothOfRelativeDimension n) :
    ∃ ρ : Type u, Finite ρ ∧ Nat.card ρ = n ∧
      Nonempty ((Scheme.Hom.relativeDifferentials f).restrict U.ι ≅
        SheafOfModules.free.{u} ρ) := by
  classical
  have hqc : (Scheme.Hom.relativeDifferentials f).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials f
  have hUaff : IsAffine (U : Scheme.{u}) := hU
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have hsm : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, V) Γ(X, U) := hstd
  obtain ⟨ι, σ, _, _, P, hP⟩ := hsm.out
  let ρ : Type u := ULift.{u} ((Set.range P.map)ᶜ : Set ι)
  let b : Module.Basis ρ Γ(X, U) Ω[Γ(X, U)⁄Γ(S, V)] :=
    P.basisKaehler.reindex Equiv.ulift.symm
  refine ⟨ρ, inferInstance, ?_, ?_⟩
  · have hsum := Nat.card_congr (Equiv.Set.sumCompl (Set.range P.map))
    rw [Nat.card_sum, Nat.card_range_of_injective P.map_inj] at hsum
    rw [Nat.card_ulift, ← hP, show P.dimension = Nat.card ι - Nat.card σ from rfl]
    lia
  let eAff := (DCAG.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
    f hU hUV hV).choose
  let eSections : ModuleCat.of Γ(X, U) Γ(Scheme.Hom.relativeDifferentials f, U) ≅
      ModuleCat.of Γ(X, U) (ρ →₀ Γ(X, U)) := eAff ≪≫ b.repr.toModuleIso
  let eFree : (Scheme.Hom.relativeDifferentials f).restrict hU.fromSpec ≅
      SheafOfModules.free (R := (Spec Γ(X, U)).ringCatSheaf) ρ :=
    (DCAG.Modules.tildeIsoRestrictFromSpec (Scheme.Hom.relativeDifferentials f) hU).symm ≪≫
      (tilde.functor Γ(X, U)).mapIso eSections ≪≫ tildeFinsupp ρ
  have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
    rw [← hU.isoSpec_inv_ι, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hopen : IsOpenImmersion hU.isoSpec.hom := IsOpenImmersion.of_isIso _
  exact ⟨(Scheme.Modules.restrictFunctorCongr hcomp).symm.app _ ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app _ ≪≫
    (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso eFree ≪≫
    (DCAG.Modules.freeRestrictIso hU.isoSpec.hom ρ).symm⟩

/-- **Stacks 02G1.** The module of relative differentials of a smooth morphism is finite locally
free. -/
@[stacks 02G1 "differentials_finite_locally_free",
  ega "IV 17.15.15" "necessity: Ω loc free",
  ega "IV 17.10.2" "locally free",
  sga "1 II 4.3" "(ii) local freeness",
  ega "IV 17.15.5" "a) => c) (free)",
  sga "3 XI 1.9" "finite locally free"]
theorem Scheme.Hom.isFiniteLocallyFree_relativeDifferentials (f : X ⟶ S) [Smooth f] :
    SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf)
      (Scheme.Hom.relativeDifferentials f) := by
  refine (DCAG.Modules.isFiniteLocallyFree_iff_localGenerators _).mp fun x => ?_
  obtain ⟨V, hV, U, hU, hxU, hUV, hstd⟩ := Smooth.exists_isStandardSmooth f x
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have hsm : Algebra.IsStandardSmooth Γ(S, V) Γ(X, U) := hstd
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hsm.out
  have hdim : (f.appLE V U hUV).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨ρ, hρ, -, hiso⟩ := exists_restrict_relativeDifferentials_iso_free f hU hV hUV hdim
  exact ⟨U, hxU, ρ, hρ, hiso⟩

end AlgebraicGeometry

end
