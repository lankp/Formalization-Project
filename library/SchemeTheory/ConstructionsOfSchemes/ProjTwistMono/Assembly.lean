/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistMono/Assembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Basic

/-!
# The comparison maps on twists are isomorphisms

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings that is surjective in all
sufficiently large degrees, and let `𝒜` be generated in degree one over `𝒜 0`. The comparison map `θ
n` of twists is an isomorphism for every `n : ℤ` ([Stacks, Tag 01N1]).

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistMono.isIso_projMapData_twistMap`: Let a homomorphism of graded
  rings be surjective on homogeneous components of all large degrees, and let the source be
  generated in degree one over its part of degree zero.
* `DCAG.AlgebraicGeometry.ProjTwistMono.pullbackTwistIsoUnit`: The isomorphism of the structure
  sheaf with the `n`-th twist on `D₊(pq)` with `deg p = deg q + 1`, given by `(p/q)^n`.

## References

* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open Filter
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjTwistMono

universe u w w'

/-! ### The twist is the unit on a standard open of the degree-one ratio locus -/

section OneRing

variable {C : Type u} {ρ : Type w} [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
  (𝒞 : ℕ → ρ) [GradedRing 𝒞]

/-- The isomorphism of the structure sheaf with the `n`-th twist on `D₊(pq)` with `deg p = deg q +
1`, given by `(p/q)^n`. -/
noncomputable def pullbackTwistIsoUnit {p q : C} {e : ℕ} (hp : p ∈ 𝒞 (e + 1)) (hq : q ∈ 𝒞 e)
    (n : ℤ) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q)).ι).obj
        (twistingSheaf 𝒞 n) ≅
      SheafOfModules.unit
        (AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q)).toScheme.ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorIsoPullback
      (AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q)).ι).app (twistingSheaf 𝒞 n)).symm ≪≫
    isoUnitOfTriv ((GoodOpenClose.trivRestrict (AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q))
      (twistingSheaf 𝒞 n)
      (GoodOpenClose.ratioTriv 𝒞 hp hq (n := n) (c := n)
        (by rw [Nat.cast_one, mul_one]))).comp
        (homOfLE (AlgebraicGeometry.Scheme.Opens.ι_preimage_self
          (AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q))).ge))

/-- A point that omits two homogeneous elements `p` and `q` with `deg p = deg q + 1` lies in
`D₊(pq)`. -/
theorem mem_basicOpen_of_notMem {p q : C} (x : AlgebraicGeometry.Proj 𝒞)
    (hpx : p ∉ x.asHomogeneousIdeal) (hqx : q ∉ x.asHomogeneousIdeal) :
    x ∈ AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q) := by
  rw [AlgebraicGeometry.Proj.mem_basicOpen]
  exact fun hmul ↦ (x.isPrime.mem_or_mem hmul).elim hpx hqx

end OneRing

/-! ### The assertion -/

/-- The pullback of the `n`-th twist along `f` is trivial on `W` if `f` sends `W` into the standard
open `D₊(pq)` with `deg p = deg q + 1`. -/
private noncomputable def restrictPullbackTwistIsoUnit {C : Type u} {ρ : Type w} [CommRing C]
    [SetLike ρ C] [AddSubgroupClass ρ C] (𝒞 : ℕ → ρ) [GradedRing 𝒞] {X : Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Proj 𝒞) {p q : C} {e : ℕ} (hp : p ∈ 𝒞 (e + 1)) (hq : q ∈ 𝒞 e)
    (n : ℤ) {W : X.Opens} (hW : W ≤ f ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q)) :
    (Scheme.Modules.restrictFunctor W.ι).obj ((Scheme.Modules.pullback f).obj (twistingSheaf 𝒞 n))
      ≅ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  restrictPullbackIsoUnit f W (twistingSheaf 𝒞 n) (AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q))
    (X.homOfLE hW ≫ (f ∣_ AlgebraicGeometry.Proj.basicOpen 𝒞 (p * q)))
    (by rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])
    (pullbackTwistIsoUnit 𝒞 hp hq n)

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- Let a homomorphism of graded rings be surjective on homogeneous components of all large degrees,
and let the source be generated in degree one over its part of degree zero. The comparison map on
the `n`-th twist is an isomorphism for every `n` ([Stacks, Tag 01N1]). -/
@[stacks 01N1 "part (3): isomorphisms on all twists"]
theorem isIso_projMapData_twistMap (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Surjective (GradedRingHom.gradedAddHom ψ d))
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤) (n : ℤ) :
    IsIso ((ProjTwistCompare.projMapData 𝒜 ℬ ψ).twistMap n) := by
  have hepi := ProjTwistEpi.epi_projMapData_twistMap_of_eventually_surjective 𝒜 ℬ ψ hψ n
  refine isIso_of_isIso_restrict_locally _ fun x ↦ ?_
  obtain ⟨e₁, p₁, q₁, hp₁, hq₁, hp₁x, hq₁x⟩ :=
    (ProjShared.mem_ratioLocus_iff 𝒜 1
      ((ProjTwistCompare.projMapData 𝒜 ℬ ψ).hom.base x)).mp (by
        rw [ratioLocus_eq_top_of_adjoin_coe_degree_one 𝒜 hgen 1]
        exact Opens.mem_top _)
  have hxU : (ProjShared.mapDomain 𝒜 ℬ ψ).ι.base x ∈ ProjShared.mapDomain 𝒜 ℬ ψ := x.2
  obtain ⟨e₂, p₂, q₂, hp₂, hq₂, hp₂x, hq₂x⟩ :=
    (ProjShared.mem_ratioLocus_iff ℬ 1 ((ProjShared.mapDomain 𝒜 ℬ ψ).ι.base x)).mp
      (mapDomain_le_ratioLocus_one 𝒜 ℬ ψ hgen hxU)
  refine ⟨(ProjTwistCompare.projMapData 𝒜 ℬ ψ).hom ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen 𝒜 (p₁ * q₁) ⊓
    (ProjShared.mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (p₂ * q₂),
    ⟨mem_basicOpen_of_notMem 𝒜 _ hp₁x hq₁x, mem_basicOpen_of_notMem ℬ _ hp₂x hq₂x⟩,
    isIso_of_epi_of_trivializations _ (epi_restrictFunctor_map _ _ hepi) fun _ ↦
      ⟨⊤, Opens.mem_top _, ⟨trivOfIsoUnit ?_⟩, ⟨trivOfIsoUnit ?_⟩⟩⟩
  · exact restrictPullbackTwistIsoUnit 𝒜 _ hp₁ hq₁ n inf_le_left
  · exact restrictPullbackTwistIsoUnit ℬ _ hp₂ hq₂ n inf_le_right

end DCAG.AlgebraicGeometry.ProjTwistMono
