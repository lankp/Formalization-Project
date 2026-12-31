/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/AffineFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.CommutativeAlgebra.Support.Fiber
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper

/-!
# The support of a module on a fibre of affine schemes

Let `f : X ⟶ S` be a morphism of affine schemes, `ℱ` a quasi-coherent `𝒪_X`-module of finite type
and `s` a point of `S` with prime `r`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.fiberToSpecΓ`: the map from the fibre over `s` to `Spec Γ(X, ⊤)`.
* `AlgebraicGeometry.suppFiberHomeomorph`: the support of `ℱ` on the fibre is homeomorphic to the
  part of the support of `Γ(X, ℱ)` over `r`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.range_fiberToSpecΓ`: the image of the fibre is the set of primes
  over `r`.
* `AlgebraicGeometry.topologicalKrullDimAt_supp_fiber`: the dimension of the support of `ℱ` on a
  fibre, at a point.

## References

* [Stacks Project, Tag 056I](https://stacks.math.columbia.edu/tag/056I)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace TensorProduct

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} [IsAffine X] [IsAffine S]

/-- The prime of a point `x` of an affine scheme `X` is its image under `X ≅ Spec Γ(X, ⊤)`. -/
theorem primeIdealOf_top (x : X) :
    (isAffineOpen_top X).primeIdealOf ⟨x, by simp⟩ = X.isoSpec.hom x := by
  change (⊤ : X.Opens).toSpecΓ ⟨x, by simp⟩ = X.isoSpec.hom x
  rw [Scheme.Opens.toSpecΓ_top, Scheme.isoSpec_hom]
  exact Scheme.Hom.comp_apply _ _ _

/-- For a morphism `f : X ⟶ S` of affine schemes, the prime of `f x` is the preimage of the prime of
`x`. -/
theorem comap_algebraMap_isoSpec_hom (f : X ⟶ S) [Algebra Γ(S, ⊤) Γ(X, ⊤)]
    (halg : algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) = f.appTop.hom) (x : X) :
    PrimeSpectrum.comap (algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)))
        (X.isoSpec.hom x) = S.isoSpec.hom (f x) := by
  rw [halg]
  change Spec.map f.appTop (X.isoSpec.hom x) = _
  rw [← Scheme.Hom.comp_apply, Scheme.isoSpec_hom_naturality f, Scheme.Hom.comp_apply]

/-! ### The fibre as a set of primes -/

/-- The map from the fibre of `f` over `s` to `Spec Γ(X, ⊤)`. -/
def Scheme.Hom.fiberToSpecΓ (f : X ⟶ S) (s : S) (w : f.fiber s) :
    PrimeSpectrum Γ(X, (⊤ : X.Opens)) :=
  X.isoSpec.hom (f.fiberι s w)

omit [IsAffine S] in
/-- The map `fiberToSpecΓ` is a topological embedding. -/
theorem Scheme.Hom.isEmbedding_fiberToSpecΓ (f : X ⟶ S) (s : S) :
    Topology.IsEmbedding (f.fiberToSpecΓ s) :=
  (Scheme.homeoOfIso X.isoSpec).isEmbedding.comp (f.fiberι s).isEmbedding

/-- The image of the fibre over `s` in `Spec Γ(X, ⊤)` is the set of primes over the prime of `s`. -/
theorem Scheme.Hom.range_fiberToSpecΓ (f : X ⟶ S) [Algebra Γ(S, ⊤) Γ(X, ⊤)]
    (halg : algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) = f.appTop.hom) (s : S)
    (r : Ideal Γ(S, (⊤ : S.Opens))) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r) :
    Set.range (f.fiberToSpecΓ s) =
      PrimeSpectrum.comap (algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens))) ⁻¹'
        {(⟨r, ‹_›⟩ : PrimeSpectrum Γ(S, (⊤ : S.Opens)))} := by
  have hs : S.isoSpec.hom s = (⟨r, ‹_›⟩ : PrimeSpectrum Γ(S, (⊤ : S.Opens))) :=
    PrimeSpectrum.ext hr
  ext p
  have hinv : X.isoSpec.hom (X.isoSpec.inv p) = p :=
    (Scheme.homeoOfIso X.isoSpec).apply_symm_apply p
  have hrange (y : X) : y ∈ Set.range (f.fiberι s) ↔ f y = s := Set.ext_iff.1 (f.range_fiberι s) y
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    have hfw := (hrange _).1 (Set.mem_range_self w)
    change PrimeSpectrum.comap _ (X.isoSpec.hom (f.fiberι s w)) = _
    rw [comap_algebraMap_isoSpec_hom f halg, hfw, hs]
  · intro hp
    have hy : f (X.isoSpec.inv p) = s := by
      refine (Scheme.homeoOfIso S.isoSpec).injective ?_
      change S.isoSpec.hom _ = S.isoSpec.hom s
      rw [← comap_algebraMap_isoSpec_hom f halg, hinv, hs]
      exact hp
    obtain ⟨w, hw⟩ := (hrange _).2 hy
    refine ⟨w, ?_⟩
    change X.isoSpec.hom (f.fiberι s w) = p
    rw [hw, hinv]

/-- The dimension of the fibre over `s` is that of the set of primes of `Γ(X, ⊤)` over the prime of
`s`. -/
theorem Scheme.Hom.topologicalKrullDim_fiber_eq (g : X ⟶ S) [Algebra Γ(S, ⊤) Γ(X, ⊤)]
    (halg : algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) = g.appTop.hom) (s : S)
    (r : Ideal Γ(S, (⊤ : S.Opens))) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r) :
    topologicalKrullDim (g.fiber s) =
      topologicalKrullDim ↥(PrimeSpectrum.comap
        (algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens))) ⁻¹'
          {(⟨r, ‹_›⟩ : PrimeSpectrum Γ(S, (⊤ : S.Opens)))}) :=
  IsHomeomorph.topologicalKrullDim_eq _
    (((g.isEmbedding_fiberToSpecΓ s).toHomeomorph).trans
      (Homeomorph.setCongr (g.range_fiberToSpecΓ halg s r hr))).isHomeomorph

/-! ### The support on the fibre -/

variable (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

omit [SheafOfModules.IsFiniteType F] in
/-- A point `x` of an affine scheme lies in `Supp ℱ` if and only if its prime lies in `Supp Γ(X,
ℱ)`, for `ℱ` quasi-coherent. -/
theorem mem_support_sections_iff_mem_supp_top (x : X) :
    X.isoSpec.hom x ∈ Module.support Γ(X, (⊤ : X.Opens)) Γ(F, (⊤ : X.Opens)) ↔
      x ∈ SheafOfModules.supp F := by
  rw [← primeIdealOf_top x]
  exact Scheme.Modules.mem_support_sections_iff_mem_supp F ⟨⊤, isAffineOpen_top X⟩ x (by simp)

omit [IsAffine S] in
/-- The support of `ℱ` on the fibre over `s` is the preimage of `Supp Γ(X, ℱ)` under `fiberToSpecΓ`.
-/
theorem supp_pullback_fiberι_eq_preimage (s : S) :
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) =
      f.fiberToSpecΓ s ⁻¹' Module.support Γ(X, (⊤ : X.Opens)) Γ(F, (⊤ : X.Opens)) := by
  rw [DCAG.Modules.supp_pullback (f.fiberι s) F]
  ext w
  exact (mem_support_sections_iff_mem_supp_top F (f.fiberι s w)).symm

/-- The image in `Spec Γ(X, ⊤)` of the support of `ℱ` on the fibre over `s` is the part of `Supp
Γ(X, ℱ)` over the prime of `s`. -/
theorem image_supp_pullback_fiberι [Algebra Γ(S, ⊤) Γ(X, ⊤)]
    (halg : algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) = f.appTop.hom) (s : S)
    (r : Ideal Γ(S, (⊤ : S.Opens))) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r) :
    f.fiberToSpecΓ s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) =
      Module.fiberSupport Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens))
        Γ(F, (⊤ : X.Opens)) r := by
  rw [supp_pullback_fiberι_eq_preimage f F s, Set.image_preimage_eq_inter_range,
    f.range_fiberToSpecΓ halg s r hr, Module.fiberSupport]

/-- The support of `ℱ` on the fibre over `s` is homeomorphic to the part of `Supp Γ(X, ℱ)` over the
prime of `s`. -/
def suppFiberHomeomorph [Algebra Γ(S, ⊤) Γ(X, ⊤)]
    (halg : algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) = f.appTop.hom) (s : S)
    (r : Ideal Γ(S, (⊤ : S.Opens))) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r) :
    ↥(SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F)) ≃ₜ
      ↥(Module.fiberSupport Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) Γ(F, (⊤ : X.Opens)) r) :=
  ((f.isEmbedding_fiberToSpecΓ s).homeomorphImage
      (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F))).trans
    (Homeomorph.setCongr (image_supp_pullback_fiberι f F halg s r hr))

/-- The dimension at `x` of the support of `ℱ` on the fibre through `x` is the dimension at the
prime of `x` of the part of `Supp Γ(X, ℱ)` over the prime of `f x`. -/
theorem topologicalKrullDimAt_supp_fiber [Algebra Γ(S, ⊤) Γ(X, ⊤)]
    (halg : algebraMap Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) = f.appTop.hom) (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (r : Ideal Γ(S, (⊤ : S.Opens))) [r.IsPrime] (hr : (S.isoSpec.hom (f x)).asIdeal = r)
    (p : Ideal Γ(X, (⊤ : X.Opens))) [p.IsPrime] (hp : (X.isoSpec.hom x).asIdeal = p)
    (hmem : (⟨p, ‹_›⟩ : PrimeSpectrum Γ(X, (⊤ : X.Opens))) ∈
      Module.fiberSupport Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens)) Γ(F, (⊤ : X.Opens)) r) :
    topologicalKrullDimAt ↥(SheafOfModules.supp
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) ⟨f.asFiber x, hx⟩ =
      topologicalKrullDimAt ↥(Module.fiberSupport Γ(S, (⊤ : S.Opens)) Γ(X, (⊤ : X.Opens))
        Γ(F, (⊤ : X.Opens)) r) ⟨⟨p, ‹_›⟩, hmem⟩ := by
  refine (topologicalKrullDimAt_eq_of_homeomorph
    (suppFiberHomeomorph f F halg (f x) r hr) ⟨f.asFiber x, hx⟩).trans ?_
  refine congrArg _ (Subtype.ext ?_)
  change X.isoSpec.hom (f.fiberι (f x) (f.asFiber x)) =
    (⟨p, ‹_›⟩ : PrimeSpectrum Γ(X, (⊤ : X.Opens)))
  rw [Scheme.Hom.fiberι_asFiber]
  exact PrimeSpectrum.ext hp

end AlgebraicGeometry
