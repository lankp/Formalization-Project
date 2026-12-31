/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/NormalizedSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwoAffineCech.SectionCochain
public import SchemeTheory.ConstructionsOfSchemes.TwoAffineCech.SquareModel
public import Preliminaries.MoreOnAlgebra.FibreSpanningGenerator

/-!
# Sections of an invertible module with one-dimensional spaces of sections on the fibres

Let $X$ be a proper scheme over a field $k$ covered by two affine opens, let $A$ be a $k$-algebra,
and let $\mathcal{L}$ be an invertible module on $X_A$ with $H^1 = 0$ and $\dim H^0 = 1$ on every
fibre over $\operatorname{Spec} A$. A global section of $\mathcal{L}$ that is nonzero on every fibre
is a basis of the $A$-module $\Gamma(X_A, \mathcal{L})$, and such sections exist locally on
$\operatorname{Spec} A$.

## Main definitions

* `DCAG.TwoAffineCech.NonzeroAtFieldPoint`: the section is nonzero on a fibre.

## Main results

* `DCAG.TwoAffineCech.existsUnique_smul_eq_of_fibres`: such a section is a basis.
* `DCAG.TwoAffineCech.exists_section_ne_zero_on_fieldPoints`: local existence.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.FibreCohomology
open scoped TensorProduct

universe u

namespace DCAG.TwoAffineCech

variable {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [IsProper fX]
  (U : Cover.{u} → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))
  {A : Type u} [CommRing A] [Algebra k A] {XT : Scheme.{u}} (gT : XT ⟶ X)
  (fT : XT ⟶ Spec (.of A))
  (hT : IsPullback gT fT fX (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  (L : XT.Modules) [DCAG.Ample.IsInvertibleModule XT L]
  (h1 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
    (fibreCohomology fT L x 1) = 0)
  (h0 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
    (fibreCohomology fT L x 0) = 1)

/-- The section `s` of `L` is *nonzero over the prime `p`*: there is a homomorphism `A → K` to a
field with kernel `p` such that the pullback of `s` to the base change of `XT` to `K` is nonzero. -/
def NonzeroAtFieldPoint (s : Γ(L, ⊤)) (p : PrimeSpectrum A) : Prop :=
  ∃ (K : Type u) (_ : Field K) (φ : A →+* K) (_ : RingHom.ker φ = p.asIdeal) (X' : Scheme.{u})
    (f' : X' ⟶ Spec (.of K)) (g' : X' ⟶ XT),
    IsPullback g' f' fT (Spec.map (CommRingCat.ofHom φ)) ∧ pullbackGlobalSections g' L s ≠ 0

include hU hUaff hT h1 h0 in
/-- The spaces `κ(p) ⊗ H⁰(X_A, L)` are one-dimensional. -/
private theorem finrank_residueField_tensor_ker_eq_one (p : PrimeSpectrum A) :
    Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[A] LinearMap.ker (cechD fT (sqCover U gT) L)) = 1 := by
  rw [finrank_residueField_tensor_ker_cechD_of_isPullback fX U hU hUaff gT fT hT L h1 p]
  exact h0 _

include hU hUaff hT in
/-- The cocycle of a section that is nonzero over `p` is nonzero in `κ(p) ⊗ H⁰(X_A, L)`. -/
private theorem tmul_sectionCocycle_ne_zero (s : Γ(L, ⊤)) (p : PrimeSpectrum A)
    (hs : NonzeroAtFieldPoint fT L s p) :
    (1 : p.asIdeal.ResidueField) ⊗ₜ[A] sectionCocycle fT (sqCover U gT) L s ≠ 0 := by
  have hL : L.IsQuasicoherent :=
    DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : IsSeparated fT := isSeparated_of_isPullback' fX gT fT hT
  obtain ⟨K, _, φ, hker, X', f', g', hsq, hne⟩ := hs
  have h := tmul_ne_zero_of_pullbackGlobalSections_ne_zero φ fT f' g' hsq
    (sqCover U gT) L (isAffineOpen_sqCover fX U hUaff gT fT hT) (iSup_sqCover U hU gT) s hne
  exact fun h0 ↦ h (Module.tmul_eq_zero_of_ker φ _ p hker h0)

include hU hUaff hT h1 h0 in
/-- A section that is nonzero over every prime generates `H⁰(X_A, L)`. -/
private theorem span_sectionCocycle_eq_top (s : Γ(L, ⊤))
    (hs : ∀ p : PrimeSpectrum A, NonzeroAtFieldPoint fT L s p) :
    Submodule.span A {sectionCocycle fT (sqCover U gT) L s} = ⊤ := by
  have hfin := (projective_ker_cechD_of_isPullback fX U hU hUaff gT fT hT L h1).1
  refine Module.span_singleton_eq_top_of_fibres _ fun p ↦ ?_
  exact Module.span_singleton_eq_top_of_finrank_eq_one
    (finrank_residueField_tensor_ker_eq_one fX U hU hUaff gT fT hT L h1 h0 p)
    (tmul_sectionCocycle_ne_zero fX U hU hUaff gT fT hT L s p (hs p))

include hU hUaff hT h1 h0 in
/-- **A section `s` that is nonzero over every prime of `A` is a basis of `Γ(X_A, L)`**: every
global section is `a • s` for a unique `a` in `A`. -/
theorem existsUnique_smul_eq_of_fibres (s : Γ(L, ⊤))
    (hs : ∀ p : PrimeSpectrum A, NonzeroAtFieldPoint fT L s p)
    (t : Γ(L, ⊤)) :
    ∃! a : A, t = (DCAG.Cech.baseRingHom fT ⊤).hom a • s := by
  have hL : L.IsQuasicoherent :=
    DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : IsSeparated fT := isSeparated_of_isPullback' fX gT fT hT
  obtain ⟨hfin, hproj⟩ := projective_ker_cechD_of_isPullback fX U hU hUaff gT fT hT L h1
  have hspan := span_sectionCocycle_eq_top fX U hU hUaff gT fT hT L h1 h0 s hs
  have hcoc : ∀ a : A, sectionCocycle fT (sqCover U gT) L
      ((DCAG.Cech.baseRingHom fT ⊤).hom a • s) =
        a • sectionCocycle fT (sqCover U gT) L s := fun a ↦
    Subtype.ext (Subtype.ext (sectionCochain_smul fT (sqCover U gT) L a s))
  have hinj : Function.Injective (sectionCocycle fT (sqCover U gT) L) :=
    fun x y hxy ↦ sectionCochain_injective (sqCover U gT) L (iSup_sqCover U hU gT)
      (congrArg (fun z : LinearMap.ker (cechD fT (sqCover U gT) L) ↦
        altCochain fT (sqCover U gT) L z.1) hxy)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (hspan.symm ▸ Submodule.mem_top :
      sectionCocycle fT (sqCover U gT) L t ∈
        Submodule.span A {sectionCocycle fT (sqCover U gT) L s})
  refine ⟨a, hinj (ha.symm.trans (hcoc a).symm), fun b hb ↦ ?_⟩
  have hfree := Module.injective_smul_of_fibres _ hspan
    (finrank_residueField_tensor_ker_eq_one fX U hU hUaff gT fT hT L h1 h0)
  refine hfree ?_
  change b • _ = a • _
  exact (hcoc b).symm.trans ((congrArg _ hb.symm).trans ha.symm)

include hU hUaff hT h1 h0 in
/-- Every prime of `A` has a neighbourhood with a section whose cocycle is nonzero in
`κ(p) ⊗ H⁰(X_A, L)` for all `p` in it. -/
private theorem exists_section_tmul_ne_zero (y : PrimeSpectrum A) :
    ∃ (s : Γ(L, ⊤)) (O : Set (PrimeSpectrum A)), IsOpen O ∧ y ∈ O ∧
      ∀ p ∈ O, (1 : p.asIdeal.ResidueField) ⊗ₜ[A] sectionCocycle fT (sqCover U gT) L s ≠ 0 := by
  have hL : L.IsQuasicoherent :=
    DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : IsSeparated fT := isSeparated_of_isPullback' fX gT fT hT
  obtain ⟨hfin, -⟩ := projective_ker_cechD_of_isPullback fX U hU hUaff gT fT hT L h1
  set M := LinearMap.ker (cechD fT (sqCover U gT) L)
  have hdim := finrank_residueField_tensor_ker_eq_one fX U hU hUaff gT fT hT L h1 h0
  obtain ⟨m, hm⟩ : ∃ m : M, (1 : y.asIdeal.ResidueField) ⊗ₜ[A] m ≠ 0 := by
    by_contra h
    push Not at h
    have hid : (LinearMap.id : y.asIdeal.ResidueField ⊗[A] M →ₗ[y.asIdeal.ResidueField] _) = 0 := by
      ext m
      exact h m
    have : Subsingleton (y.asIdeal.ResidueField ⊗[A] M) :=
      subsingleton_of_forall_eq 0 (LinearMap.congr_fun hid)
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans (hdim y))
  obtain ⟨s, rfl⟩ := exists_sectionCocycle_eq fT (sqCover U gT) L (iSup_sqCover U hU gT) m
  refine ⟨s, _, Module.isOpen_setOf_span_tmul_eq_top _,
    Module.span_singleton_eq_top_of_finrank_eq_one (hdim y) hm, fun p hp h ↦ ?_⟩
  have hp' : Submodule.span p.asIdeal.ResidueField
      {(1 : p.asIdeal.ResidueField) ⊗ₜ[A] sectionCocycle fT (sqCover U gT) L s} = ⊤ := hp
  rw [h, Submodule.span_zero_singleton] at hp'
  have := hdim p
  rw [← finrank_top, ← hp', finrank_bot] at this
  exact zero_ne_one this

include hU hUaff hT h1 h0 in
/-- **Sections that are nonzero on the fibres exist locally**: every prime `y` of `A` has an open
neighbourhood `O` with a global section of `L` whose pullback to the base change of `XT` to a field
`K` is nonzero for all homomorphisms `A → K` with kernel in `O`. -/
theorem exists_section_ne_zero_on_fieldPoints (y : PrimeSpectrum A) :
    ∃ (s : Γ(L, ⊤)) (O : Set (PrimeSpectrum A)), IsOpen O ∧ y ∈ O ∧
      ∀ (K : Type u) [Field K] (φ : A →+* K) (p : PrimeSpectrum A), p ∈ O →
        RingHom.ker φ = p.asIdeal → ∀ {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of K)) (g' : X' ⟶ XT),
          IsPullback g' f' fT (Spec.map (CommRingCat.ofHom φ)) →
            pullbackGlobalSections g' L s ≠ 0 := by
  have hL : L.IsQuasicoherent :=
    DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : IsSeparated fT := isSeparated_of_isPullback' fX gT fT hT
  obtain ⟨s, O, hO, hyO, hs⟩ := exists_section_tmul_ne_zero fX U hU hUaff gT fT hT L h1 h0 y
  refine ⟨s, O, hO, hyO, fun K _ φ p hp hker X' f' g' hsq ↦ ?_⟩
  have := flat_cech_of_isPullback fX U hUaff gT fT hT L 1
  exact pullbackGlobalSections_ne_zero_of_tmul_ne_zero φ fT f' g' hsq (sqCover U gT) L
    (isAffineOpen_sqCover fX U hUaff gT fT hT)
    (surjective_cechD_of_isPullback fX U hU hUaff gT fT hT L h1) s
    (Module.tmul_ne_zero_of_ker φ _ p hker (hs p hp))

end DCAG.TwoAffineCech
