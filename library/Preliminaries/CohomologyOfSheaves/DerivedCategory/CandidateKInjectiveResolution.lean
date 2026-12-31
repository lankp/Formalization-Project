/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/CandidateKInjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
import Preliminaries.Tags.StacksAttribute

/-!
# The candidate for a K-injective resolution of a complex of modules

Let `F` be an unbounded complex of sheaves of modules on a space. Injective resolutions
`τ_{≥ -n} F ⟶ I_n` with degreewise split transition maps have a K-injective limit `lim I_n`, which
receives a canonical map from `F`. This map is a quasi-isomorphism only under a further hypothesis.

## Main definitions

* `DCAG.KInjective.CandidateKInjectiveResolution`: a compatible system of resolutions `I_n`.
* `DCAG.KInjective.CandidateKInjectiveResolution.canonicalMap`: the map `F ⟶ lim I_n`.

## Main results

* `DCAG.KInjective.nonempty_candidateKInjectiveResolution`: every complex has such a system.
* `DCAG.KInjective.CandidateKInjectiveResolution.isKInjective_limit`: the limit is K-injective.

## References

* [Stacks Project, Tag 071A](https://stacks.math.columbia.edu/tag/071A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.KInjective

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (F : CochainComplex (SheafOfModules.{u} O) ℤ)

/-- An inverse system of bounded below complexes of injectives which resolve the canonical
truncations of `F`. -/
structure CandidateKInjectiveResolution where
  /-- The complexes of the system. -/
  I : ℕ → CochainComplex (SheafOfModules.{u} O) ℤ
  /-- The resolutions of the canonical truncations of `F`. -/
  f : ∀ n : ℕ, F.truncGE (-(n : ℤ)) ⟶ I n
  /-- The transition maps. -/
  g : ∀ n : ℕ, I (n + 1) ⟶ I n
  /-- The resolutions are quasi-isomorphisms. -/
  quasiIso_f : ∀ n : ℕ, QuasiIso (f n)
  /-- The complex `I n` is zero in degrees `< -n`. -/
  strictlyGE_I : ∀ n : ℕ, (I n).IsStrictlyGE (-(n : ℤ))
  /-- The terms are injective. -/
  injective_I : ∀ (n : ℕ) (i : ℤ), Injective ((I n).X i)
  /-- The transition maps are split epimorphisms in each degree. -/
  splitEpi_g : ∀ (n : ℕ) (i : ℤ), IsSplitEpi ((g n).f i)
  /-- The resolutions are compatible with the transition maps. -/
  ladder : ∀ n : ℕ, F.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫ g n =
    F.πTruncGE (-(n : ℤ)) ≫ f n

/-- Every complex of sheaves of modules on a space has a candidate for a K-injective resolution. -/
@[stacks 071A]
theorem nonempty_candidateKInjectiveResolution : Nonempty (CandidateKInjectiveResolution O F) := by
  have := HasBinaryBiproducts.of_hasBinaryProducts (C := SheafOfModules.{u} O)
  have hprod (A B : SheafOfModules.{u} O) (hA : Injective A) (hB : Injective B) :
      isInjective (SheafOfModules.{u} O) (A ⊞ B) :=
    inferInstanceAs (Injective (A ⊞ B))
  have hP (A : SheafOfModules.{u} O) :
      ∃ B, ∃ (_ : isInjective (SheafOfModules.{u} O) B), ∃ i : A ⟶ B, Mono i :=
    let ⟨p⟩ := EnoughInjectives.presentation A
    ⟨p.J, p.injective, p.f, p.mono⟩
  obtain ⟨I, f, g, hf, -, hGE, hI, hsplit, hcomm⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncGE _ hprod hP F
  refine ⟨⟨I, f, g, hf, hGE, hI, fun n i ↦ ?_, hcomm⟩⟩
  obtain ⟨C, _, e, he⟩ := hsplit n i
  rw [show (g n).f i = e.hom ≫ biprod.fst from (Iso.inv_comp_eq e).1 he]
  infer_instance

namespace CandidateKInjectiveResolution

variable {O F} (R : CandidateKInjectiveResolution O F)

/-- The complexes `I n` are K-injective. -/
theorem isKInjective_I (n : ℕ) : (R.I n).IsKInjective := by
  have := R.strictlyGE_I n
  have := R.injective_I n
  exact CochainComplex.isKInjective_of_injective (R.I n) (-(n : ℤ))

/-- The limit of the complexes `I n` is K-injective. -/
theorem isKInjective_limit : (limit (Functor.ofOpSequence R.g)).IsKInjective :=
  isKInjective_limit_of_inverseSystem (Functor.ofOpSequence R.g) R.isKInjective_I fun n i ↦ by
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact R.splitEpi_g n i

/-- The canonical map `F ⟶ lim I n`. -/
@[stacks 071A]
def canonicalMap : F ⟶ limit (Functor.ofOpSequence R.g) :=
  limit.lift _ (Cone.mk F (NatTrans.ofOpSequence (fun n ↦ F.πTruncGE (-(n : ℤ)) ≫ R.f n) fun n ↦ by
    simp only [Functor.const_obj_map]
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (R.ladder n).symm))

/-- The canonical map followed by the `n`-th projection is `F ⟶ τ_{≥ -n} F ⟶ I n`. -/
theorem canonicalMap_comp_π (n : ℕ) :
    R.canonicalMap ≫ limit.π (Functor.ofOpSequence R.g) ⟨n⟩ = F.πTruncGE (-(n : ℤ)) ≫ R.f n :=
  limit.lift_π _ _

/-- The canonical map is determined by its composites with the projections. -/
theorem canonicalMap_unique (γ : F ⟶ limit (Functor.ofOpSequence R.g))
    (hγ : ∀ n : ℕ, γ ≫ limit.π (Functor.ofOpSequence R.g) ⟨n⟩ = F.πTruncGE (-(n : ℤ)) ≫ R.f n) :
    γ = R.canonicalMap :=
  limit.hom_ext fun ⟨n⟩ ↦ (hγ n).trans (R.canonicalMap_comp_π n).symm

end CandidateKInjectiveResolution

end DCAG.KInjective

end
