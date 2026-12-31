/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/BoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.Tags.StacksAttribute

/-!
# Projective resolutions of bounded above complexes

In an abelian category with enough projectives, every cochain complex whose cohomology vanishes in
large degrees has a bounded above resolution by projective objects.

## Main definitions

* `CochainComplex.ProjectiveResolutionLE`: a projective resolution of a complex that vanishes in
  degrees `> a`.

## Main results

* `CochainComplex.exists_projectiveResolutionLE_epi`
* `CochainComplex.exists_projectiveResolutionLE`

## References

* [Stacks Project, Tag 0644](https://stacks.math.columbia.edu/tag/0644)
* [Stacks Project, Tag 0646](https://stacks.math.columbia.edu/tag/0646)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- A projective resolution of a cochain complex `K` that vanishes in degrees `> a`: a complex of
projective objects, zero in degrees `> a`, with a quasi-isomorphism to `K`; see
[Stacks, Tag 0644]. -/
structure ProjectiveResolutionLE (K : CochainComplex C ℤ) (a : ℤ) where
  /-- The complex of projective objects. -/
  complex : CochainComplex C ℤ
  /-- Each term of the complex is projective. -/
  projective : ∀ n, Projective (complex.X n)
  /-- The complex vanishes in degrees `> a`. -/
  boundedAbove : complex.IsStrictlyLE a
  /-- The morphism to `K`. -/
  α : complex ⟶ K
  /-- The morphism to `K` is a quasi-isomorphism. -/
  quasiIso : QuasiIso α

omit [Abelian C] in
private lemma exists_projective_epi [EnoughProjectives C] (X : C) :
    ∃ (Y : C) (_ : isProjective C Y) (p : Y ⟶ X), Epi p :=
  ⟨Projective.over X, inferInstanceAs (Projective _), Projective.π X, inferInstance⟩

private instance : (isProjective C).ContainsZero where
  exists_zero := ⟨_, isZero_zero C, inferInstanceAs (Projective _)⟩

variable [EnoughProjectives C]

/-- If `C` has enough projectives, then a complex `K` that vanishes in degrees `> a` has a
projective resolution that vanishes in degrees `> a` and maps to `K` by an epimorphism in each
degree. -/
@[stacks 0646 "(3)"]
theorem exists_projectiveResolutionLE_epi (a : ℤ) (K : CochainComplex C ℤ)
    (hK : K.IsStrictlyLE a) : ∃ P : ProjectiveResolutionLE K a, ∀ n : ℤ, Epi (P.α.f n) := by
  obtain ⟨P, α, hα, hq, hP, ha⟩ :=
    (exists_quasiIso_prop (isProjective C) exists_projective_epi a).1 K
  exact ⟨⟨P, hP, ha, α, hq⟩, hα⟩

/-- If `C` has enough projectives, then a complex whose cohomology vanishes in large degrees has a
bounded above projective resolution. -/
@[stacks 0646 "(2)"]
theorem exists_projectiveResolutionLE (K : CochainComplex C ℤ)
    (hK : ∃ M : ℤ, ∀ n : ℤ, M ≤ n → IsZero (K.homology n)) :
    ∃ N : ℤ, Nonempty (ProjectiveResolutionLE K N) := by
  obtain ⟨M, hM⟩ := hK
  have : K.IsLE M := (K.isLE_iff M).2 fun n hn ↦
    (K.exactAt_iff_isZero_homology n).2 (hM n hn.le)
  obtain ⟨P, α, hq, hP, ha⟩ :=
    (exists_quasiIso_prop (isProjective C) exists_projective_epi M).2 K
  exact ⟨M, ⟨⟨P, hP, ha, α, hq⟩⟩⟩

end CochainComplex

end
