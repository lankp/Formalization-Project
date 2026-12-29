/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnTarget/RegularImmersionFpqc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcPlumbing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import Preliminaries.MoreOnAlgebra.Descent
public import Preliminaries.MoreOnAlgebra.LocallySpanned

/-!
# The regularity conditions on a quasi-compact immersion are fpqc local on the target

Let `i : Z ⟶ X` be a quasi-compact immersion of schemes. Stacks tag 0694 asserts that each of the
three conditions Koszul-regular, `H₁`-regular and quasi-regular of Stacks tag 063J is local on
the target for the fpqc topology. This file proves that, for all three conditions at once.

The quasi-compactness qualifier is not in the statement of Stacks tag 0694, and it is not forced
by the `AlgebraicGeometry.Scheme.Hom.ker` API on which the affine criteria of Stacks tags 063D and
063G rest: that API is applied to the canonical *closed* factor of the immersion, and a closed
immersion is affine, hence quasi-compact, whatever the immersion it factors. The qualifier is
consumed in exactly one place, descending the property of *being an immersion* along a surjective
flat quasi-compact morphism, which is Stacks tag 02L8
(`AlgebraicGeometry.isImmersion_inf_quasiCompact_descendsAlong`) and is known only for
quasi-compact immersions. It is in fact false without that qualifier, so the qualifier cannot be
dropped from the clauses below: the coproduct over the primes of the closed immersions
`Spec 𝔽ₚ ⟶ Spec ℤ` is not an immersion, while its base change along the fpqc covering
`Spec (∏ₚ ℤₚ) ⟶ Spec ℤ` is a regular immersion. The module docstring of
`StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersionFpqcOfImmersion` has the
details, and
`StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersionFpqcCounterexample`
formalizes its two self-contained halves: that the range of the morphism is not locally closed,
so the morphism is not an immersion, and that `ℤ ⟶ ∏ₚ ℤₚ` is faithfully flat, so the covering is
an fpqc covering. For a morphism already known to be an immersion the argument of this
file therefore runs with no quasi-compactness at all; that is
`AlgebraicGeometry.immersionProperty_iff_of_fpqcZeroHypercover` in
`StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersionFpqcOfImmersion`, and the
fppf clauses of `StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.RegularImmersionFppf`
remove the qualifier outright by replacing Stacks tag 02L8 with its fppf form, Stacks tag 02YM;
the étale clauses of `StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.RegularImmersion` are the
special case of those for an étale covering. The fppf form is the strongest true reading of the
tag: it keeps the tag's quantification over an arbitrary morphism and shrinks only the topology,
and it cannot be enlarged back to fpqc.

## Implementation notes

The criterion of Stacks tag 02KP that `DCAG.Descent.isLocalAtTarget_fpqcPrecoverage` supplies
reduces fpqc locality to Zariski locality, stability under flat base change, and descent along
surjective flat quasi-compact morphisms. The three conditions enter only through a predicate on
finite families of elements of a commutative ring, so the whole argument is carried out once,
uniformly in that predicate and in the condition on immersions it induces; the three clauses are
then three instantiations. What the instantiation has to supply is
`AlgebraicGeometry.KerGeneratedBy`-form of the condition on immersions, which is parts (2), (3)
and (4) of Stacks tag 063G composed with the independence of the chosen open of Stacks tag 063J,
and the stability of the family predicate under flat ring maps; both are available for each of
the three conditions.

The uniform argument has three ingredients beyond what
`SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion` provides.

The first is the affine dictionary `kerGeneratedBy_iff_isLocallySpannedBy`: over an affine scheme
the affine-open condition on the kernel of a quasi-compact morphism is the condition of Stacks
tag 07CV on the single ideal `ker Γ(X) → Γ(Z)`. The zero locus of that ideal is the closure of
the image (`AlgebraicGeometry.Scheme.Hom.support_ker`), which matches the two ranges of
quantification; the passage between an arbitrary affine open and a principal localization is
`AlgebraicGeometry.exists_basicOpen_le_affine_inter` together with
`AlgebraicGeometry.Scheme.IdealSheafData.map_ideal`, which computes the kernel on a smaller
affine open as the extension of the kernel on a larger one, and the generating family is carried
along by flatness of the restriction.

The second is the descent step, which the dictionary reduces to Stacks tag 068N: for a closed
immersion into an affine scheme and a faithfully flat morphism of affine schemes, the kernel of
the base change is the extension of the kernel (`DCAG.Flatness.ker_inl_of_isPushout` applied to
the cocartesian square of global sections of a cartesian square of affine schemes), so the
conclusion is exactly that the condition of Stacks tag 07CV descends along the faithfully flat
map of global sections.

The third is gluing, `kerGeneratedBy_of_forall_affine_pullback`: the affine-open condition is
local on the target by construction, so it follows from the condition on the base changes along
the inclusions of a family of affine opens covering the target, the kernels being compared by
`AlgebraicGeometry.Scheme.ker_ideal_of_isPullback_of_isOpenImmersion`.

Zariski locality is not reproved: it is
`DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_resLE` and
`DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_resLE` with their two
companions, which is why the uniform statements take the two halves as hypotheses. Invariance
under an isomorphism of the ambient scheme, which those two halves do not give, comes for free:
an isomorphism is flat, so it is a case of flat base change.

## References

* [Stacks Project, Lemma 35.26.1 (Tag 0694)](https://stacks.math.columbia.edu/tag/0694)
* [Stacks Project, Lemma 34.2.6 (Tag 02KP)](https://stacks.math.columbia.edu/tag/02KP)
* [Stacks Project, Lemma 35.21.1 (Tag 02L8)](https://stacks.math.columbia.edu/tag/02L8)
* [Stacks Project, Definition 31.21.2 (Tag 063D)](https://stacks.math.columbia.edu/tag/063D)
* [Stacks Project, Lemma 31.20.3 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Definition 31.21.4 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Lemma 31.21.4 (Tag 067P)](https://stacks.math.columbia.edu/tag/067P)
* [Stacks Project, Definition 10.69.1 (Tag 07CV)](https://stacks.math.columbia.edu/tag/07CV)
* [Stacks Project, Lemma 15.8.10 (Tag 068N)](https://stacks.math.columbia.edu/tag/068N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace AlgebraicGeometry

universe u

variable {Seq : ∀ {A : Type u} [CommRing A] {r : ℕ}, (Fin r → A) → Prop}

/-! ### Transport of the family predicate along a ring isomorphism -/

/-- A predicate on finite families that is stable under flat ring homomorphisms is transported by
a ring isomorphism, an isomorphism being flat. -/
theorem seq_of_ringEquiv
    (hSeq : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat →
      ∀ {r : ℕ} (f : Fin r → A), Seq f → Seq fun i => φ (f i))
    {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) {r : ℕ} (f : Fin r → A)
    (hf : Seq f) : Seq fun i => e (f i) :=
  hSeq e.toRingHom (RingHom.Flat.of_bijective e.bijective) f hf

/-! ### The affine dictionary -/

/-- For a quasi-compact morphism into an affine scheme, a point in the closure of the image has
its prime ideal containing the kernel on global sections: the closure of the image is the support
of the kernel ideal sheaf, which over an affine open is the zero locus of the kernel there. -/
theorem ker_le_primeIdealOf_of_mem_closure_range {Z X : Scheme.{u}} (j : Z ⟶ X) [QuasiCompact j]
    [IsAffine X] (x : X) (hx : x ∈ closure (Set.range j.base)) :
    RingHom.ker (j.appTop).hom ≤
      ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal := by
  have htop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have hxs : x ∈ j.ker.support := by
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker]; exact hx
  have h2 := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (I := j.ker) (U := ⟨⊤, htop⟩) (by trivial)).mp hxs
  rw [Scheme.Hom.ker_apply] at h2
  exact (mem_zeroLocus_iff_le_primeIdealOf htop _ ⟨x, trivial⟩).mp h2

/-- Over an affine scheme, the kernel of a quasi-compact morphism on a basic open is the extension
of its kernel on global sections. -/
private theorem ker_app_basicOpen {Z X : Scheme.{u}} (j : Z ⟶ X) [QuasiCompact j] [IsAffine X]
    (g : Γ(X, ⊤)) :
    RingHom.ker (j.app (X.basicOpen g)).hom
      = (RingHom.ker (j.appTop).hom).map
        (X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op).hom := by
  have h1 := Scheme.IdealSheafData.map_ideal j.ker
    (U := ⟨X.basicOpen g, (isAffineOpen_top X).basicOpen g⟩) (V := ⟨⊤, isAffineOpen_top X⟩)
    (Subtype.coe_le_coe.mp le_top)
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at h1
  exact h1.symm

/-- **From the condition on one ideal to the affine-open condition.** Over an affine scheme, if
the kernel of a quasi-compact morphism `j` on global sections is locally spanned by a `Seq`-family
then the kernel of `j` on sections is generated by a `Seq`-family on an affine open around every
point of the closure of the image.

The witnessing affine open is the basic open of the element supplied by
`Ideal.IsLocallySpannedBy`, whose sections are a model of the principal localization there. -/
theorem kerGeneratedBy_of_isLocallySpannedBy
    (hSeq : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat →
      ∀ {r : ℕ} (f : Fin r → A), Seq f → Seq fun i => φ (f i))
    {Z X : Scheme.{u}} (j : Z ⟶ X) [QuasiCompact j] [IsAffine X]
    (h : (RingHom.ker (j.appTop).hom).IsLocallySpannedBy Seq) :
    KerGeneratedBy Seq j := by
  have htop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  intro x hx
  obtain ⟨g, hg, r, f, hseq, hspan⟩ := h _ (ker_le_primeIdealOf_of_mem_closure_range j x hx)
  have hV : IsAffineOpen (X.basicOpen g) := htop.basicOpen g
  have hxV : x ∈ X.basicOpen g :=
    (mem_basicOpen_iff_notMem_primeIdealOf htop g ⟨x, trivial⟩).mpr hg
  have _ := htop.isLocalization_basicOpen g
  let e : Localization.Away g ≃ₐ[Γ(X, ⊤)] Γ(X, X.basicOpen g) :=
    IsLocalization.algEquiv (Submonoid.powers g) _ _
  refine ⟨⟨X.basicOpen g, hV⟩, hxV, r, fun i => e (f i), ?_,
    seq_of_ringEquiv hSeq e.toRingEquiv f hseq⟩
  have halg : (X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op).hom
      = e.toRingEquiv.toRingHom.comp (algebraMap Γ(X, ⊤) (Localization.Away g)) := by
    ext a
    exact (e.commutes a).symm
  rw [ker_app_basicOpen, halg, ← Ideal.map_map, hspan, Ideal.map_span, ← Set.range_comp]
  rfl

end AlgebraicGeometry

end
