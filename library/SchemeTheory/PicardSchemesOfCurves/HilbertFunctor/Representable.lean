/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineFibresRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts.
-/
module

public import SchemeTheory.GroupoidSchemes.InvariantOpenSubgroupoid
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Affine
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.AffineFibres

/-!
# The Hilbert functor is representable if points of a fibre lie in an affine open

Let $X \to S$ be a separated morphism of schemes and $d$ a natural number such that any $d$ points
of a fibre lie in an affine open of $X$. The Hilbert functor $\mathrm{Hilb}^d_{X/S}$ is
representable by a scheme over $S$. In particular it is if $S$ is affine and $X$ is projective over
$S$.

## Main results

* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_forall_affineOpens`: representability is
  local on $S$.
* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_affineFibres`: the case of a separated
  morphism.
* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isProjectiveMorphism`: the case of a
  projective scheme over an affine scheme.

## Implementation notes

[Stacks, Tag 0B9A] does not assume that $X$ is separated over $S$, and is false as stated. Let $X$
be the affine line over $S = \mathbb{A}^1_k$ with a doubled origin, and $d = 1$. The inclusion of
one copy of $\mathbb{A}^1_k$ gives compatible points of the Hilbert functor over the schemes
$\mathrm{Spec}\, k[t]/(t^n)$. They would come from a point over $\mathrm{Spec}\, k[[t]]$ if the
functor were representable, but the only candidate is a section of
$X_{k[[t]]} \to \mathrm{Spec}\, k[[t]]$ whose image is not closed. It is enough that the families in
the affine opens of $X$ are closed in $X \times_S T$ (`DCAG.Hilbert.ClosedInAmbient`).

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
* [Stacks Project, Tag 0B9B](https://stacks.math.columbia.edu/tag/0B9B)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-- **The Hilbert functor of `X` over `S` is representable if that of `X ×_S V` over `V` is for
every affine open `V` of `S`.** -/
theorem exists_representsHilbertFunctorOfRank_of_forall_affineOpens (X : Over S) (d : ℕ)
    (h : ∀ V : S.affineOpens,
      Nonempty (Σ H : Over V.1.toScheme, RepresentsHilbertFunctorOfRank (baseRestrict X V.1) H d)) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) := by
  refine exists_representsHilbertFunctorOfRank_of_isOpenSubfunctor X d
    (fun V : S.affineOpens ↦ overOpen X d V.1)
    (fun V ↦ isOpenSubfunctor_overOpen X d V.1) (fun V ↦ ?_) (fun k _ g Z ↦ ?_)
  · obtain ⟨⟨H, hH⟩⟩ := h V
    exact ⟨(Over.map V.1.ι).obj H, ⟨overOpenRepresentableBy hH.representableBy⟩⟩
  · refine exists_mem_overOpen_of_specField X d (fun V : S.affineOpens ↦ V.1) (fun s ↦ ?_) k g Z
    obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
    exact ⟨⟨V, hV⟩, hsV⟩

/-- The Hilbert functor of `X` over an affine scheme `S` is representable if any `d` points of a
fibre lie in an affine open of `X` and the families of degree `d` in every open `U` of `X` are
closed in `X ×_S T`. -/
theorem exists_representsHilbertFunctorOfRank_of_affineFibres_of_closedInAmbient [IsAffine S]
    (X : Over S) (d : ℕ) (hc : ∀ U : X.left.Opens, ClosedInAmbient X d U)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) := by
  refine exists_representsHilbertFunctorOfRank_of_isOpenSubfunctor X d
    (fun U : X.left.affineOpens ↦ supportedIn X d U.1)
    (fun U ↦ isOpenSubfunctor_supportedIn X d U.1) (fun U ↦ ?_) (fun k _ g Z ↦ ?_)
  · have : IsAffine (Groupoids.openOver X U.1).left := U.2
    have := hc U.1
    obtain ⟨⟨H, h⟩⟩ := exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine
      (Groupoids.openOver X U.1) d
    exact ⟨H, ⟨supportedInRepresentableBy h.representableBy⟩⟩
  · obtain ⟨U, hU, hZ⟩ := exists_isAffineOpen_mem_supportedIn_of_specField X d hX k g Z
    exact ⟨⟨U, hU⟩, hZ⟩

/-- The Hilbert functor of a separated scheme `X` over an affine scheme `S` is representable if any
`d` points of a fibre lie in an affine open of `X`. -/
theorem exists_representsHilbertFunctorOfRank_of_affineFibres_of_isAffine [IsAffine S]
    (X : Over S) [IsSeparated X.hom] (d : ℕ)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) :=
  exists_representsHilbertFunctorOfRank_of_affineFibres_of_closedInAmbient X d
    (fun _ ↦ inferInstance) hX

/-- **The Hilbert functor of a separated scheme is representable** if any `d` points of a fibre of
`X ⟶ S` lie in an affine open of `X`. This is [Stacks, Tag 0B9A] for separated `X ⟶ S`; the
statement of the tag without a condition of this kind is false. -/
theorem exists_representsHilbertFunctorOfRank_of_affineFibres (X : Over S) [IsSeparated X.hom]
    (d : ℕ)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) := by
  refine exists_representsHilbertFunctorOfRank_of_forall_affineOpens X d fun V ↦ ?_
  have : IsAffine V.1.toScheme := V.2
  have : IsSeparated (baseRestrict X V.1).hom :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom V.1.ι))
  exact exists_representsHilbertFunctorOfRank_of_affineFibres_of_isAffine
    (baseRestrict X V.1) d (baseRestrict_affineFibres X d hX V.1)

/-- **The Hilbert functor of a scheme that is projective over an affine scheme is representable.**
-/
theorem exists_representsHilbertFunctorOfRank_of_isProjectiveMorphism [IsAffine S] (X : Over S)
    (hX : IsProjectiveMorphism X.hom) (d : ℕ) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) := by
  have : IsProper X.hom := isProper_of_isProjectiveMorphism X.hom hX
  exact exists_representsHilbertFunctorOfRank_of_affineFibres X d
    (affineFibres_of_isProjectiveMorphism X hX d)

end DCAG.Hilbert

end
