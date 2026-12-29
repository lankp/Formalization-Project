/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/SingleMemberFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleComparisonRepresentable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite

/-!
# Descent of morphisms of modules along a covering with one member

The fullness half of Stacks 04W6,
`AlgebraicGeometry.Space.QuasiCoherentDescent.exists_modulePullback_map_eq`, consumes the
pairwise condition of Stacks 04W3 as
`AlgebraicGeometry.Space.QuasiCoherentDescent.IsPairwiseCompatible`, an equation on each
pairwise fibre product `Y i ×_X Y j`.  When the index type has at most one element — the
situation of Stacks 03M3, where the covering is the single surjective étale `φ : U ⟶ X` — the
two indices coincide, and the condition is the compatibility of *one* morphism of inverse images
with the canonical comparison of Stacks 04W5 at a pair of morphisms into the one member.  That
is the form supplied here.

## Implementation notes

The hypothesis is stated **one index at a time**, and that is the point of the file.  The
pairwise condition relates the members of the family at two indices, so an equation between
composites of morphisms of modules whose two sides are typed at `f i` and at `f j`; a consumer
with a single morphism `φ` has to identify `f i` with `φ` inside such a composite, and that
single conversion is not affordable — the elaborator exhausts its budget inside one `isDefEq`
on `CategoryTheory.CategoryStruct.comp` at these types.  Identifying the two *indices* first,
by `Subsingleton.elim`, leaves a condition in which the member morphism occurs in one spelling
only, so a consumer matches it with no conversion inside a composite at all; the conversions
that remain for it are at a `CategoryTheory.Functor.map`, at an object of the category of
modules and at propositions, each of which is cheap.

## References

* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
* [Stacks Project, Tag 04W5](https://stacks.math.columbia.edu/tag/04W5)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 041E](https://stacks.math.columbia.edu/tag/041E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-! ### A covering with one member -/

/-- **Descent of morphisms of `𝒪_X`-modules along a single surjective étale morphism.**  A
morphism `ψ` of the two inverse images along `g : Y ⟶ X` whose étale form — the reading of `ψ`
on sections over the charts of `Y`, by Stacks 03LW — is natural in *arbitrary* morphisms of the
induced charts of `X` is the inverse image along `g` of a morphism of `𝒪_X`-modules.

This is the fullness half of Stacks 04W6 for the one-member covering `{g}`, and **nothing is
carried**: the compatibility of the comparison of Stacks 03LU with étale restriction enters the
general statement only in turning the pairwise condition of Stacks 04W3 into that naturality,
which is here a hypothesis.

The naturality is stated on *sections*, and that is what makes the statement reachable.  The
pairwise condition is an equation between composites of morphisms of modules typed at the member
of a family, and a consumer holding a single morphism `g` cannot identify `(fun _ => g) i` with
`g` inside such a composite: the elaborator exhausts its budget inside one `isDefEq` on
`CategoryTheory.CategoryStruct.comp` at these types, and so does the kernel.  On sections the
same identification is a conversion of an application of
`CategoryTheory.Functor.map` and of a module of sections, which is cheap. -/
theorem exists_modulePullback_map_eq_single {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom)
    (hcov : IsEtaleCovering B S hS (fun _ : Unit => Y.1) (fun _ => g.hom))
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (hnat : ∀ (V V' : SmallEtale B S hS Y.1)
        (k : (smallEtalePostcomp B S hS g hg).obj V' ⟶
          (smallEtalePostcomp B S hS g hg).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS g hg).obj V))),
      (etaleForm B S hS g hg ψ).val.app (.op V') (M.val.map k.op t) =
        N.val.map k.op ((etaleForm B S hS g hg ψ).val.app (.op V) t)) :
    ∃ χ : M ⟶ N, (modulePullback B S hS g).map χ = ψ := by
  have := isCoverDense_memberFunctor B S hS (fun _ : Unit => Y) (fun _ => g) (fun _ => hg) hcov
  have hform := memberChartForm_apply B S hS (fun _ : Unit => Y) (fun _ => g) (fun _ => hg)
    (fun _ => ψ)
  obtain ⟨χ, hχ⟩ := exists_modulePullback_map_eq_of_naturality B S hS (fun _ : Unit => Y)
    (fun _ => g) (fun _ => hg) hcov (fun _ => ψ)
    fun i j V V' k t =>
      (hform j V' (M.val.map k.op t)).trans
        ((hnat V V' k t).trans (congrArg (fun z => N.val.map k.op z) (hform i V t).symm))
  exact ⟨χ, hχ ()⟩

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
