/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/Containing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Chart
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier.RelativeDifference
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The containing subscheme of Stacks tag 063W

Stacks tag 063W concerns a closed subscheme `T` of a scheme `X` flat and locally of finite
presentation over a base `S`, at a point `x` of `T` whose fibre `T_s ⊆ X_s` is a quasi-regular
immersion near `x`.  Its **first** item assumes nothing else:  it asks for an open `U ∋ x` and a
relative quasi-regular immersion `Z ⊆ U` over `S` with `Z_s = T_s ∩ U_s` and `T ∩ U ⊆ Z`.  The
second item, which adds flatness and finite presentation of `T` and concludes `T ∩ U = Z`, is
`DCAG.AlgebraicGeometry.exists_mem_isRelativeQuasiRegularImmersion_of_flatAt`.

This file proves the first item.  Its heart is an affine chart:  an affine open `V ∋ x` lying
over an affine open `W` of the base and a finite family `c` of sections of the ideal of `T` over
`V` which is weakly regular in `Γ(X, V)`, whose quotient is flat over `Γ(S, W)`, and which
generates the ideal of `T` on the whole of the fibre `V_s`.  The closed subscheme `V(c) ⊆ V` is
the `Z` of the item:  weak regularity and flatness of the quotient are the affine criterion for
`Z ⊆ V` to be a relative quasi-regular immersion over `S` (Stacks tag 063G), the clause about the
fibre is `Z_s = T_s ∩ V_s`, and `c ⊆ I(T)` is `T ∩ V ⊆ Z`.  `Z` itself is
`AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` applied to the ideal `c` generates in
`Γ(V, ⊤)`, and the three conditions are read off it by transport along
`AlgebraicGeometry.Scheme.Opens.topIso`.

The input the tag needed and the tree did not have is the middle clause:  the family produced
from the fibre at `x` generates the ideal of `T` not just in the local ring of the fibre but on a
whole neighbourhood.  The flat spreading out of Stacks 046Y
(`DCAG.RingTheory.SpreadingOut.exists_notMem_map_eq_map_away`) cannot supply it, since it
assumes the flatness of `B_q/IB_q` that item (1) drops.  Its substitute,
`DCAG.AlgebraicGeometry.exists_mem_forall_ideal_comap_fiberι_eq_span`, is a spreading out
inside the fibre, which is a Noetherian scheme because `f` is locally of finite type.

## Main results

* `DCAG.AlgebraicGeometry.isAffineHom_fiberι`: the inclusion of a fibre is an affine morphism,
  so the fibre of an affine open is an affine open of the fibre.

## Implementation notes

The spreading out inside the fibre runs over the affine open `(f.fiberι s)⁻¹V` of the fibre, whose
ring of sections is Noetherian;  the ideal of `T` there is the extension of the ideal on `V`
(`DCAG.IdealSheaf.ideal_comap_appLE`), and the two ideals are compared in the local ring at the
point, where the comparison is the hypothesis of the lemma.  Equality at the point then holds away
from one element
(`DCAG.RingTheory.SpreadingOut.exists_notMem_map_eq_map_away_of_map_atPrime_eq`), and the basic
open it cuts out on the fibre is the preimage of an open of `X` because the inclusion of a fibre is
a topological embedding.  That open is the neighbourhood the lemma returns, and the conclusion is
asserted over every affine open inside it, which is what lets the chart be shrunk again afterwards.

The chart itself is the basic open of `g₁ * (g₂ * s)`:  `g₁` carries the weak regularity of the
family, `g₂` carries the flatness of its quotient, and `s` carries the fibre equality.  Stacks
062Y (3) is therefore not used as a whole — its two halves
(`DCAG.RingTheory.SpreadingOut.exists_notMem_isWeaklyRegular_away_of_isRegular_atPrime` and
`DCAG.RingTheory.SpreadingOut.exists_notMem_forall_flat_atPrime_quotient_of_fg` followed by
`DCAG.RingTheory.SpreadingOut.flat_quotient_away_of_forall_of_fg`) are applied separately, so
that both survive the third shrinking.

## References

* [Stacks Project, Lemma 31.22.8 (Tag 063W)](https://stacks.math.columbia.edu/tag/063W)
* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 046Y](https://stacks.math.columbia.edu/tag/046Y)
* [Stacks Project, Lemma 31.20.2 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry RingTheory.Sequence
open DCAG.RingTheory.SpreadingOut
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- **The inclusion of a fibre is an affine morphism.**  It is a base change of the morphism from
the spectrum of a residue field, whose source has a single point. -/
instance isAffineHom_fiberι (f : X ⟶ S) (s : S) : IsAffineHom (f.fiberι s) := by
  have : IsAffineHom (S.fromSpecResidueField s) :=
    ⟨fun _ _ => IsAffineOpen.of_subsingleton (fun _ _ _ _ => Subsingleton.elim _ _)⟩
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (CategoryTheory.IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip inferInstance

end DCAG.AlgebraicGeometry

end
