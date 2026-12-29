/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.QuotientGradedMap
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.Divisors.ProjectiveBundle.TrivializedQuotient
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.MappingInSheafGraded
public import SchemeTheory.Divisors.SymmetricDehomogenize.Basic

/-!
# A local section of a projective bundle from an invertible quotient

Let `X` be a scheme, `F` a quasi-coherent `𝒪_X`-module, `q : F ⟶ L` a surjection onto an
invertible module and `π : 𝐏(F) ⟶ X` the projection of the projective bundle. **This file builds,
over every affine open of `X` on which `L` is trivial and `q` is surjective on sections, a
morphism `V ⟶ 𝐏(F)` lying over the inclusion of `V`** — that is, a section of `π` over `V`.

This is the inverse direction of Tag 0B3V's bijection, carried out locally. It is the first point
at which the whole chain of the route composes, so the chain is recorded here in one place:

1. `DCAG.RelativeProj.trivializedQuotientHom` turns `(q, trivialization)` into
   `κ : F ⟶ (V.ι)_*𝒪_V`;
2. `DCAG.SymmetricDehomogenize.dehomogenize` turns `κ` into a ring homomorphism
   `ψ : Γ(V, Sym F) ⟶ Γ(V, 𝒪)` out of the graded ring of homogeneous sections of `Sym F`;
3. `DCAG.RelativeProj.exists_app_trivializedQuotientHom_eq_one` and
   `DCAG.SymmetricDehomogenize.dehomogenize_of_one` make one degree-one homogeneous section
   invertible under `ψ`, which by
   `DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.map_irrelevant_eq_top_of_isUnit` is the only
   hypothesis `AlgebraicGeometry.Proj.fromOfGlobalSections` asks for;
4. `DCAG.SymmetricDehomogenize.dehomogenize_strHom_app` is the degree-zero clause, and
   `DCAG.AlgebraicGeometry.RelativeProj.fromOfIsUnit_comp_projInclusionToOpen` turns it into
   the statement that the classified morphism lies over `V` **on the nose**, not merely over the
   base;
5. the chart of the relative `Proj` and `DCAG.RelativeProj.bundlePresentationIso` carry the
   result into `𝐏(F)`.

## Main definitions

* `DCAG.RelativeProj.preimageSelfTopRingHom`: the identification
  `Γ(V, (V.ι) ⁻¹ V) ≅ Γ(V, ⊤)`, as a ring homomorphism. It is the `φ` the dehomogenization needs,
  and it is an identification and not a choice: the two opens are equal.

## Main results

* `DCAG.RelativeProj.appLE_self_top_eq_topIso_inv`: the structure map of `V.ι` over `V`,
  restricted to all of `V`, is `AlgebraicGeometry.Scheme.Opens.topIso`. This is what matches the
  degree-zero clause of the dehomogenization to the degree-zero hypothesis of the chart.

## Implementation notes

**What this is not.** A section of `π` over `X` is not obtained here. Two things are still owed:
the local sections of
`DCAG.RelativeProj.exists_affineOpen_hom_projectiveBundle` must be *glued*, which needs them to
agree on overlaps — the uniqueness half of Tag 01NA read through the chart — and the glued section
must be shown to *classify* `q`, that is, its pullback of the tautological twist must be
identified with `L` carrying the pulled-back tautological map to `q`. Neither is done here, and
together they are what
`DCAG.RelativeProj.TautologicalDatum.IsUniversal.exists_classifies` asks for.

**The existential, rather than a named morphism.** The morphism is completely explicit — it is
the term in the proof — but it depends on a choice of trivialization and of a lift of the unit
section, neither of which is canonical. A named definition would have to carry both choices as
arguments, and the consumer (a gluing argument) will re-choose them per cover member anyway; so
the statement is an existential, as `DCAG.RelativeProj.exists_affineOpen_trivializing_surjective`
already is.

**Why `bundlePresentationIso` appears.** The route reaches the relative `Proj` of the
`SheafGradedAlgebra` presentation of `Sym F`, and Tag 0B3V's bijection is stated for
`DCAG.RelativeProj.projectiveBundle`. The comparison between the two presentations is the
existing `DCAG.RelativeProj.bundlePresentationIso`, which the tautological datum of
`DCAG.RelativeProj.tautologicalDatum` is itself built from — so using it here introduces no
comparison that the datum does not already contain, and the later identification of the pullback
of the twist will be stated against the same choice.

No `@[stacks]` attribute is attached. Tag 0B3V is the bijection between the sections of `π` and
the invertible quotients of `F`; a section over one open of the base, with no statement about
which quotient it classifies, is not a covering part of it.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent] (V : X.Opens)

/-- **The identification `Γ(V, (V.ι) ⁻¹ V) ≅ Γ(V, ⊤)`, as a ring homomorphism.** The inverse
image of `V` under its own inclusion is all of `V`, so this is the restriction map between two
equal opens. It is the `φ` out of which `DCAG.SymmetricDehomogenize.dehomogenize` builds a ring
map to the global sections of `V`. -/
public def preimageSelfTopRingHom :
    V.toScheme.ringCatSheaf.obj.obj (op (V.ι ⁻¹ᵁ V)) →+* Γ(V.toScheme, ⊤) :=
  (V.toScheme.presheaf.map
    (homOfLE (by simp : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)).op).hom

/-- **The structure map of the inclusion of `V`, from `V` to all of `V`, is
`AlgebraicGeometry.Scheme.Opens.topIso`.** Both are the restriction map of `X` between the two
equal opens `V` and `V.ι ''ᵁ ⊤`, so this is `Subsingleton.elim` in the poset of opens.

This identity is what matches the degree-zero clause of the dehomogenization, which is stated in
terms of the structure map of the morphism, to the degree-zero hypothesis of
`DCAG.AlgebraicGeometry.RelativeProj.fromOfGlobalSections_comp_projInclusionToOpen`, which is
stated in terms of `topIso`. -/
public theorem appLE_self_top_eq_topIso_inv :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

end DCAG.RelativeProj

end
