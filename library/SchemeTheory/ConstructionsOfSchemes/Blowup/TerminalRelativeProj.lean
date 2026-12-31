/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TerminalRelativeProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import SchemeTheory.ConstructionsOfSchemes.BlowUpSeparatedInput.Basic
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.ExceptionalCartier

/-!
# Separatedness of a relative `Proj`, and the universal property of blowing up

The structure morphism of a relative `Proj` is separated ([Stacks, Tag 01O2]). The blowup of a
scheme in a quasi-coherent ideal sheaf is terminal among the schemes on which the inverse image of
the center is an effective Cartier divisor, provided that it is an isomorphism over the complement
of the center and that every such scheme has a morphism to it over the base.

## Main results

* `DCAG.RelativeProj.Data.isSeparated_toBase`: The structure morphism of a relative `Proj` is
  separated ([Stacks, Tag 01O2]).
* `DCAG.Blowup.exists_nonempty_isTerminal_relativeProj`: The universal property of blowing up for
  the relative `Proj` of a quasi-coherent graded algebra ([Stacks, Tag 0806]): it is terminal in the
  category `C` of the schemes over `S` on which the inverse image of the center is an effective
  Cartier divisor, if it lies in `C`, is an isomorphism over the complement of the center, and every
  object of `C` has a morphism to it over `S`.
* `DCAG.Blowup.exists_nonempty_isTerminal_blowUp`: the universal property of the blowup of a scheme
  in a quasi-coherent ideal sheaf.

## References

* [Stacks Project, Tag 01O2](https://stacks.math.columbia.edu/tag/01O2)
* [Stacks Project, Tag 01MC](https://stacks.math.columbia.edu/tag/01MC)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.RelativeProj.Data

variable {S : Scheme.{u}} {A σ : S.affineOpens → Type u} [∀ U, CommRing (A U)]
  [∀ U, SetLike (σ U) (A U)] [∀ U, AddSubgroupClass (σ U) (A U)]
  {𝒜 : ∀ U, ℕ → σ U} [∀ U, GradedRing (𝒜 U)]

/-- The inverse image of an affine open of the base in a relative `Proj` is a separated scheme. -/
theorem isSeparated_preimage (d : Data 𝒜) (U : S.affineOpens) :
    Scheme.IsSeparated (d.toBase ⁻¹ᵁ (U : S.Opens)).toScheme := by
  have e : AlgebraicGeometry.Proj (𝒜 U) ≅ (d.toBase ⁻¹ᵁ (U : S.Opens)).toScheme :=
    IsOpenImmersion.isoOfRangeEq (d.chartι U) (d.toBase ⁻¹ᵁ (U : S.Opens)).ι (by
      have h : (d.chartι U).opensRange = (d.toBase ⁻¹ᵁ (U : S.Opens)).ι.opensRange := by
        rw [Scheme.Opens.opensRange_ι, d.toBase_preimage_coe U]
      simpa only [Scheme.Hom.coe_opensRange] using
        congrArg (fun Z : d.relativeProj.Opens ↦ (Z : Set d.relativeProj)) h)
  refine ⟨?_⟩
  have h : terminal.from (d.toBase ⁻¹ᵁ (U : S.Opens)).toScheme
      = e.inv ≫ terminal.from (AlgebraicGeometry.Proj (𝒜 U)) := terminal.hom_ext _ _
  rw [h]
  infer_instance

/-- The structure morphism of a relative `Proj` is separated ([Stacks, Tag 01O2]). See also [EGA, II
8.14.1]. -/
@[stacks 01O2 "the gluing-datum form", ega "II 2.4.2", ega "II 3.1.3" "separated over Y"]
instance isSeparated_toBase (d : Data 𝒜) : IsSeparated d.toBase := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsSeparated)
    (fun U : S.affineOpens ↦ (U : S.Opens)) (iSup_affineOpens_eq_top S)]
  intro U
  have := d.isSeparated_preimage U
  infer_instance

end DCAG.RelativeProj.Data

namespace DCAG.RelativeProj.Situation

end DCAG.RelativeProj.Situation

namespace DCAG.Blowup

open DCAG.RelativeProj

/-- The universal property of blowing up for the relative `Proj` of a quasi-coherent graded algebra
([Stacks, Tag 0806]): it is terminal in the category `C` of the schemes over `S` on which the
inverse image of the center is an effective Cartier divisor, if it lies in `C`, is an isomorphism
over the complement of the center, and every object of `C` has a morphism to it over `S`. -/
theorem exists_nonempty_isTerminal_relativeProj (s : Situation.{u})
    (I : s.base.IdealSheafData)
    (hb : IsCartierOver I (Over.mk (Situation.relativeProjToBase s)))
    (hiso : IsIso (Situation.relativeProjToBase s ∣_ I.support.compl))
    (hex : ∀ Y : Over s.base, IsCartierOver I Y →
      ∃ g : Y.left ⟶ Situation.relativeProj s,
        g ≫ Situation.relativeProjToBase s = Y.hom) :
    ∃ h : IsCartierOver I (Over.mk (Situation.relativeProjToBase s)),
      Nonempty (IsTerminal
        (⟨Over.mk (Situation.relativeProjToBase s), h⟩ : CartierOver I)) := by
  have : @IsSeparated _ s.base (Situation.relativeProjToBase s) :=
    Situation.isSeparated_relativeProjToBase s
  exact exists_nonempty_isTerminal I _ hb hiso
    (fun _ J hJ ↦
      DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor J hJ) hex

/-- The universal property of blowing up for the blowup of a scheme in a quasi-coherent ideal sheaf
([Stacks, Tag 0806]), if

* `hiso`: the blowup is an isomorphism over the complement of the center;
* `hex`: every scheme over the base on which the inverse image of the center is an effective Cartier
  divisor has a morphism to the blowup over the base. -/
theorem exists_nonempty_isTerminal_blowUp {X : Scheme.{u}} (I : X.IdealSheafData)
    (hiso : IsIso (AlgebraicGeometry.blowUpToBase I ∣_ I.support.compl))
    (hex : ∀ Y : Over X, IsCartierOver I Y →
      ∃ g : Y.left ⟶ AlgebraicGeometry.blowUp I,
        g ≫ AlgebraicGeometry.blowUpToBase I = Y.hom) :
    ∃ h : IsCartierOver I (Over.mk (AlgebraicGeometry.blowUpToBase I)),
      Nonempty (IsTerminal
        (⟨Over.mk (AlgebraicGeometry.blowUpToBase I), h⟩ : CartierOver I)) :=
  exists_nonempty_isTerminal_relativeProj (AlgebraicGeometry.reesSituation I) I
    (isEffectiveCartierDivisor_exceptionalIdeal I) hiso hex

end DCAG.Blowup
