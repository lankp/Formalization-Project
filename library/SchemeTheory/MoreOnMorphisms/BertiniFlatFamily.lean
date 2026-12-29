/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFlatFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RegularImmersion.LocallyPrincipalFibre
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Divisors.ZeroSchemeProperties
public import SchemeTheory.MoreOnMorphisms.BertiniGenericMember

/-!
# Flatness of the universal family of a linear system over an open of the parameter space

Work in the standing situation of the Bertini theorems ([Stacks, Tag 0G47]). The universal
divisor `H_univ ⊂ 𝔸^r_X` is a locally principal closed subscheme, because it is the zero scheme
of the universal section of an invertible module, and `𝔸^r_X → 𝔸^r_k` is flat and locally of
finite presentation, being a base change of `X → Spec k`. By [Stacks, Tag 062Y] it follows that
over an open `U ⊂ 𝔸^r_k` whose fibres meet `H_univ` in effective Cartier divisors, `H_univ` is a
relative effective Cartier divisor, and in particular `q^{-1}(U) → U` is flat.

This is the flatness step of the proof of [Stacks, Tag 0FD6]. The source discharges the
fibrewise Cartier condition from the hypothesis that the image of `ψ` generates `L`: that
hypothesis produces a nonempty open over which no fibre of `q` contains an irreducible component
of `X`, and "a nonvanishing section of an invertible module on an integral scheme is a regular
section". The second half of that sentence is
`AlgebraicGeometry.isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero` below; the first half,
the construction of the open, is not in this file.

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero`: the inverse image
  of the zero scheme of a section of an invertible module along a morphism from an integral
  scheme is an effective Cartier divisor as soon as the pulled-back section is nonzero.

## Implementation notes

`q^{-1}(U)` is spelled in two ways. The first is the closed subscheme of the open `𝔸^r_X|_U`
cut out by the inverse image `H_univ|_U` of the universal divisor, with `q^{-1}(U) → U` the
composition of its closed immersion with the restriction `𝔸^r_X|_U → U` of `𝔸^r_X → 𝔸^r_k`;
this is the shape in which [Stacks, Tag 062Y] is available, its global locally-principal clause
`DCAG.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres` taking a
closed subscheme of the source of a flat morphism of finite presentation and returning, among
other things, flatness of its structure morphism to the base. The second is the open of
`H_univ` lying over `U`, with `q^{-1}(U) → U` the composition of the two restrictions
`H_univ|_U → 𝔸^r_X|_U → U`. The two are identified by
`DCAG.Bertini.FamilyDivisors.restrictedUniversalFamilyIso`, which compares the two cartesian
squares over the cospan `𝔸^r_X|_U → 𝔸^r_X ← H_univ`. They are not written as the restriction
`q ∣_ U` of `DCAG.Bertini.FamilyDivisors.universalFamily` itself: the open
`q ⁻¹ᵁ U` and the open `H_univ|_U` are equal only after unfolding the composition inside `q`,
which `rw` will not do.

The flatness and finite presentation of `𝔸^r_X → 𝔸^r_k` are base changes of the corresponding
properties of `X → Spec k`: flatness holds with no hypothesis, since the base is the spectrum of
a field, and finite presentation comes from the smoothness of `X` over `k`.

The fibrewise effective Cartier condition is left as a hypothesis in
`flat_restrictedUniversalFamily` because that is exactly the hypothesis of Tag 062Y. The variant
`flat_universalDivisor_restrict_of_fibres_isIntegral` discharges it by the regular-section
argument of the source, which needs the fibre to be integral; the source instead arranges that
the universal section vanish on no irreducible component of a fibre, which is the same argument
run on each component and is not formalized here.

## References

* [Stacks Project, Tag 0FD6](https://stacks.math.columbia.edu/tag/0FD6)
* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 0B6Y](https://stacks.math.columbia.edu/tag/0B6Y)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Divisors

universe u v

namespace AlgebraicGeometry

/-- **The inverse image of a zero scheme along a morphism from an integral scheme is an
effective Cartier divisor** as soon as the pulled-back section does not vanish identically.

This is the sentence "a nonvanishing section of an invertible module on an integral scheme is a
regular section" of the proof of [Stacks, Tag 0FD6]: the inverse image of the zero scheme is the
zero scheme of the pulled-back section ([Stacks, Tag 0B6Y]), and on an integral scheme a nonzero
section of an invertible module is a nonzerodivisor. -/
public theorem isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero {X Y : Scheme.{u}}
    (g : Y ⟶ X) [IsIntegral Y] (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : Γ(L, ⊤))
    (hs : pullbackGlobalSections g L s ≠ 0) :
    IsEffectiveCartierDivisor ((zeroScheme X L s).comap g) := by
  rw [← DCAG.Divisors.zeroScheme_pullback g L s]
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero _ _ hs

end AlgebraicGeometry

end
